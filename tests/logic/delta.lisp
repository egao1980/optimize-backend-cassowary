(in-package #:optimize-backend-cassowary/logic/tests)

;;; APPLY-DELTA: the changes a delta makes, as data, in the order made.

(defun panel-session (&optional (backend (cassowary)))
  "A fact session on TWO-PANELS, and the program."
  (let ((p (two-panels)))
    (values (make-fact-session p :backend backend) p)))

(deftest a-new-panel
  (multiple-value-bind (fs p) (panel-session)
    (let ((changes (apply-delta fs (stack-logic:update p :assert '((panel preview))))))
      (testing "the row that gained a term is removed and added; the others are not listed"
        (ok (equal changes
                   '((:remove-row fits window)
                     (:add-variable width preview :real)
                     (:add-row fits window)))))
      (ok (equal (fact-session-facts fs) (problem-facts p)))
      (testing "added variables come after the session's own"
        (ok (equal (variables fs) '((width editor) (width sidebar) (width preview)))))
      (ok (equal (unordered (rows fs))
                 (unordered
                  '(((fits window) <= (((width editor) . 1) ((width preview) . 1)
                                       ((width sidebar) . 1))
                     800)
                    ((min-width editor) >= (((width editor) . 1)) 300)
                    ((min-width sidebar) >= (((width sidebar) . 1)) 200)))))
      (ok (equal (fresh-comparison fs) '(t t t))))))

(deftest a-mixed-delta
  (multiple-value-bind (fs p) (panel-session)
    (let ((changes (apply-delta
                    fs (stack-logic:update
                        p :retract '((panel sidebar) (window-width 800))
                          :assert '((window-width 900) (panel preview) (min-width preview 100))))))
      (testing "rows out in FACT< order, variables out, variables in, rows in"
        (ok (equal changes
                   '((:remove-row fits window)
                     (:remove-row min-width sidebar)
                     (:remove-variable width sidebar)
                     (:add-variable width preview :real)
                     (:add-row fits window)
                     (:add-row min-width preview)))))
      (ok (equal (variables fs) '((width editor) (width preview))))
      (ok (equal (unordered (rows fs))
                 (unordered
                  '(((fits window) <= (((width editor) . 1) ((width preview) . 1)) 900)
                    ((min-width editor) >= (((width editor) . 1)) 300)
                    ((min-width preview) >= (((width preview) . 1)) 100)))))
      (ok (equal (fresh-comparison fs) '(t t t))))))

(deftest several-variables-and-rows-in-fact-order
  (multiple-value-bind (fs p) (panel-session)
    (let ((changes (apply-delta
                    fs (stack-logic:update
                        p :assert '((panel zoom) (panel aside) (min-width zoom 10)
                                    (min-width aside 20))))))
      (ok (equal changes
                 '((:remove-row fits window)
                   (:add-variable width aside :real)
                   (:add-variable width zoom :real)
                   (:add-row fits window)
                   (:add-row min-width aside)
                   (:add-row min-width zoom)))))
    (let ((changes (apply-delta
                    fs (stack-logic:update p :retract '((panel zoom) (panel aside)
                                                        (panel editor))))))
      (ok (equal changes
                 '((:remove-row fits window)
                   (:remove-row min-width aside)
                   (:remove-row min-width editor)
                   (:remove-row min-width zoom)
                   (:remove-variable width aside)
                   (:remove-variable width editor)
                   (:remove-variable width zoom)
                   (:add-row fits window)))))
    (ok (equal (rows fs)
               '(((min-width sidebar) >= (((width sidebar) . 1)) 200)
                 ((fits window) <= (((width sidebar) . 1)) 800))))))

(defun kind-program ()
  (program-of '((:variable n a) (:variable n b)
                (:row cap a :<= 7/2) (:term cap a n a 1)
                (:row cap b :<= 5) (:term cap b n b 1)
                (:row other c :>= 0) (:term other c n b 1))))

(deftest a-kind-change
  (let* ((p (kind-program))
         (fs (make-fact-session p :backend (simplex))))
    (testing "the variable and every row on it are removed and added"
      (ok (equal (apply-delta fs (stack-logic:update p :retract '((:variable n a))
                                                       :assert '((:variable n a :integer))))
                 '((:remove-row cap a)
                   (:remove-variable n a)
                   (:add-variable n a :integer)
                   (:add-row cap a)))))
    (ok (equal (variables fs) '((n b) (n a))))
    (ok (equal (kinds fs) '(:real :integer)))
    (ok (equal (fresh-comparison fs) '(t t t)))
    (testing "the same kind written out is no change, but another fact"
      (ok (null (apply-delta fs (stack-logic:update p :retract '((:variable n b))
                                                      :assert '((:variable n b :real))))))
      (ok (member '(:variable n b :real) (fact-session-facts fs) :test #'equal))
      (ok (not (member '(:variable n b) (fact-session-facts fs) :test #'equal)))
      (ok (equal (fact-session-facts fs) (problem-facts p))))
    (testing "back to a real variable"
      (ok (equal (apply-delta fs (stack-logic:update p :retract '((:variable n a :integer))
                                                       :assert '((:variable n a :real))))
                 '((:remove-row cap a)
                   (:remove-variable n a)
                   (:add-variable n a :real)
                   (:add-row cap a))))
      (ok (equal (kinds fs) '(:real :real))))))

(deftest-parametrize a-changed-row-is-removed-and-added
    ((retract assert)
     :ids (quote
           ("right-hand-side" "relation" "a-level" "a-weight" "a-term-more" "a-term-less"
            "another-coefficient" "a-term-on-another-variable"))
     :rows '((((:row cap b :<= 5)) ((:row cap b :<= 6)))
             (((:row cap b :<= 5)) ((:row cap b :>= 5)))
             (((:row cap b :<= 5)) ((:row cap b :<= 5 :weak)))
             (((:row cap b :<= 5)) ((:row cap b :<= 5 :weak 2)))
             (() ((:term cap b n b 2)))
             (((:term cap b n b 1)) ())
             (((:term cap b n b 1)) ((:term cap b n b 4)))
             (() ((:term cap b n a 1)))))
  (let* ((p (kind-program))
         (fs (make-fact-session p :backend (simplex))))
    (ok (equal (apply-delta fs (stack-logic:update p :retract retract :assert assert))
               '((:remove-row cap b) (:add-row cap b))))
    (ok (equal (fresh-comparison fs) '(t t t)))))

(deftest-parametrize a-row-whose-sums-stay-is-not-touched
    ((retract assert)
     :ids (quote ("one-term-as-two" "a-zero-term" "two-terms-that-cancel"))
     :rows '((((:term cap b n b 1)) ((:term cap b n b 1/4) (:term cap b n b 3/4)))
             (() ((:term cap b n a 0)))
             (() ((:term cap b n a 2) (:term cap b n a -2)))))
  (let* ((p (kind-program))
         (fs (make-fact-session p :backend (simplex)))
         (form (stack-optimize:problem-form (fact-session-problem fs))))
    (ok (null (apply-delta fs (stack-logic:update p :retract retract :assert assert))))
    (testing "the problem is as it was"
      (ok (equal (stack-optimize:problem-form (fact-session-problem fs)) form)))
    (testing "the session reflects the new facts"
      (ok (equal (fact-session-facts fs) (problem-facts p)))
      (ok (subsetp assert (fact-session-facts fs) :test #'equal)))))

(deftest a-delta-with-no-vocabulary-fact
  (multiple-value-bind (fs p) (panel-session)
    (let ((before (snapshot fs)))
      (ok (null (apply-delta fs (stack-logic:update p :assert '((colour editor red))))))
      (ok (null (apply-delta fs (stack-logic:make-delta))))
      (ok (null (apply-delta fs (stack-logic:make-delta :added '((panel ghost))
                                                        :removed '((window-width 800))))))
      (ok (equal (snapshot fs) before)))))

(deftest the-delta-alone-decides
  ;; A delta the program never produced: the session follows the delta, and
  ;; so it cannot have read the program's model.
  (multiple-value-bind (fs p) (panel-session)
    (let* ((model (problem-facts p))
           (changes (apply-delta
                     fs (stack-logic:make-delta
                         :added '((:term tall editor height editor 1) (panel ghost)
                                  (:row tall editor :>= 50) (:variable height editor))
                         :removed '((:term min-width sidebar width sidebar 1)
                                    (:row min-width sidebar :>= 200) (window-width 800))))))
      (ok (equal changes
                 '((:remove-row min-width sidebar)
                   (:add-variable height editor :real)
                   (:add-row tall editor))))
      (ok (equal (fact-session-facts fs)
                 '((:row fits window :<= 800)
                   (:row min-width editor :>= 300)
                   (:row tall editor :>= 50)
                   (:term fits window width editor 1)
                   (:term fits window width sidebar 1)
                   (:term min-width editor width editor 1)
                   (:term tall editor height editor 1)
                   (:variable height editor)
                   (:variable width editor)
                   (:variable width sidebar))))
      (ok (equal (rows fs)
                 '(((fits window) <= (((width editor) . 1) ((width sidebar) . 1)) 800)
                   ((min-width editor) >= (((width editor) . 1)) 300)
                   ((tall editor) >= (((height editor) . 1)) 50))))
      (testing "the program was not read and not written"
        (ok (equal (problem-facts p) model))
        (ok (not (equal (fact-session-facts fs) model))))
      (testing "SYNCHRONIZE brings the session back to the model"
        (ok (equal (synchronize fs)
                   '((:remove-row tall editor)
                     (:remove-variable height editor)
                     (:add-row min-width sidebar))))
        (ok (equal (fact-session-facts fs) model))))))

(deftest facts-already-so-change-nothing
  (multiple-value-bind (fs p) (panel-session)
    (declare (ignore p))
    (let ((before (snapshot fs)))
      (testing "a removed fact the session does not reflect"
        (ok (null (apply-delta fs (stack-logic:make-delta
                                   :removed '((:variable width nobody)
                                              (:row min-width nobody :>= 1)
                                              (:term fits window width nobody 1)))))))
      (testing "an added fact it already reflects"
        (ok (null (apply-delta fs (stack-logic:make-delta
                                   :added '((:variable width editor)
                                            (:row fits window :<= 800)
                                            (:term fits window width editor 1)))))))
      (ok (equal (snapshot fs) before)))))

(deftest an-edit-variable-goes-with-its-variable
  (multiple-value-bind (fs p) (panel-session)
    (let ((session (fact-session-session fs))
          (editor (variable-symbol fs 'width 'editor)))
      (stack-optimize:add-edit-variable session editor :strong)
      (stack-optimize:suggest-value session editor 350)
      (ok (eq :optimal (nth-value 1 (update-facts fs))))
      (ok (equal (fact-value fs 'width 'editor) 350))
      (testing "listed before its variable is removed"
        (ok (equal (apply-delta fs (stack-logic:update p :retract '((panel editor)
                                                                    (panel sidebar))))
                   '((:remove-row fits window)
                     (:remove-row min-width editor)
                     (:remove-row min-width sidebar)
                     (:remove-edit-variable width editor)
                     (:remove-variable width editor)
                     (:remove-variable width sidebar)
                     (:add-row fits window)))))
      (ok (null (stack-optimize:session-edit-variables session)))
      (ok (null (variables fs)))
      (ok (equal (rows fs) '(((fits window) <= nil 800))))
      (testing "an edit variable whose variable stays is the caller's"
        (apply-delta fs (stack-logic:update p :assert '((panel editor) (panel sidebar))))
        (let ((sidebar (variable-symbol fs 'width 'sidebar)))
          (stack-optimize:add-edit-variable session sidebar :strong)
          (ok (equal (apply-delta fs (stack-logic:update p :retract '((panel editor))))
                     '((:remove-row fits window)
                       (:remove-row min-width editor)
                       (:remove-variable width editor)
                       (:add-row fits window))))
          (ok (equal (mapcar #'first (stack-optimize:session-edit-variables session))
                     (list sidebar))))))))

(deftest apply-delta-never-solves
  (multiple-value-bind (fs p) (panel-session)
    (apply-delta fs (stack-logic:update p :assert '((panel preview) (min-width preview 0))))
    (ok (null (stack-optimize:session-status (fact-session-session fs))))
    (ok (null (fact-values fs)))
    (testing "an infeasible problem is not its business"
      (ok (equal (apply-delta fs (stack-logic:update p :retract '((window-width 800))
                                                       :assert '((window-width 100))))
                 '((:remove-row fits window) (:add-row fits window))))
      (ok (null (stack-optimize:session-status (fact-session-session fs))))
      (ok (eq :infeasible (nth-value 1 (update-facts fs)))))))

(deftest name-facts-follow-the-session
  (multiple-value-bind (fs p) (panel-session)
    (apply-delta fs (stack-logic:update p :assert '((panel aside) (min-width aside 20))))
    (ok (equal (name-facts fs)
               (list (list :variable-name (variable-symbol fs 'width 'editor) 'width 'editor)
                     (list :variable-name (variable-symbol fs 'width 'sidebar) 'width 'sidebar)
                     (list :variable-name (variable-symbol fs 'width 'aside) 'width 'aside)
                     (list :row-name (row-symbol fs 'min-width 'editor) 'min-width 'editor)
                     (list :row-name (row-symbol fs 'min-width 'sidebar) 'min-width 'sidebar)
                     (list :row-name (row-symbol fs 'fits 'window) 'fits 'window)
                     (list :row-name (row-symbol fs 'min-width 'aside) 'min-width 'aside))))
    (testing "what the caller added to the session is not named"
      (let ((session (fact-session-session fs))
            (own (make-symbol "OWN")))
        (stack-optimize:add-variable session own)
        (stack-optimize:add-constraint session `(:constraint own-row (>= ,own 0)))
        (ok (= 7 (length (name-facts fs))))
        (ok (null (variable-key fs own)))))))

(deftest continue-in-a-delta
  ;; (:variable width editor) is derived; the base fact makes the pair a
  ;; conflict. Without both, the terms on (width editor) have no variable.
  (multiple-value-bind (fs p) (panel-session)
    (multiple-value-bind (values log)
        (continuing
         (apply-delta fs (stack-logic:update p :assert '((:variable width editor :integer)))))
      (ok (equal log
                 '((:conflicting-variable
                    ((:variable width editor) (:variable width editor :integer)))
                   (:unknown-variable
                    ((:term fits window width editor 1)
                     (:term min-width editor width editor 1))))))
      (ok (equal (first values)
                 '((:remove-row fits window)
                   (:remove-row min-width editor)
                   (:remove-variable width editor)
                   (:add-row fits window)
                   (:add-row min-width editor)))))
    (testing "the offending facts are not reflected"
      (ok (equal (fact-session-facts fs)
                 '((:row fits window :<= 800)
                   (:row min-width editor :>= 300)
                   (:row min-width sidebar :>= 200)
                   (:term fits window width sidebar 1)
                   (:term min-width sidebar width sidebar 1)
                   (:variable width sidebar))))
      (ok (equal (unordered (rows fs))
                 (unordered '(((fits window) <= (((width sidebar) . 1)) 800)
                              ((min-width editor) >= nil 300)
                              ((min-width sidebar) >= (((width sidebar) . 1)) 200))))))
    (testing "the next call that reads them offers them again"
      (let ((before (snapshot fs)))
        (ok (equal (refusal (synchronize fs))
                   '(:conflicting-variable
                     ((:variable width editor) (:variable width editor :integer))
                     t)))
        (ok (equal (snapshot fs) before))))
    (testing "once the facts are right SYNCHRONIZE catches up"
      (stack-logic:update p :retract '((:variable width editor :integer)))
      (ok (equal (synchronize fs)
                 '((:remove-row fits window)
                   (:remove-row min-width editor)
                   (:add-variable width editor :real)
                   (:add-row fits window)
                   (:add-row min-width editor))))
      (ok (equal (fresh-comparison fs) '(t t t))))))

(deftest an-unhandled-condition-leaves-the-fact-session-as-it-was
  (multiple-value-bind (fs p) (panel-session)
    (update-facts fs)
    (let ((before (snapshot fs))
          (keyed (rows fs)))
      (testing "a conflict"
        (ok (equal (refusal (apply-delta
                             fs (stack-logic:update
                                 p :assert '((:variable width editor :integer)
                                             (panel preview)))))
                   '(:conflicting-variable
                     ((:variable width editor) (:variable width editor :integer))
                     t)))
        (ok (equal (snapshot fs) before))
        (ok (equal (rows fs) keyed))
        (ok (null (variable-symbol fs 'width 'preview))))
      (testing "a malformed fact in a delta by hand"
        (ok (equal (refusal (apply-delta
                             fs (stack-logic:make-delta
                                 :added '((:row tall editor :>> 1) (:variable height editor))
                                 :removed '((:row min-width sidebar :>= 200)
                                            (:term min-width sidebar width sidebar 1)))))
                   '(:malformed-fact ((:row tall editor :>> 1)) t)))
        (ok (equal (snapshot fs) before))
        (ok (equal (rows fs) keyed))))))
