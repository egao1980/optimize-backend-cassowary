(in-package #:optimize-backend-cassowary/logic/tests)

;;; From the code review of 2026-12-25: a constraint the caller added to the
;;; optimize session keeps its variables (a delta that removes one is refused
;;; before the first change), NAME-FACTS in the session's order with soft rows,
;;; and what the report of a LOGIC-OPTIMIZE-ERROR says.

(defun everything (fs)
  "SNAPSHOT and the rest of what a refused delta must leave alone: the rows
and soft rows of the session's problem as they are, the edit variables and
the name facts."
  (let ((problem (fact-session-problem fs)))
    (list (snapshot fs)
          (stack-optimize:problem-rows problem)
          (stack-optimize:problem-soft-rows problem)
          (stack-optimize:session-edit-variables (fact-session-session fs))
          (name-facts fs))))

(defun add-own-constraint (fs strength)
  "The caller's own constraint MINE, added to the optimize session directly:
width sidebar <= 250, required when STRENGTH is NIL."
  (stack-optimize:add-constraint
   (fact-session-session fs)
   `(:constraint mine (<= ,(variable-symbol fs 'width 'sidebar) 250)
                 ,@(when strength (list :strength strength)))))

(defun remove-own-constraint (fs)
  (stack-optimize:remove-constraint (fact-session-session fs) 'mine))

(defparameter *sidebar-facts*
  '((:variable width sidebar)
    (:row min-width sidebar :>= 200)
    (:term min-width sidebar width sidebar 1)
    (:term fits window width sidebar 1))
  "The vocabulary facts TWO-PANELS loses with (panel sidebar).")

(defparameter *sidebar-goes*
  '((:remove-row fits window)
    (:remove-row min-width sidebar)
    (:remove-variable width sidebar)
    (:add-row fits window))
  "The changes of TWO-PANELS when (panel sidebar) goes.")

(defparameter *sidebar-in-use* '(:variable-in-use ((:variable width sidebar)) nil)
  "The REFUSAL: the reason, the :variable fact, no CONTINUE.")

(deftest-parametrize a-callers-constraint-keeps-its-variable
    ((strength) :ids ("required" "soft")
     (nil)
     (:weak))
  (multiple-value-bind (fs p) (panel-session)
    (update-facts fs)
    (add-own-constraint fs strength)
    (ok (eq :optimal (nth-value 1 (update-facts fs))))
    (let ((before (everything fs)))
      (testing "UPDATE-FACTS: refused before the first change"
        (ok (equal (refusal (update-facts fs :retract '((panel sidebar))))
                   *sidebar-in-use*))
        (ok (not (member '(:variable width sidebar) (problem-facts p) :test #'equal)))
        (ok (equal (everything fs) before)))
      (testing "SYNCHRONIZE meets the same, every time"
        (dotimes (i 2)
          (ok (equal (refusal (synchronize fs)) *sidebar-in-use*))
          (ok (equal (everything fs) before))))
      (testing "APPLY-DELTA, from the delta alone"
        (ok (equal (refusal (apply-delta fs (stack-logic:make-delta
                                             :removed *sidebar-facts*)))
                   *sidebar-in-use*))
        (ok (equal (everything fs) before)))
      (testing "the session still solves"
        (ok (eq :optimal (nth-value 1 (stack-optimize:update (fact-session-session fs)))))
        (ok (equal (everything fs) before)))
      (testing "once the caller removes its constraint, SYNCHRONIZE goes through"
        (remove-own-constraint fs)
        (ok (equal (synchronize fs) *sidebar-goes*))
        (ok (equal (variables fs) '((width editor))))
        (ok (equal (fresh-comparison fs) '(t t t)))
        (ok (eq :optimal (nth-value 1 (update-facts fs))))))))

(deftest after-the-refusal-the-same-delta-goes-through
  (testing "APPLY-DELTA with the delta that was refused"
    (multiple-value-bind (fs p) (panel-session)
      (add-own-constraint fs nil)
      (let ((delta (stack-logic:update p :retract '((panel sidebar)))))
        (ok (equal (refusal (apply-delta fs delta)) *sidebar-in-use*))
        (remove-own-constraint fs)
        (ok (equal (apply-delta fs delta) *sidebar-goes*))
        (ok (equal (fresh-comparison fs) '(t t t))))))
  (testing "UPDATE-FACTS, with the write made again"
    (multiple-value-bind (fs p) (panel-session)
      (add-own-constraint fs :weak)
      (ok (equal (refusal (update-facts fs :retract '((panel sidebar))))
                 *sidebar-in-use*))
      (remove-own-constraint fs)
      (stack-logic:update p :assert '((panel sidebar)))
      (ok (null (synchronize fs)))
      (multiple-value-bind (values status changes)
          (update-facts fs :retract '((panel sidebar)))
        (declare (ignore values))
        (ok (eq status :optimal))
        (ok (equal changes *sidebar-goes*)))
      (ok (equal (fresh-comparison fs) '(t t t))))))

(deftest a-callers-constraint-keeps-the-kind-of-its-variable
  (let* ((p (kind-program))
         (fs (make-fact-session p :backend (simplex)))
         (session (fact-session-session fs))
         (to-integer (list :retract '((:variable n a))
                           :assert '((:variable n a :integer)))))
    (stack-optimize:add-constraint
     session `(:constraint mine (>= ,(variable-symbol fs 'n 'a) 1)))
    (let ((before (everything fs)))
      (testing "refused with the :variable fact the session reflects"
        (ok (equal (refusal (apply #'update-facts fs to-integer))
                   '(:variable-in-use ((:variable n a)) nil)))
        (ok (equal (everything fs) before))
        (ok (equal (refusal (synchronize fs))
                   '(:variable-in-use ((:variable n a)) nil)))
        (ok (equal (everything fs) before)))
      (testing "with the constraint gone the change is made"
        (stack-optimize:remove-constraint session 'mine)
        (ok (equal (synchronize fs)
                   '((:remove-row cap a)
                     (:remove-variable n a)
                     (:add-variable n a :integer)
                     (:add-row cap a))))
        (ok (equal (fresh-comparison fs) '(t t t)))))))

(deftest every-variable-in-use-is-listed-once
  ;; The objective mentions the editor's width, the caller's constraint both.
  (let* ((p (two-panels))
         (fs (make-fact-session p :backend (cassowary)
                                  :objective '(:minimize (width editor)))))
    (stack-optimize:add-constraint
     (fact-session-session fs)
     `(:constraint mine (<= (+ ,(variable-symbol fs 'width 'editor)
                               ,(variable-symbol fs 'width 'sidebar))
                            700)))
    (let ((before (everything fs)))
      (ok (equal (refusal (update-facts fs :retract '((panel editor) (panel sidebar))))
                 '(:variable-in-use ((:variable width editor) (:variable width sidebar))
                   nil)))
      (ok (equal (everything fs) before)))))

(deftest a-callers-constraint-on-a-variable-that-stays-is-the-callers
  (multiple-value-bind (fs p) (panel-session)
    (add-own-constraint fs nil)
    (ok (equal (apply-delta fs (stack-logic:update p :retract '((panel editor))))
               '((:remove-row fits window)
                 (:remove-row min-width editor)
                 (:remove-variable width editor)
                 (:add-row fits window))))
    (ok (member 'mine (stack-optimize:problem-rows (fact-session-problem fs))
                :key #'first))
    (ok (eq :optimal (nth-value 1 (update-facts fs))))
    (ok (<= 200 (fact-value fs 'width 'sidebar) 250))))

(deftest what-goes-with-a-variable-does-not-keep-it
  (testing "the range of a Boolean"
    (let* ((p (program-of '((:variable b a :boolean) (:variable x a)
                            (:row cap a :<= 5)
                            (:term cap a x a 1) (:term cap a b a 1))))
           (fs (make-fact-session p :backend (simplex))))
      (ok (equal (nth-value 2 (update-facts fs :retract '((:variable b a :boolean)
                                                          (:term cap a b a 1))))
                 '((:remove-row cap a)
                   (:remove-variable b a)
                   (:add-row cap a))))
      (ok (equal (fresh-comparison fs) '(t t t)))))
  (testing "the wish of an edit variable"
    (multiple-value-bind (fs p) (panel-session)
      (let ((session (fact-session-session fs))
            (sidebar (variable-symbol fs 'width 'sidebar)))
        (stack-optimize:add-edit-variable session sidebar :strong)
        (stack-optimize:suggest-value session sidebar 220)
        (ok (equal (apply-delta fs (stack-logic:update p :retract '((panel sidebar))))
                   '((:remove-row fits window)
                     (:remove-row min-width sidebar)
                     (:remove-edit-variable width sidebar)
                     (:remove-variable width sidebar)
                     (:add-row fits window))))
        (ok (equal (fresh-comparison fs) '(t t t))))))
  (testing "a constraint the caller wrote under the id of a wish is the caller's"
    (multiple-value-bind (fs p) (panel-session)
      (let ((sidebar (variable-symbol fs 'width 'sidebar)))
        (stack-optimize:add-constraint (fact-session-session fs)
                                       `(:constraint (:edit ,sidebar) (<= ,sidebar 250)))
        (let ((before (everything fs)))
          (ok (equal (refusal (update-facts fs :retract '((panel sidebar))))
                     *sidebar-in-use*))
          (ok (not (member '(:variable width sidebar) (problem-facts p) :test #'equal)))
          (ok (equal (everything fs) before)))))))

(deftest name-facts-in-the-session-order-with-soft-rows
  (let* ((p (two-panel-layout))
         (fs (make-fact-session p :backend (cassowary)))
         (session (fact-session-session fs)))
    (flet ((names ()
             (loop for (relation symbol . pair) in (name-facts fs)
                   collect (list* relation
                                  (eq symbol (ecase relation
                                               (:variable-name (apply #'variable-symbol fs pair))
                                               (:row-name (apply #'row-symbol fs pair))))
                                  pair))))
      (testing "a fresh session: FACT< order, required and soft rows together"
        (ok (equal (names)
                   '((:variable-name t width editor)
                     (:variable-name t width sidebar)
                     (:row-name t fits window)
                     (:row-name t min-width editor)
                     (:row-name t min-width sidebar)
                     (:row-name t prefer editor)
                     (:row-name t prefer sidebar)))))
      (testing "after a delta: a row that changed is behind the soft rows"
        (apply-delta fs (stack-logic:update p :assert '((panel aside) (prefers aside 50 1))))
        (ok (equal (names)
                   '((:variable-name t width editor)
                     (:variable-name t width sidebar)
                     (:variable-name t width aside)
                     (:row-name t min-width editor)
                     (:row-name t min-width sidebar)
                     (:row-name t prefer editor)
                     (:row-name t prefer sidebar)
                     (:row-name t fits window)
                     (:row-name t prefer aside)))))
      (testing "the caller's own rows, an unnamed one and a wish, are not named"
        (let ((editor (variable-symbol fs 'width 'editor)))
          (stack-optimize:add-constraint session `(:constraint mine (<= ,editor 600)))
          (stack-optimize:add-constraint session `(>= ,editor 10))
          (stack-optimize:add-constraint session `(:constraint soft (>= ,editor 400)
                                                               :strength :weak))
          (stack-optimize:add-edit-variable session editor :strong)
          (stack-optimize:suggest-value session editor 450)
          (ok (= 9 (length (names))))
          (ok (every #'second (names)))))
      (testing "a row the caller removed from the session is not named"
        (stack-optimize:remove-constraint session (row-symbol fs 'prefer 'editor))
        (ok (equal (remove :variable-name (names) :key #'first)
                   '((:row-name t min-width editor)
                     (:row-name t min-width sidebar)
                     (:row-name t prefer sidebar)
                     (:row-name t fits window)
                     (:row-name t prefer aside))))))))

(defmacro report-under-another-printer (form)
  "The report of the LOGIC-OPTIMIZE-ERROR that FORM signals, printed with the
printer variables bound to what a report must not depend on."
  `(let ((condition (refusing-condition ,form)))
     (let ((*print-case* :capitalize)
           (*print-length* 1)
           (*print-level* 1)
           (*print-base* 2)
           (*package* (find-package '#:keyword)))
       (princ-to-string condition))))

(deftest the-report-says-what-is-wrong
  (testing ":conflicting-variable"
    (ok (equal (report-under-another-printer
                (make-fact-session (program-of '((:variable x a) (:variable x a :integer)))
                                   :backend (simplex)))
               (lines "optimize-protocol/logic, :conflicting-variable: more than one :variable fact for a pair"
                      "  (:variable x a)"
                      "  (:variable x a :integer)"))))
  (testing ":malformed-fact, constants as in the text of a core"
    (ok (equal (report-under-another-printer
                (make-fact-session (program-of '((:variable "left pane" |Side|)
                                                 (:row f k :<= 2.5 :strong 0)
                                                 (:row f j :near 255)))
                                   :backend (simplex)))
               (lines "optimize-protocol/logic, :malformed-fact: not a fact of the vocabulary: the number of arguments, a kind, a relation, a number, a level or a weight is wrong"
                      "  (:row f j :near 255)"
                      "  (:row f k :<= 5/2 :strong 0)"))))
  (testing ":variable-in-use"
    (multiple-value-bind (fs p) (panel-session)
      (declare (ignore p))
      (add-own-constraint fs nil)
      (ok (equal (report-under-another-printer (update-facts fs :retract '((panel sidebar))))
                 (lines "optimize-protocol/logic, :variable-in-use: a variable that the objective or a constraint the caller added to the session mentions cannot go or change kind"
                        "  (:variable width sidebar)"))))))
