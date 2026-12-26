(in-package #:optimize-backend-cassowary/logic/tests)

;;; EXPLAIN-CORE: an infeasible core back to the facts and rules behind it.

(defun narrow-window ()
  "The editor at least 0, the sidebar at least 600, a window of 500: the
three rows cannot hold together, and any two can (variables are free)."
  (panels '(panel editor) '(panel sidebar)
          '(min-width editor 0) '(min-width sidebar 600) '(window-width 500)))

(defun crowded-window ()
  "Three panels of at least 200 in a window of 500. The maximum and the
preference have no part in the conflict."
  (layout '(panel a) '(panel b) '(panel c)
          '(min-width a 200) '(min-width b 200) '(min-width c 200)
          '(max-width a 900) '(prefers a 100 1) '(window-width 500)))

(defun status-of (program)
  "The status of a fresh session on PROGRAM."
  (nth-value 1 (update-facts (make-fact-session program :backend (simplex)))))

(defun core-program (fs ce &optional without)
  "A program holding only the facts of the core CE, and the :variable facts
their terms need; less the row fact WITHOUT and its terms."
  (program-of
   (append (remove :variable (fact-session-facts fs) :key #'first :test-not #'eq)
           (remove-if (lambda (fact)
                        (and without
                             (member (first fact) '(:row :term))
                             (equal (subseq fact 1 3) (subseq without 1 3))))
                      (core-explanation-facts ce)))))

(deftest no-core-when-the-rows-can-hold
  (let ((fs (make-fact-session (two-panels) :backend (cassowary))))
    (ok (null (explain-core fs)))
    (ok (null (explain-core fs :minimal nil)))
    (update-facts fs)
    (ok (null (explain-core fs)))))

(deftest-parametrize a-conflict-produced-by-rules
    ((backend name)
     :ids (quote ("cassowary" "simplex"))
     :rows '((:cassowary "the Cassowary backend") (:simplex "the simplex backend")))
  (testing name
    (let* ((p (narrow-window))
           (fs (make-fact-session p :backend (backend-named backend)))
           (ce (explain-core fs))
           (rules (stack-logic:program-rules p)))
      (ok (typep ce 'core-explanation))
      (testing "the ids are the core optimize-protocol gives"
        (ok (equal (core-explanation-ids ce)
                   (list (row-symbol fs 'fits 'window)
                         (row-symbol fs 'min-width 'editor)
                         (row-symbol fs 'min-width 'sidebar))))
        (ok (equal (core-explanation-ids ce)
                   (stack-optimize:session-infeasible-core (fact-session-session fs)))))
      (testing "the core: the :row fact per id, in that order"
        (ok (equal (core-explanation-core ce)
                   '((:row fits window :<= 500)
                     (:row min-width editor :>= 0)
                     (:row min-width sidebar :>= 600)))))
      (testing "the facts: those and the :term facts of their rows, sorted"
        (ok (equal (core-explanation-facts ce)
                   '((:row fits window :<= 500)
                     (:row min-width editor :>= 0)
                     (:row min-width sidebar :>= 600)
                     (:term fits window width editor 1)
                     (:term fits window width sidebar 1)
                     (:term min-width editor width editor 1)
                     (:term min-width sidebar width sidebar 1)))))
      (testing "the proofs: one per fact, in that order, each a proof of its fact"
        (let ((proofs (core-explanation-proofs ce)))
          (ok (equal (mapcar #'car proofs) (core-explanation-facts ce)))
          (ok (every (lambda (entry) (typep (cdr entry) 'stack-logic:proof)) proofs))
          (ok (every (lambda (entry) (equal (stack-logic:proof-fact (cdr entry)) (car entry)))
                     proofs))
          (ok (notany (lambda (entry) (stack-logic:proof-base-p (cdr entry))) proofs))
          (ok (equal (stack-logic:proof-base-facts
                      (cdr (assoc '(:row min-width sidebar :>= 600) proofs :test #'equal)))
                     '((min-width sidebar 600) (panel sidebar))))
          (ok (equal (stack-logic:proof-base-facts
                      (cdr (assoc '(:term fits window width editor 1) proofs :test #'equal)))
                     '((panel editor) (window-width 500))))))
      (testing "the base facts under the proofs, each once, sorted"
        (ok (equal (core-explanation-base-facts ce)
                   '((min-width editor 0) (min-width sidebar 600)
                     (panel editor) (panel sidebar) (window-width 500)))))
      (testing "the rules the proofs apply, each once, in order of first use"
        ;; *PANEL-RULES*: 0 the variable, 1 the minimum's row, 2 its term,
        ;; 3 the window's row, 4 its terms.
        (let ((used (core-explanation-rules ce)))
          (ok (= 4 (length used)))
          (ok (every #'eq used
                     (list (nth 3 rules) (nth 1 rules) (nth 4 rules) (nth 2 rules))))))
      (testing "explaining solves nothing and changes nothing"
        (ok (null (stack-optimize:session-status (fact-session-session fs))))
        (ok (equal (fact-session-facts fs) (problem-facts p)))))))

(deftest the-core-is-irreducible
  (let* ((p (crowded-window))
         (fs (make-fact-session p :backend (simplex)))
         (ce (explain-core fs)))
    (testing "only the rows of the conflict, in row order"
      (ok (equal (core-explanation-core ce)
                 '((:row fits window :<= 500)
                   (:row min-width a :>= 200)
                   (:row min-width b :>= 200)
                   (:row min-width c :>= 200))))
      (ok (equal (core-explanation-base-facts ce)
                 '((min-width a 200) (min-width b 200) (min-width c 200)
                   (panel a) (panel b) (panel c) (window-width 500)))))
    (testing "a program with only the core's facts is infeasible"
      (ok (eq :infeasible (status-of (core-program fs ce)))))
    (testing "and feasible without any one of its rows"
      (dolist (row (core-explanation-core ce))
        (ok (eq :optimal (status-of (core-program fs ce row))))))))

(deftest a-core-that-need-not-be-minimal
  (let* ((p (crowded-window))
         (fs (make-fact-session p :backend (simplex)))
         (ce (explain-core fs :minimal nil))
         (ids (stack-optimize:session-infeasible-core (fact-session-session fs) :minimal nil)))
    (ok (equal (core-explanation-ids ce) ids))
    (ok (equal (core-explanation-core ce)
               (loop for id in ids
                     collect (find (row-key fs id) (fact-session-facts fs)
                                   :test (lambda (key fact)
                                           (and (eq (first fact) :row)
                                                (equal (subseq fact 1 3) key)))))))
    (ok (subsetp '((:row fits window :<= 500) (:row min-width a :>= 200)
                   (:row min-width b :>= 200) (:row min-width c :>= 200))
                 (core-explanation-core ce) :test #'equal))
    (ok (eq :infeasible (status-of (core-program fs ce))))))

(deftest a-bound-in-the-core-is-the-variable-fact
  ;; flag is 0 or 1 and must be at least 2. The range of a Boolean cannot be
  ;; left out of a problem, so the minimal core is the row alone; a core that
  ;; need not be minimal names the bound too (optimize-backend-simplex 0.2.0
  ;; does: this test holds it to that), and a bound id is the :variable fact.
  (let* ((p (program-of '((:variable flag on :boolean)
                          (:row force on :>= 2) (:term force on flag on 1))))
         (fs (make-fact-session p :backend (simplex)))
         (row (row-symbol fs 'force 'on))
         (flag (variable-symbol fs 'flag 'on)))
    (testing ":minimal t"
      (let ((ce (explain-core fs)))
        (ok (equal (core-explanation-ids ce) (list row)))
        (ok (equal (core-explanation-core ce) '((:row force on :>= 2))))
        (ok (equal (core-explanation-facts ce)
                   '((:row force on :>= 2) (:term force on flag on 1))))
        (ok (equal (core-explanation-text ce)
                   (lines "infeasible: 1 row cannot hold"
                          "  (:row force on :>= 2)"
                          "    (:term force on flag on 1)")))))
    (testing ":minimal nil"
      (let ((ce (explain-core fs :minimal nil)))
        (ok (equal (core-explanation-ids ce) (list row (list :upper flag))))
        (ok (equal (core-explanation-core ce)
                   '((:row force on :>= 2) (:variable flag on :boolean))))
        (ok (equal (core-explanation-facts ce)
                   '((:row force on :>= 2) (:term force on flag on 1)
                     (:variable flag on :boolean))))
        (ok (equal (mapcar #'car (core-explanation-proofs ce)) (core-explanation-facts ce)))
        (ok (every (lambda (entry) (stack-logic:proof-base-p (cdr entry)))
                   (core-explanation-proofs ce)))
        (ok (equal (core-explanation-base-facts ce) (core-explanation-facts ce)))
        (ok (null (core-explanation-rules ce)))
        (ok (equal (core-explanation-text ce)
                   (lines "infeasible: 2 rows cannot hold together"
                          "  (:row force on :>= 2)"
                          "    (:term force on flag on 1)"
                          "  (:variable flag on :boolean)")))))))

(deftest a-core-of-base-facts
  (let* ((p (program-of '((:variable x a) (:variable x b)
                          (:row high a :>= 5) (:term high a x a 1)
                          (:row low a :<= 3) (:term low a x a 2) (:term low a x a -1)
                          (:row other b :>= 0) (:term other b x b 1))))
         (fs (make-fact-session p :backend (cassowary)))
         (ce (explain-core fs)))
    (ok (equal (core-explanation-core ce) '((:row high a :>= 5) (:row low a :<= 3))))
    (testing "every :term fact of a core row, also those that only add up"
      (ok (equal (core-explanation-facts ce)
                 '((:row high a :>= 5) (:row low a :<= 3)
                   (:term high a x a 1) (:term low a x a -1) (:term low a x a 2)))))
    (ok (equal (core-explanation-base-facts ce) (core-explanation-facts ce)))
    (ok (every (lambda (entry) (stack-logic:proof-base-p (cdr entry)))
               (core-explanation-proofs ce)))
    (ok (null (core-explanation-rules ce)))))

(deftest the-core-of-a-session-that-changed
  ;; The ids come in the session's row order, which is its history; the core
  ;; facts follow the ids.
  (let* ((p (two-panels))
         (fs (make-fact-session p :backend (cassowary))))
    (ok (eq :optimal (nth-value 1 (update-facts fs))))
    (ok (eq :infeasible
            (nth-value 1 (update-facts fs :assert '((min-width sidebar 600) (window-width 500))
                                          :retract '((min-width sidebar 200)
                                                     (window-width 800))))))
    (let ((ce (explain-core fs)))
      (ok (equal (core-explanation-ids ce)
                 (stack-optimize:session-infeasible-core (fact-session-session fs))))
      (ok (equal (core-explanation-core ce)
                 (loop for id in (core-explanation-ids ce)
                       for (f k) = (row-key fs id)
                       collect (find-if (lambda (fact)
                                          (and (eq (first fact) :row)
                                               (eq (second fact) f) (eq (third fact) k)))
                                        (fact-session-facts fs)))))
      (ok (same-members-p (core-explanation-core ce)
                          '((:row fits window :<= 500)
                            (:row min-width editor :>= 300)
                            (:row min-width sidebar :>= 600))))
      (ok (equal (core-explanation-base-facts ce)
                 '((min-width editor 300) (min-width sidebar 600)
                   (panel editor) (panel sidebar) (window-width 500)))))
    (testing "after the conflicting fact is retracted there is no core"
      (ok (eq :optimal (nth-value 1 (update-facts fs :retract '((min-width sidebar 600))))))
      (ok (null (explain-core fs))))))

(deftest a-fact-that-is-no-longer-in-the-model
  (let* ((p (program-of '((:variable x a) (:row never a :>= 1))))
         (fs (make-fact-session p :backend (cassowary))))
    (ok (equal (core-explanation-core (explain-core fs)) '((:row never a :>= 1))))
    (stack-logic:update p :retract '((:row never a :>= 1)))
    (testing "the reason, the fact, no CONTINUE"
      (ok (equal (refusal (explain-core fs))
                 '(:not-in-model ((:row never a :>= 1)) nil))))
    (let ((c (refusing-condition (explain-core fs))))
      (ok (eq (stack-logic:logic-error-program c) p)))
    (testing "SYNCHRONIZE, and the conflict is gone"
      (ok (equal (synchronize fs) '((:remove-row never a))))
      (ok (null (explain-core fs))))))
