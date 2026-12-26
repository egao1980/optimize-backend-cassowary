(in-package #:optimize-backend-cassowary/logic/tests)

;;; UPDATE-FACTS: facts in, moved values out. Values: the delta of values, the
;;; status, the changes.
;;;
;;; TWO-PANEL-LAYOUT: editor >= 300 and prefers 500 (weight 2), sidebar >= 200
;;; and prefers 250 (weight 1), together inside the window. When the window is
;;; too narrow for both preferences, the sidebar gives way first, down to its
;;; minimum, then the editor.

(defun update-list (fs &rest keys)
  "The three values of UPDATE-FACTS as a list."
  (multiple-value-list (apply #'update-facts fs keys)))

(defun window (fs from to)
  (update-list fs :retract `((window-width ,from)) :assert `((window-width ,to))))

(deftest-parametrize a-window-that-shrinks
    ((backend name)
     :ids (quote ("cassowary" "simplex"))
     :rows '((:cassowary "the Cassowary backend") (:simplex "the simplex backend, re-solving")))
  (testing name
    (let* ((p (two-panel-layout))
           (fs (make-fact-session p :backend (backend-named backend))))
      (testing "with no facts it solves the problem as it stands"
        (ok (equal (update-list fs)
                   '(((width editor nil 500) (width sidebar nil 250)) :optimal nil)))
        (ok (equal (fact-values fs) '((width editor 500) (width sidebar 250)))))
      (testing "nothing changed: nothing moved"
        (ok (equal (update-list fs) '(nil :optimal nil))))
      (testing "700: the sidebar gives 50"
        (ok (equal (window fs 800 700)
                   '(((width sidebar 250 200))
                     :optimal
                     ((:remove-row fits window) (:add-row fits window))))))
      (testing "600: the sidebar is at its minimum, the editor gives 100"
        (ok (equal (window fs 700 600)
                   '(((width editor 500 400))
                     :optimal
                     ((:remove-row fits window) (:add-row fits window)))))
        (ok (equal (fact-values fs) '((width editor 400) (width sidebar 200)))))
      (testing "450 is less than the two minimums: infeasible, the values stay"
        (ok (equal (window fs 600 450)
                   '(nil :infeasible ((:remove-row fits window) (:add-row fits window)))))
        (ok (equal (fact-values fs) '((width editor 400) (width sidebar 200))))
        (ok (equal (value-facts fs) '((:value width editor 400) (:value width sidebar 200))))
        (ok (equal (multiple-value-list (fact-value fs 'width 'editor)) '(400 t)))
        (ok (equal (update-list fs) '(nil :infeasible nil))))
      (testing "without the editor's minimum it is optimal again: 250 and 200"
        (ok (equal (update-list fs :retract '((min-width editor 300)))
                   '(((width editor 400 250))
                     :optimal
                     ((:remove-row min-width editor)))))
        (ok (equal (fact-values fs) '((width editor 250) (width sidebar 200)))))
      (ok (equal (fresh-comparison fs) '(t t t))))))

(deftest-parametrize a-panel-comes-and-goes
    ((backend name)
     :ids (quote ("cassowary" "simplex"))
     :rows '((:cassowary "the Cassowary backend") (:simplex "the simplex backend, re-solving")))
  (testing name
    (let* ((p (two-panel-layout))
           (fs (make-fact-session p :backend (backend-named backend))))
      (update-facts fs)
      (testing "a new variable has no old value; the delta is in the session's order"
        (ok (equal (update-list fs :assert '((panel preview) (prefers preview 100 4)))
                   '(((width sidebar 250 200) (width preview nil 100))
                     :optimal
                     ((:remove-row fits window)
                      (:add-variable width preview :real)
                      (:add-row fits window)
                      (:add-row prefer preview)))))
        (ok (equal (fact-values fs)
                   '((width editor 500) (width sidebar 200) (width preview 100))))
        (ok (equal (value-facts fs)
                   '((:value width editor 500) (:value width preview 100)
                     (:value width sidebar 200)))))
      (testing "a removed variable is in no delta"
        (ok (equal (update-list fs :retract '((panel preview)))
                   '(((width sidebar 200 250))
                     :optimal
                     ((:remove-row fits window)
                      (:remove-row prefer preview)
                      (:remove-variable width preview)
                      (:add-row fits window)))))
        (ok (equal (fact-values fs) '((width editor 500) (width sidebar 250))))))))

(deftest update-facts-writes-to-the-program
  (let* ((p (two-panel-layout))
         (fs (make-fact-session p :backend (cassowary))))
    (update-facts fs :assert '((window-width 700) (colour editor red))
                     :retract '((window-width 800)))
    (ok (equal (stack-logic:program-base-facts p :relation 'window-width)
               '((window-width 700))))
    (ok (equal (stack-logic:program-base-facts p :relation 'colour)
               '((colour editor red))))
    (ok (equal (fact-session-facts fs) (problem-facts p)))))

(deftest when-nobody-handles-the-condition
  (let* ((p (two-panel-layout))
         (fs (make-fact-session p :backend (cassowary))))
    (update-facts fs)
    (let ((before (snapshot fs)))
      (ok (equal (refusal (update-facts fs :assert '((:variable width editor :integer)
                                                     (panel preview)
                                                     (prefers preview 100 4))))
                 '(:conflicting-variable
                   ((:variable width editor) (:variable width editor :integer))
                   t)))
      (testing "the program has the write"
        (ok (equal (stack-logic:program-base-facts p :relation 'panel)
                   '((panel editor) (panel preview) (panel sidebar))))
        (ok (member '(:variable width preview) (problem-facts p) :test #'equal)))
      (testing "the session does not"
        (ok (equal (snapshot fs) before))
        (ok (not (equal (fact-session-facts fs) (problem-facts p))))
        (ok (null (variable-symbol fs 'width 'preview))))
      (testing "once the facts are right SYNCHRONIZE catches up"
        (stack-logic:update p :retract '((:variable width editor :integer)))
        (ok (equal (synchronize fs)
                   '((:remove-row fits window)
                     (:add-variable width preview :real)
                     (:add-row fits window)
                     (:add-row prefer preview))))
        (ok (equal (fact-session-facts fs) (problem-facts p)))
        (ok (equal (update-list fs)
                   '(((width sidebar 250 200) (width preview nil 100)) :optimal nil)))))))

(deftest continue-inside-update-facts
  (let* ((p (two-panel-layout))
         (fs (make-fact-session p :backend (cassowary))))
    (update-facts fs)
    (multiple-value-bind (values log)
        (continuing (update-facts fs :assert '((:row junk x :<< 1) (window-width 700))
                                     :retract '((window-width 800))))
      (ok (equal log '((:malformed-fact ((:row junk x :<< 1))))))
      (ok (equal values
                 '(((width sidebar 250 200))
                   :optimal
                   ((:remove-row fits window) (:add-row fits window)))))
      (ok (not (member '(:row junk x :<< 1) (fact-session-facts fs) :test #'equal)))
      (ok (member '(:row junk x :<< 1) (problem-facts p) :test #'equal)))))

(deftest an-unbounded-objective-is-a-status
  (dolist (backend '(:cassowary :simplex))
    (testing (string-downcase backend)
      (let ((fs (make-fact-session (cost-program) :backend (backend-named backend)
                                                  :objective '(:maximize (cost a)))))
        (ok (equal (update-list fs) '(nil :unbounded nil)))
        (ok (null (fact-values fs)))
        (testing "a row on top and it is optimal"
          (multiple-value-bind (delta status changes)
              (update-facts fs :assert '((:row top a :<= 9) (:term top a cost a 1)))
            (ok (eq status :optimal))
            (ok (equal changes '((:add-row top a))))
            (ok (equal (first delta) '(cost a nil 9))))
          (ok (equal (multiple-value-list (fact-value fs 'cost 'a)) '(9 t))))))))

(deftest budgets
  (dolist (backend '(:cassowary :simplex))
    (testing (string-downcase backend)
      (let ((fs (make-fact-session (two-panel-layout) :backend (backend-named backend))))
        (testing ":budget is the optimize session's"
          (ok (equal (update-list fs :budget 0) '(nil :budget nil)))
          (ok (null (fact-values fs))))
        (testing "optimize-protocol's condition and STORE-VALUE pass through"
          (ok (equal (handler-bind ((stack-optimize:optimize-budget-exceeded
                                      (lambda (c) (store-value 100000 c))))
                       (update-list fs :budget 0))
                     '(((width editor nil 500) (width sidebar nil 250)) :optimal nil))))
        (testing ":logic-budget is the program's"
          (ok (signals (setf *sink* (update-facts fs :assert '((panel preview))
                                                     :logic-budget (stack-logic:make-budget
                                                                    :steps 0)))
                       'stack-logic:logic-budget-exceeded))
          (ok (equal (update-list fs :assert '((window-width 700)) :retract '((window-width 800))
                                     :logic-budget (stack-logic:make-budget :steps 100000))
                     '(((width sidebar 250 200))
                       :optimal
                       ((:remove-row fits window) (:add-row fits window))))))))))
