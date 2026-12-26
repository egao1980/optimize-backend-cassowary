(in-package #:optimize-backend-cassowary/logic/tests)

;;; CORE-EXPLANATION-TEXT. The contract author's reading where the brief is
;;; silent: the lines are joined by newlines and there is none after the last
;;; (as OPTIMIZE-PROTOCOL/ACCEPTANCE:JUDGEMENT-EXPLANATION has it).

(defun core-text (program &rest keys)
  (core-explanation-text
   (apply #'explain-core (make-fact-session program :backend (simplex)) keys)))

(deftest the-text-of-the-brief
  ;; The brief's example, to the letter. Variables are free, so the window's
  ;; row and the sidebar's minimum alone conflict only when the editor's width
  ;; does not count: here a second rule takes it out of the sum again (its
  ;; two terms add to 0, and a coefficient of 0 is no term). Both :term facts
  ;; are facts of the row, so (panel editor) is under it.
  (let ((p (program-of '((panel editor) (panel sidebar)
                         (min-width sidebar 600) (window-width 500))
                       (append *panel-rules*
                               '((rule (:term fits window width editor -1)
                                  :- (panel editor) (window-width ?w)))))))
    (ok (equal (core-text p)
               (lines "infeasible: 2 rows cannot hold together"
                      "  (:row fits window :<= 500)"
                      "    (panel editor)"
                      "    (panel sidebar)"
                      "    (window-width 500)"
                      "  (:row min-width sidebar :>= 600)"
                      "    (min-width sidebar 600)"
                      "    (panel sidebar)")))))

(deftest the-text-of-three-rows
  (ok (equal (core-text (narrow-window))
             (lines "infeasible: 3 rows cannot hold together"
                    "  (:row fits window :<= 500)"
                    "    (panel editor)"
                    "    (panel sidebar)"
                    "    (window-width 500)"
                    "  (:row min-width editor :>= 0)"
                    "    (min-width editor 0)"
                    "    (panel editor)"
                    "  (:row min-width sidebar :>= 600)"
                    "    (min-width sidebar 600)"
                    "    (panel sidebar)"))))

(deftest the-text-of-one-row
  (testing "a base fact has nothing under it: the fact itself is left out"
    (ok (equal (core-text (program-of '((:variable x a) (:row never a :>= 1))))
               (lines "infeasible: 1 row cannot hold"
                      "  (:row never a :>= 1)"))))
  (testing "a derived constant row"
    (ok (equal (core-text (program-of '((needs 5))
                                      '((rule (:row never a :>= ?n) :- (needs ?n)))))
               (lines "infeasible: 1 row cannot hold"
                      "  (:row never a :>= 5)"
                      "    (needs 5)")))))

(deftest how-constants-are-printed
  ;; Symbols by name in lower case and without a package, keywords with their
  ;; colon, numbers as rationals, strings in double quotes.
  (ok (equal (core-text
              (program-of '((:variable "left pane" :w)
                            (:row "min width" |Side| :>= 1.5 :required)
                            (:term "min width" |Side| "left pane" :w 1)
                            (:row "max width" |Side| :<= -3)
                            (:term "max width" |Side| "left pane" :w 0.5))))
             (lines "infeasible: 2 rows cannot hold together"
                    "  (:row \"max width\" side :<= -3)"
                    "    (:term \"max width\" side \"left pane\" :w 1/2)"
                    "  (:row \"min width\" side :>= 3/2 :required)"
                    "    (:term \"min width\" side \"left pane\" :w 1)")))
  (testing "whatever the printer is bound to"
    (ok (equal (let ((*print-case* :capitalize)
                     (*package* (find-package '#:keyword)))
                 (core-text (program-of '((:variable x a) (:row never a :>= 255)))))
               (lines "infeasible: 1 row cannot hold"
                      "  (:row never a :>= 255)")))))

(deftest the-text-of-a-core-that-need-not-be-minimal
  (let* ((fs (make-fact-session (crowded-window) :backend (simplex)))
         (ce (explain-core fs :minimal nil))
         (text (core-explanation-text ce))
         (count (length (core-explanation-ids ce))))
    (testing "the head line counts the core"
      (ok (equal (subseq text 0 (position #\Newline text))
                 (format nil "infeasible: ~D rows cannot hold together" count))))
    (testing "one line two spaces in per core fact, in the order of the core"
      (ok (equal (loop for line in (rest (uiop:split-string text :separator '(#\Newline)))
                       when (and (> (length line) 2) (char/= (char line 2) #\Space))
                         collect line)
                 (loop for (nil f k rel rhs) in (core-explanation-core ce)
                       collect (format nil "  (:row ~(~A ~A :~A~) ~D)" f k rel rhs)))))))
