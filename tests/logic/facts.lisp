(in-package #:optimize-backend-cassowary/logic/tests)

;;; The vocabulary and PROBLEM-FACTS.

(deftest problem-facts-of-base-facts
  (testing "the vocabulary"
    (ok (equal +vocabulary+ '(:variable :row :term))))
  (testing "only the three relations, sorted by FACT<"
    (let ((p (program-of '((:variable x a) (:value x a 3) (colour a red)
                           (:term cap a x a 2) (:row cap a :<= 10)))))
      (ok (equal (problem-facts p)
                 '((:row cap a :<= 10) (:term cap a x a 2) (:variable x a))))))
  (testing "a program without vocabulary facts"
    (ok (null (problem-facts (program-of '((panel a)))))))
  (testing "every arity of a relation; numbers before strings before symbols"
    (let ((p (program-of '((:variable w b) (:variable w a :real) (:variable "s" 3)
                           (:variable 2 w) (:variable :k w)
                           (:row f a :<= 2 :weak 1/2) (:row f a :<= 2)
                           (:term f a w a 5/2) (:term f a w a -1)))))
      (ok (equal (problem-facts p)
                 '((:row f a :<= 2) (:row f a :<= 2 :weak 1/2)
                   (:term f a w a -1) (:term f a w a 5/2)
                   (:variable 2 w) (:variable "s" 3) (:variable :k w)
                   (:variable w a :real) (:variable w b)))))))

(deftest problem-facts-derived-by-rules
  (let ((p (panels '(panel sidebar) '(panel editor)
                   '(min-width sidebar 200) '(window-width 800))))
    (ok (equal (problem-facts p)
               '((:row fits window :<= 800)
                 (:row min-width sidebar :>= 200)
                 (:term fits window width editor 1)
                 (:term fits window width sidebar 1)
                 (:term min-width sidebar width sidebar 1)
                 (:variable width editor)
                 (:variable width sidebar))))
    (testing "they follow the model"
      (stack-logic:update p :assert '((min-width editor 300)) :retract '((panel sidebar)))
      (ok (equal (problem-facts p)
                 '((:row fits window :<= 800)
                   (:row min-width editor :>= 300)
                   (:term fits window width editor 1)
                   (:term min-width editor width editor 1)
                   (:variable width editor)))))))

(deftest problem-facts-reads-floats-as-logic-protocol-does
  (let ((p (program-of '((:variable x a) (:row cap a :<= 2.5) (:term cap a x a 0.5)))))
    (ok (equal (problem-facts p)
               '((:row cap a :<= 5/2) (:term cap a x a 1/2) (:variable x a))))))
