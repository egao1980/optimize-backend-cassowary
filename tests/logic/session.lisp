(in-package #:optimize-backend-cassowary/logic/tests)

;;; MAKE-FACT-SESSION: the problem a program's vocabulary facts are.

(defun budget-program ()
  (program-of '((:variable x a) (:variable x b)
                (:row tie ab := 0) (:term tie ab x a 1) (:term tie ab x b -1)
                (:row low a :>= 1) (:term low a x a 1)
                (:row cap total :<= 10) (:term cap total x a 1) (:term cap total x b 2))))

(deftest session-from-base-facts
  (let* ((p (budget-program))
         (backend (cassowary))
         (fs (make-fact-session p :backend backend)))
    (ok (typep fs 'fact-session))
    (ok (eq (fact-session-program fs) p))
    (ok (typep (fact-session-session fs) 'stack-optimize:session))
    (ok (eq (stack-optimize:session-backend (fact-session-session fs)) backend))
    (testing "the problem is the session's problem"
      (ok (equal (stack-optimize:problem-form (fact-session-problem fs))
                 (stack-optimize:problem-form
                  (stack-optimize:session-problem (fact-session-session fs))))))
    (testing "the facts it reflects"
      (ok (equal (fact-session-facts fs)
                 '((:row cap total :<= 10) (:row low a :>= 1) (:row tie ab := 0)
                   (:term cap total x a 1) (:term cap total x b 2)
                   (:term low a x a 1)
                   (:term tie ab x a 1) (:term tie ab x b -1)
                   (:variable x a) (:variable x b))))
      (ok (equal (fact-session-facts fs) (problem-facts p))))
    (testing "variables, then one row per :row fact, in FACT< order"
      (ok (equal (variables fs) '((x a) (x b))))
      (ok (equal (kinds fs) '(:real :real)))
      (ok (equal (rows fs)
                 '(((cap total) <= (((x a) . 1) ((x b) . 2)) 10)
                   ((low a) >= (((x a) . 1)) 1)
                   ((tie ab) = (((x a) . 1) ((x b) . -1)) 0))))
      (ok (null (soft-rows fs))))
    (testing "no objective, the default levels"
      (ok (null (stack-optimize:problem-objective (fact-session-problem fs))))
      (ok (equal (stack-optimize:problem-levels (fact-session-problem fs))
                 '(:strong :medium :weak))))
    (testing "it does not solve"
      (ok (null (stack-optimize:session-status (fact-session-session fs))))
      (ok (null (stack-optimize:session-values (fact-session-session fs)))))))

(deftest session-from-derived-facts
  (let ((fs (make-fact-session (two-panels) :backend (cassowary))))
    (ok (equal (variables fs) '((width editor) (width sidebar))))
    (ok (equal (rows fs)
               '(((fits window) <= (((width editor) . 1) ((width sidebar) . 1)) 800)
                 ((min-width editor) >= (((width editor) . 1)) 300)
                 ((min-width sidebar) >= (((width sidebar) . 1)) 200))))
    (ok (null (soft-rows fs)))))

(deftest order-is-fact-order-not-assertion-order
  (let ((fs (make-fact-session
             (program-of '((:variable z k) (:variable a k) (:variable m k :real)
                           (:row second r :<= 2) (:term second r z k 1) (:term second r a k 3)
                           (:row first r :>= 1) (:term first r m k 1) (:term first r z k 2)
                           (:term first r a k 4)))
             :backend (cassowary))))
    (ok (equal (variables fs) '((a k) (m k) (z k))))
    (testing "an explicit :real is a real variable"
      (ok (equal (kinds fs) '(:real :real :real))))
    (testing "rows in FACT< order, terms in the order of the variables"
      (ok (equal (rows fs)
                 '(((first r) >= (((a k) . 4) ((m k) . 1) ((z k) . 2)) 1)
                   ((second r) <= (((a k) . 3) ((z k) . 1)) 2)))))))

(deftest terms-add
  (let ((fs (make-fact-session
             (program-of '((:variable x a) (:variable x b)
                           ;; 1 + 2 on (x a)
                           (:row sum r :<= 6) (:term sum r x a 1) (:term sum r x a 2)
                           (:term sum r x b 1/2)
                           ;; 5 - 5 on (x a): no term
                           (:row zero r :>= -1) (:term zero r x a 5) (:term zero r x a -5)
                           (:term zero r x b 4)
                           ;; a coefficient of 0 is no term
                           (:row nil0 r := 0) (:term nil0 r x a 0)
                           ;; a row with no terms is the constant row
                           (:row none r :<= 3)))
             :backend (cassowary))))
    (ok (equal (rows fs)
               '(((nil0 r) = nil 0)
                 ((none r) <= nil 3)
                 ((sum r) <= (((x a) . 3) ((x b) . 1/2)) 6)
                 ((zero r) >= (((x b) . 4)) -1))))
    (testing "the session still reflects every :term fact"
      (ok (= 7 (count :term (fact-session-facts fs) :key #'first))))))

(deftest floats-are-exact-rationals
  (let ((fs (make-fact-session
             (program-of '((:variable x a) (:row cap a :<= 2.5) (:term cap a x a 0.5)))
             :backend (cassowary))))
    (ok (equal (rows fs) '(((cap a) <= (((x a) . 1/2)) 5/2))))))

(deftest kinds-of-variables
  (let ((fs (make-fact-session
             (program-of '((:variable n a :integer) (:variable b a :boolean)
                           (:variable r a :real) (:variable d a)
                           (:row cap a :<= 9) (:term cap a n a 1) (:term cap a b a 1)))
             :backend (simplex))))
    (ok (equal (variables fs) '((b a) (d a) (n a) (r a))))
    (ok (equal (kinds fs) '(:boolean :real :integer :real)))
    (ok (equal (mapcar (lambda (s) (variable-key fs s))
                       (stack-optimize:problem-integer-variables (fact-session-problem fs)))
               '((b a) (n a))))
    (testing "variables are free; a Boolean has its range from optimize-protocol"
      (ok (equal (rows fs)
                 '(((cap a) <= (((b a) . 1) ((n a) . 1)) 9)
                   ((:lower (b a)) >= (((b a) . 1)) 0)
                   ((:upper (b a)) <= (((b a) . 1)) 1)))))))

(deftest strengths
  (let ((fs (make-fact-session
             (program-of '((:variable x a)
                           (:row r1 a :>= 1) (:term r1 a x a 1)
                           (:row r2 a :>= 2 :required) (:term r2 a x a 1)
                           (:row r3 a := 3 :strong) (:term r3 a x a 1)
                           (:row r4 a := 4 :weak 5/2) (:term r4 a x a 1)
                           (:row r5 a :<= 5 :medium 2) (:term r5 a x a 1)))
             :backend (cassowary))))
    (testing "no level and :required are required rows"
      (ok (equal (rows fs)
                 '(((r1 a) >= (((x a) . 1)) 1)
                   ((r2 a) >= (((x a) . 1)) 2)))))
    (testing "a level alone has the weight 1"
      (ok (equal (soft-rows fs)
                 '(((r3 a) = (((x a) . 1)) 3 :strong 1)
                   ((r4 a) = (((x a) . 1)) 4 :weak 5/2)
                   ((r5 a) <= (((x a) . 1)) 5 :medium 2)))))
    (testing "the strong row wins over the weak one"
      (ok (eq :optimal (nth-value 1 (update-facts fs))))
      (ok (equal (fact-values fs) '((x a 3)))))))

(deftest levels-are-passed-through
  (let ((fs (make-fact-session
             (program-of '((:variable x a)
                           (:row must a := 1 :must) (:term must a x a 1)
                           (:row nice a := 2 :nice 3) (:term nice a x a 1)
                           (:row hard a :>= 0 :required) (:term hard a x a 1)))
             :backend (cassowary) :levels '(:must :nice))))
    (ok (equal (stack-optimize:problem-levels (fact-session-problem fs)) '(:must :nice)))
    (ok (equal (rows fs) '(((hard a) >= (((x a) . 1)) 0))))
    (ok (equal (soft-rows fs)
               '(((must a) = (((x a) . 1)) 1 :must 1)
                 ((nice a) = (((x a) . 1)) 2 :nice 3))))
    (ok (eq :optimal (nth-value 1 (update-facts fs))))
    (ok (equal (fact-values fs) '((x a 1))))))

(deftest violation-is-passed-through
  (let ((p (program-of '((:variable x a) (:row low a :>= 1) (:term low a x a 1)))))
    (testing "given"
      (let ((fs (make-fact-session p :backend (cassowary) :violation :squared)))
        (ok (equal (stack-optimize:problem-violation (fact-session-problem fs))
                   (stack-optimize:problem-violation
                    (stack-optimize:make-problem :violation :squared))))
        (ok (equal (getf (rest (stack-optimize:problem-form (fact-session-problem fs)))
                         :violation)
                   :squared))))
    (testing "not given"
      (let ((fs (make-fact-session p :backend (cassowary))))
        (ok (equal (stack-optimize:problem-violation (fact-session-problem fs))
                   (stack-optimize:problem-violation (stack-optimize:make-problem))))
        (ok (null (getf (rest (stack-optimize:problem-form (fact-session-problem fs)))
                        :violation)))))))

(deftest the-backend
  (let ((p (budget-program)))
    (testing ":backend NIL is the default backend"
      (let* ((default (cassowary))
             (fs (let ((stack-optimize:*optimize-backend* default))
                   (make-fact-session p))))
        (ok (eq (stack-optimize:session-backend (fact-session-session fs)) default))))
    (testing "no backend at all is optimize-protocol's condition"
      (ok (signals (let ((stack-optimize:*optimize-backend* nil))
                     (setf *sink* (make-fact-session p)))
                   'stack-optimize:optimize-no-backend)))
    (testing "and its USE-BACKEND restart goes on"
      (let* ((other (simplex))
             (fs (handler-bind ((stack-optimize:optimize-no-backend
                                  (lambda (c) (stack-optimize:use-backend other c))))
                   (let ((stack-optimize:*optimize-backend* nil))
                     (make-fact-session p)))))
        (ok (eq (stack-optimize:session-backend (fact-session-session fs)) other))
        (ok (equal (variables fs) '((x a) (x b))))))))

(deftest an-empty-problem
  (let ((fs (make-fact-session (program-of '((panel a))) :backend (cassowary))))
    (ok (null (fact-session-facts fs)))
    (ok (null (variables fs)))
    (ok (null (rows fs)))
    (ok (null (name-facts fs)))))

(deftest name-facts-of-a-fresh-session
  (let* ((fs (make-fact-session (budget-program) :backend (cassowary)))
         (names (name-facts fs)))
    (testing "the variables, then the rows, each in the session's order"
      (ok (equal names
                 (list (list :variable-name (variable-symbol fs 'x 'a) 'x 'a)
                       (list :variable-name (variable-symbol fs 'x 'b) 'x 'b)
                       (list :row-name (row-symbol fs 'cap 'total) 'cap 'total)
                       (list :row-name (row-symbol fs 'low 'a) 'low 'a)
                       (list :row-name (row-symbol fs 'tie 'ab) 'tie 'ab)))))
    (testing "the symbols are the problem's names and ids"
      (ok (equal (mapcar #'second (subseq names 0 2))
                 (mapcar #'stack-optimize:variable-name
                         (stack-optimize:problem-variables (fact-session-problem fs)))))
      (ok (equal (mapcar #'second (subseq names 2))
                 (mapcar #'first (stack-optimize:problem-rows (fact-session-problem fs))))))
    (testing "they are ground atoms a program takes"
      (ok (every #'stack-logic:ground-atom-p names))
      (ok (= 5 (length (stack-logic:program-facts (program-of names))))))))
