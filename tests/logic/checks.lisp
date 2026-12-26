(in-package #:optimize-backend-cassowary/logic/tests)

;;; The six checks, their order, CONTINUE, and what an unhandled condition
;;; leaves. REFUSAL gives (REASON FACTS CONTINUE-P).

(defparameter *well-formed*
  '((:variable x a) (:variable x b :real)
    (:row cap a :<= 10) (:term cap a x a 1) (:term cap a x b 1))
  "Facts every check accepts; a test adds its offending facts to them.")

(defun session-with (&rest facts)
  (make-fact-session (program-of (append *well-formed* facts)) :backend (simplex)))

(deftest well-formed-facts-are-accepted
  (ok (equal (rows (session-with))
             '(((cap a) <= (((x a) . 1) ((x b) . 1)) 10)))))

(deftest-parametrize malformed-fact
    ((what fact)
     :rows '(("a variable with one argument" (:variable y))
             ("a variable of an unknown kind" (:variable y a :complex))
             ("a variable with four arguments" (:variable y a :real extra))
             ("a row with three arguments" (:row r a :<=))
             ("a row with seven arguments" (:row r a :<= 1 :weak 1 extra))
             ("a row with an unknown relation" (:row r a :< 1))
             ("a row whose relation is not a keyword" (:row r a <= 1))
             ("a row whose right-hand side is a string" (:row r a :<= "ten"))
             ("a row whose right-hand side is a symbol" (:row r a :<= ten))
             ("a row whose level is a string" (:row r a :<= 1 "strong"))
             ("a row whose level is a number" (:row r a :<= 1 3))
             ("a row with the weight 0" (:row r a :<= 1 :weak 0))
             ("a row with a negative weight" (:row r a :<= 1 :weak -2))
             ("a row whose weight is a string" (:row r a :<= 1 :weak "heavy"))
             ("a term with four arguments" (:term cap a x a))
             ("a term with six arguments" (:term cap a x a 1 2))
             ("a term whose coefficient is a string" (:term cap a x a "two"))
             ("a term whose coefficient is a symbol" (:term cap a x a two))))
  (testing what
    (ok (equal (refusal (session-with fact))
               (list :malformed-fact (list fact) t)))))

(deftest every-malformed-fact-is-listed-sorted
  (ok (equal (refusal (session-with '(:term cap a x a "two") '(:variable y a :complex)
                                    '(:row r a :< 1) '(:variable y) '(:row r a :<=)))
             '(:malformed-fact
               ((:row r a :< 1) (:row r a :<=)
                (:term cap a x a "two")
                (:variable y) (:variable y a :complex))
               t))))

(deftest conflicting-variable
  (testing "every :variable fact of a pair that has more than one"
    (ok (equal (refusal (session-with '(:variable w a) '(:variable w a :real)
                                      '(:variable w b)
                                      '(:variable w c :integer) '(:variable w c :boolean)))
               '(:conflicting-variable
                 ((:variable w a) (:variable w a :real)
                  (:variable w c :boolean) (:variable w c :integer))
                 t))))
  (testing "the same kind twice is still two facts"
    (ok (equal (refusal (session-with '(:variable x b)))
               '(:conflicting-variable ((:variable x b) (:variable x b :real)) t)))))

(deftest conflicting-row
  (ok (equal (refusal (session-with '(:row r a :<= 1) '(:row r a :<= 2)
                                    '(:row r b :>= 0) '(:row r b :>= 0 :weak)
                                    '(:row r c := 0)))
             '(:conflicting-row
               ((:row r a :<= 1) (:row r a :<= 2) (:row r b :>= 0) (:row r b :>= 0 :weak))
               t))))

(deftest unknown-level
  (testing "under the default levels"
    (ok (equal (refusal (session-with '(:row r a :<= 1 :bogus) '(:row r b :<= 1 :weak)
                                      '(:row r c :<= 1 :required) '(:row r d :<= 1 :urgent 2)
                                      '(:row r e :<= 1 strong)))
               '(:unknown-level
                 ((:row r a :<= 1 :bogus) (:row r d :<= 1 :urgent 2) (:row r e :<= 1 strong))
                 t))))
  (testing "under :levels the default levels are not in force"
    (ok (equal (refusal (make-fact-session
                         (program-of '((:row r a :<= 1 :urgent) (:row r b :<= 1 :weak)
                                       (:row r c :<= 1 :required) (:row r d :<= 1 :strong 2)))
                         :backend (simplex) :levels '(:urgent)))
               '(:unknown-level ((:row r b :<= 1 :weak) (:row r d :<= 1 :strong 2)) t)))))

(deftest unknown-row
  (ok (equal (refusal (session-with '(:term q a x a 1) '(:term cap b x a 2)))
             '(:unknown-row ((:term cap b x a 2) (:term q a x a 1)) t))))

(deftest unknown-variable
  (ok (equal (refusal (session-with '(:term cap a y a 3) '(:term cap a x c 1)))
             '(:unknown-variable ((:term cap a x c 1) (:term cap a y a 3)) t))))

(deftest-parametrize the-first-reason-is-signalled
    ((facts reason offending)
     :ids (quote
           ("malformed-before-conflicting-variable"
            "conflicting-variable-before-conflicting-row"
            "conflicting-row-before-unknown-level"
            "unknown-level-before-unknown-row"
            "unknown-row-before-unknown-variable"
            "a-term-of-no-row-and-no-variable-is-an-unknown-row"
            "malformed-before-everything"))
     :rows '((((:variable y) (:variable x a :integer))
              :malformed-fact ((:variable y)))
             (((:variable x a :integer) (:row cap a :<= 11))
              :conflicting-variable ((:variable x a) (:variable x a :integer)))
             (((:row cap a :<= 11) (:row r a :<= 1 :bogus))
              :conflicting-row ((:row cap a :<= 10) (:row cap a :<= 11)))
             (((:row r a :<= 1 :bogus) (:term q a x a 1))
              :unknown-level ((:row r a :<= 1 :bogus)))
             (((:term q a x a 1) (:term cap a y a 3))
              :unknown-row ((:term q a x a 1)))
             (((:term q a y a 1))
              :unknown-row ((:term q a y a 1)))
             (((:term cap a y a 3) (:term q a x a 1) (:row r a :<= 1 :bogus) (:row cap a :<= 11)
               (:variable x a :integer) (:row r b :<= one))
              :malformed-fact ((:row r b :<= one)))))
  (ok (equal (refusal (apply #'session-with facts))
             (list reason offending t))))

(deftest the-condition
  (let* ((p (program-of '((:variable x a) (:variable x a :integer))))
         (c (refusing-condition (make-fact-session p :backend (simplex)))))
    (ok (typep c 'logic-optimize-error))
    (ok (typep c 'stack-logic:logic-error))
    (ok (typep c 'error))
    (ok (eq (stack-logic:logic-error-program c) p))
    (ok (eq (logic-optimize-error-reason c) :conflicting-variable))
    (ok (equal (logic-optimize-error-facts c) '((:variable x a) (:variable x a :integer))))
    (testing "it has a report"
      (ok (plusp (length (princ-to-string c)))))
    (ok (signals (setf *sink* (make-fact-session p :backend (simplex)))
                 'logic-optimize-error))))

(deftest continue-leaves-the-offending-facts-out
  (multiple-value-bind (values log)
      (continuing (session-with '(:row r a :< 1) '(:variable y)))
    (let ((fs (first values)))
      (ok (equal log '((:malformed-fact ((:row r a :< 1) (:variable y))))))
      (ok (equal (fact-session-facts fs)
                 '((:row cap a :<= 10) (:term cap a x a 1) (:term cap a x b 1)
                   (:variable x a) (:variable x b :real))))
      (ok (equal (rows fs) '(((cap a) <= (((x a) . 1) ((x b) . 1)) 10))))
      (testing "the program still holds them"
        (ok (member '(:variable y) (problem-facts (fact-session-program fs)) :test #'equal))))))

(deftest continue-checks-again-from-the-first-reason
  ;; malformed; then (x b) conflicts; then (r a) conflicts; without its row
  ;; the terms of (r a) are orphans; without (x b) a term of (s a) has no
  ;; variable.
  (multiple-value-bind (values log)
      (continuing
       (make-fact-session
        (program-of '((:variable x a) (:variable x b) (:variable x b :integer)
                      (:row r a :<= 1) (:row r a :<= 2)
                      (:term r a x a 1) (:term r a x b 1)
                      (:row s a :>= 0) (:term s a x a 1) (:term s a x b 3)
                      (:row bad a :<< 1)))
        :backend (simplex)))
    (let ((fs (first values)))
      (ok (equal log
                 '((:malformed-fact ((:row bad a :<< 1)))
                   (:conflicting-variable ((:variable x b) (:variable x b :integer)))
                   (:conflicting-row ((:row r a :<= 1) (:row r a :<= 2)))
                   (:unknown-row ((:term r a x a 1) (:term r a x b 1)))
                   (:unknown-variable ((:term s a x b 3))))))
      (ok (equal (fact-session-facts fs)
                 '((:row s a :>= 0) (:term s a x a 1) (:variable x a))))
      (ok (equal (variables fs) '((x a))))
      (ok (equal (rows fs) '(((s a) >= (((x a) . 1)) 0)))))))

(deftest unhandled-there-is-no-session-and-the-program-is-untouched
  (let* ((p (program-of '((:variable x a) (:variable x a :integer))))
         (before (stack-logic:program-facts p)))
    (ok (equal (first (refusal (make-fact-session p :backend (simplex))))
               :conflicting-variable))
    (ok (equal (stack-logic:program-facts p) before))))
