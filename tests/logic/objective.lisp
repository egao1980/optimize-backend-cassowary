(in-package #:optimize-backend-cassowary/logic/tests)

;;; :OBJECTIVE: an optimize-protocol objective with pairs for variables.

(defun cost-program (&rest more)
  "cost a >= 2, cost b >= 3, cost a + cost b >= 7."
  (program-of (append '((:variable cost a) (:variable cost b)
                        (:row need a :>= 2) (:term need a cost a 1)
                        (:row need b :>= 3) (:term need b cost b 1)
                        (:row both ab :>= 7) (:term both ab cost a 1) (:term both ab cost b 1))
                      more)))

(defun objective-terms (fs)
  "(SENSE TERMS CONSTANT) of the problem's objective, pairs for symbols."
  (multiple-value-bind (sense terms constant)
      (stack-optimize:problem-objective-terms (fact-session-problem fs))
    (list sense (keyed-terms fs terms) constant)))

(deftest no-objective
  (let ((fs (make-fact-session (cost-program) :backend (cassowary))))
    (ok (null (stack-optimize:problem-objective (fact-session-problem fs))))
    (ok (equal (objective-terms fs) '(nil nil 0)))))

(deftest an-objective-over-pairs
  (dolist (backend '(:cassowary :simplex))
    (testing (string-downcase backend)
      (let ((fs (make-fact-session (cost-program) :backend (backend-named backend)
                                   :objective '(:minimize (+ (cost a) (* 2 (cost b)))))))
        (ok (equal (objective-terms fs)
                   '(:minimize (((cost a) . 1) ((cost b) . 2)) 0)))
        (testing "the dearer one is kept at its least: 4 + 2 * 3"
          (multiple-value-bind (delta status) (update-facts fs)
            (ok (eq status :optimal))
            (ok (equal delta '((cost a nil 4) (cost b nil 3)))))
          (ok (equal (fact-values fs) '((cost a 4) (cost b 3)))))))))

(deftest maximize
  (let ((fs (make-fact-session (cost-program) :backend (simplex)
                               :objective '(:maximize (- (* -1 (cost a)) (* 2 (cost b)))))))
    (ok (equal (objective-terms fs)
               '(:maximize (((cost a) . -1) ((cost b) . -2)) 0)))
    (ok (eq :optimal (nth-value 1 (update-facts fs))))
    (ok (equal (fact-values fs) '((cost a 4) (cost b 3))))))

(deftest-parametrize what-is-a-pair-and-what-an-operator
    ((objective terms constant)
     :ids (quote
           ("a-pair-alone" "plus-of-one" "minus-of-one" "times-of-one"
            "minus-of-minus" "sum-product-quotient-constant"))
     :rows '(((:minimize (cost a)) (((cost a) . 1)) 0)
             ((:minimize (+ (cost a))) (((cost a) . 1)) 0)
             ((:minimize (- (cost a))) (((cost a) . -1)) 0)
             ((:minimize (* (cost a))) (((cost a) . 1)) 0)
             ((:minimize (- (- (cost b)))) (((cost b) . 1)) 0)
             ((:minimize (+ (* 3 (cost a)) (/ (cost b) 2) 5))
              (((cost a) . 3) ((cost b) . 1/2)) 5)))
  ;; A two-element list whose head is not named + - * / or square is a
  ;; variable; (- (cost a)) is the operator on the pair.
  (let ((fs (make-fact-session (cost-program) :backend (simplex) :objective objective)))
    (ok (equal (objective-terms fs) (list :minimize terms constant)))))

(deftest square-is-an-operator-name
  ;; (square (cost a)) is a quadratic term on the pair (cost a), which the
  ;; simplex backend does not take: optimize-protocol's own condition, and not
  ;; an unknown variable named SQUARE.
  (ok (signals (setf *sink* (make-fact-session (cost-program) :backend (simplex)
                                               :objective '(:minimize (square (cost a)))))
               'stack-optimize:optimize-unsupported)))

(deftest pairs-of-other-constants
  (let ((fs (make-fact-session
             (program-of '((:variable :price 1) (:variable "unit cost" 2)))
             :backend (simplex)
             :objective '(:minimize (+ (:price 1) (* 2 ("unit cost" 2)))))))
    (ok (equal (objective-terms fs)
               '(:minimize (((:price 1) . 1) (("unit cost" 2) . 2)) 0)))))

(deftest a-lex-objective
  (dolist (backend '(:cassowary :simplex))
    (testing (string-downcase backend)
      (let ((fs (make-fact-session
                 (cost-program) :backend (backend-named backend)
                 :objective '(:lex (:minimize (cost a)) (:maximize (- (cost b)))))))
        (ok (equal (loop for (sense terms constant)
                           in (stack-optimize:problem-objective-stages (fact-session-problem fs))
                         collect (list sense (keyed-terms fs terms) constant))
                   '((:minimize (((cost a) . 1)) 0)
                     (:maximize (((cost b) . -1)) 0))))
        (testing "first the least cost a, then the least cost b that still gives 7"
          (ok (eq :optimal (nth-value 1 (update-facts fs))))
          (ok (equal (fact-values fs) '((cost a 2) (cost b 5)))))))))

(deftest a-pair-with-no-variable-fact
  (let* ((p (cost-program))
         (objective '(:minimize (+ (cost a) (* 2 (cost z))))))
    (testing "the reason, the pair as the one fact, no CONTINUE"
      (ok (equal (refusal (make-fact-session p :backend (simplex) :objective objective))
                 '(:unknown-variable ((cost z)) nil))))
    (let ((c (refusing-condition (make-fact-session p :backend (simplex) :objective objective))))
      (ok (typep c 'stack-logic:logic-error))
      (ok (eq (stack-logic:logic-error-program c) p)))
    (testing "a row's pair is not a variable"
      (ok (equal (refusal (make-fact-session p :backend (simplex)
                                               :objective '(:minimize (need a))))
                 '(:unknown-variable ((need a)) nil))))))

(deftest a-variable-of-the-objective-cannot-go
  (let* ((p (cost-program '(:variable spare c)))
         (fs (make-fact-session p :backend (cassowary)
                                  :objective '(:minimize (+ (cost a) (* 2 (cost b))))))
         (going '((:variable cost b) (:term need b cost b 1) (:term both ab cost b 1))))
    (update-facts fs)
    (ok (equal (fact-value fs 'cost 'a) 4))
    (let ((before (snapshot fs)))
      (testing "UPDATE-FACTS: the reason, its :variable fact, no CONTINUE"
        (ok (equal (refusal (update-facts fs :retract going))
                   '(:variable-in-use ((:variable cost b)) nil))))
      (testing "the program has the write, the fact session is as it was"
        (ok (not (member '(:variable cost b) (problem-facts p) :test #'equal)))
        (ok (equal (snapshot fs) before)))
      (testing "SYNCHRONIZE meets the same"
        (ok (equal (refusal (synchronize fs))
                   '(:variable-in-use ((:variable cost b)) nil)))
        (ok (equal (snapshot fs) before)))
      (testing "with the facts back there is nothing to do"
        (stack-logic:update p :assert going)
        (ok (null (synchronize fs)))
        (ok (equal (snapshot fs) before)))
      (testing "APPLY-DELTA, from the delta alone"
        (ok (equal (refusal (apply-delta
                             fs (stack-logic:make-delta
                                 :removed '((:variable cost a) (:term need a cost a 1)
                                            (:term both ab cost a 1)))))
                   '(:variable-in-use ((:variable cost a)) nil)))
        (ok (equal (snapshot fs) before))))
    (testing "a variable the objective does not mention goes"
      (ok (equal (nth-value 2 (update-facts fs :retract '((:variable spare c))))
                 '((:remove-variable spare c))))
      (ok (equal (variables fs) '((cost a) (cost b)))))
    (testing "the objective stays as it was given"
      (ok (equal (objective-terms fs)
                 '(:minimize (((cost a) . 1) ((cost b) . 2)) 0))))))
