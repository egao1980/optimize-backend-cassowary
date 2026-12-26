(in-package #:optimize-backend-cassowary/logic/tests)

;;; Integer and Boolean variables: a backend with :INTEGER (the simplex
;;; backend, re-solving); the Cassowary backend refuses them.

(defun cut-program (x-kind y-kind)
  "6x + 4y <= 24, x + 2y <= 6, x >= 0, y >= 0. Maximising 5x + 4y: the real
optimum is (3, 3/2) = 21; with both integer (4, 0) = 20; with y integer
(10/3, 1) = 62/3. Each is the only optimum."
  (program-of `((:variable n x ,@x-kind) (:variable n y ,@y-kind)
                (:row limit a :<= 24) (:term limit a n x 6) (:term limit a n y 4)
                (:row limit b :<= 6) (:term limit b n x 1) (:term limit b n y 2)
                (:row low x :>= 0) (:term low x n x 1)
                (:row low y :>= 0) (:term low y n y 1))))

(defparameter *cut-objective* '(:maximize (+ (* 5 (n x)) (* 4 (n y)))))

(deftest-parametrize integer-variables
    ((x-kind y-kind values)
     :ids (quote ("real" "real-written-out" "integer" "mixed"))
     :rows '((() () ((n x 3) (n y 3/2)))
             ((:real) (:real) ((n x 3) (n y 3/2)))
             ((:integer) (:integer) ((n x 4) (n y 0)))
             (() (:integer) ((n x 10/3) (n y 1)))))
  (let ((fs (make-fact-session (cut-program x-kind y-kind)
                               :backend (simplex) :objective *cut-objective*)))
    (ok (eq :optimal (nth-value 1 (update-facts fs))))
    (ok (equal (fact-values fs) values))))

(defun knapsack-program ()
  "Four things to take, weights 3 4 2 5, room for 7. Worth 4 5 3 7: the only
best choice is c and d, worth 10."
  (program-of '((:variable take a :boolean) (:variable take b :boolean)
                (:variable take c :boolean) (:variable take d :boolean)
                (:row room sack :<= 7)
                (:term room sack take a 3) (:term room sack take b 4)
                (:term room sack take c 2) (:term room sack take d 5))))

(defparameter *knapsack-objective*
  '(:maximize (+ (* 4 (take a)) (* 5 (take b)) (* 3 (take c)) (* 7 (take d)))))

(deftest boolean-variables
  (testing "a knapsack"
    (let ((fs (make-fact-session (knapsack-program)
                                 :backend (simplex) :objective *knapsack-objective*)))
      (ok (equal (multiple-value-list (update-facts fs))
                 '(((take a nil 0) (take b nil 0) (take c nil 1) (take d nil 1)) :optimal nil)))
      (ok (equal (fact-values fs) '((take a 0) (take b 0) (take c 1) (take d 1))))))
  (testing "the range [0, 1] comes with the kind: no row states it"
    (flet ((best (objective)
             (let ((fs (make-fact-session (program-of '((:variable flag on :boolean)))
                                          :backend (simplex) :objective objective)))
               (list (nth-value 1 (update-facts fs)) (fact-values fs)))))
      (ok (equal (best '(:maximize (flag on))) '(:optimal ((flag on 1)))))
      (ok (equal (best '(:minimize (flag on))) '(:optimal ((flag on 0))))))))

(deftest a-kind-change-is-solved-again
  ;; x <= 10 and, weakly, x = 7/3. Real: 7/3. Integer: 2.
  (let* ((p (program-of '((:variable n x)
                          (:row cap x :<= 10) (:term cap x n x 1)
                          (:row want x := 7/3 :weak) (:term want x n x 1))))
         (fs (make-fact-session p :backend (simplex))))
    (ok (equal (update-list fs) '(((n x nil 7/3)) :optimal nil)))
    (testing "the variable is removed and added, so it has no old value"
      (ok (equal (update-list fs :retract '((:variable n x)) :assert '((:variable n x :integer)))
                 '(((n x nil 2))
                   :optimal
                   ((:remove-row cap x) (:remove-row want x)
                    (:remove-variable n x)
                    (:add-variable n x :integer)
                    (:add-row cap x) (:add-row want x))))))
    (ok (equal (kinds fs) '(:integer)))
    (ok (equal (update-list fs :retract '((:variable n x :integer)) :assert '((:variable n x)))
               '(((n x nil 7/3))
                 :optimal
                 ((:remove-row cap x) (:remove-row want x)
                  (:remove-variable n x)
                  (:add-variable n x :real)
                  (:add-row cap x) (:add-row want x)))))))

(defmacro unsupported-missing (form)
  "What the backend lacks, when FORM signals OPTIMIZE-UNSUPPORTED; else :NO-ERROR."
  `(handler-case (progn (setf *sink* ,form) :no-error)
     (stack-optimize:optimize-unsupported (c)
       (stack-optimize:optimize-unsupported-missing c))))

(deftest the-cassowary-backend-refuses-integers
  (testing "at MAKE-FACT-SESSION"
    (ok (equal (unsupported-missing
                (make-fact-session (cut-program '(:integer) '()) :backend (cassowary)))
               '(:integer)))
    (ok (equal (unsupported-missing
                (make-fact-session (knapsack-program) :backend (cassowary)))
               '(:integer)))
    (ok (signals (setf *sink* (make-fact-session (knapsack-program) :backend (cassowary)))
                 'stack-optimize:optimize-unsupported)))
  (testing "at the delta that brings one"
    (let* ((p (cut-program '() '()))
           (fs (make-fact-session p :backend (cassowary)))
           (facts (fact-session-facts fs)))
      (ok (equal (unsupported-missing (update-facts fs :assert '((:variable n z :integer))))
                 '(:integer)))
      (ok (equal (unsupported-missing
                  (apply-delta fs (stack-logic:update p :assert '((:variable flag on :boolean)))))
                 '(:integer)))
      ;; The contract author's reading (the brief states atomicity only for
      ;; LOGIC-OPTIMIZE-ERROR): a delta that only adds the refused variable
      ;; leaves the fact session as it was.
      (testing "the refused variable is not reflected"
        (ok (equal (fact-session-facts fs) facts))
        (ok (null (variable-symbol fs 'n 'z)))
        (ok (null (variable-symbol fs 'flag 'on)))
        (ok (equal (variables fs) '((n x) (n y))))))))

(deftest a-feasible-answer-gives-values
  ;; With d worth 6 the relaxation of the knapsack is not integral, and branch
  ;; and bound stopped after three nodes holds an incumbent that is not proven
  ;; optimal (optimize-backend-simplex 0.2.0: this test holds it to that). The
  ;; status is :FEASIBLE and it is an answer. Which incumbent is the backend's
  ;; business; what it must be is a choice that fits.
  (let ((objective '(:maximize (+ (* 4 (take a)) (* 5 (take b)) (* 3 (take c)) (* 6 (take d))))))
    (let ((fs (make-fact-session (knapsack-program)
                                 :backend (simplex :node-limit 3) :objective objective)))
      (multiple-value-bind (delta status changes) (update-facts fs)
        (ok (eq status :feasible))
        (ok (null changes))
        (let ((values (fact-values fs)))
          (ok (equal (mapcar (lambda (entry) (subseq entry 0 2)) values)
                     '((take a) (take b) (take c) (take d))))
          (ok (every (lambda (entry) (member (third entry) '(0 1))) values))
          (ok (<= (loop for (nil nil value) in values
                        for weight in '(3 4 2 5)
                        sum (* weight value))
                  7))
          (testing "the delta of values and the value facts are those of an answer"
            (ok (equal delta (loop for (n k value) in values collect (list n k nil value))))
            (ok (equal (value-facts fs)
                       (loop for (n k value) in values collect (list :value n k value))))
            (ok (equal (multiple-value-list (fact-value fs 'take 'a))
                       (list (third (first values)) t))))))
      (ok (eq :feasible (stack-optimize:session-status (fact-session-session fs)))))
    (testing "run to the end the same problem is :OPTIMAL, worth 9"
      (let ((fs (make-fact-session (knapsack-program) :backend (simplex) :objective objective)))
        (ok (eq :optimal (nth-value 1 (update-facts fs))))
        (ok (= 9 (loop for (nil nil value) in (fact-values fs)
                       for worth in '(4 5 3 6)
                       sum (* worth value))))))))
