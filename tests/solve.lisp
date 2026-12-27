(in-package #:optimize-backend-cassowary/tests)

;;; optimize-backend-cassowary: BACKEND-SOLVE, a session used once.
;;; Strengths and :LEX objectives are the backend's own here: SOLVE hands it
;;; the problem as it is, the protocol's stages are not used. Every expected
;;; point is worked out by hand in the comment above it; where a problem has
;;; more than one optimal point only what is unique is asserted.

;;; Capabilities and the load-time default

(deftest capabilities
  (let* ((backend (cassowary))
         (capabilities (backend-capabilities backend)))
    (ok (= (length capabilities) 6))
    (ok (null (set-exclusive-or capabilities
                                '(:linear :exact :strengths :lex :sessions :ranges))))
    ;; :strengths and :lex: it takes such a problem as it is. x + y = 6
    ;; (weak) can hold, then x is as large as it gets, 6, and y is 0.
    (let ((problem (make-problem
                    :variables '((x :lower 0 :upper 10) (y :lower 0 :upper 10))
                    :constraints '((:constraint six (= (+ x y) 6) :strength :weak))
                    :objective '(:lex (:maximize x) (:minimize y)))))
      (ok (subsetp (problem-requirements problem) capabilities))
      (let ((solution (solve problem :backend backend)))
        (ok (eq (solution-status solution) :optimal))
        (ok (equal (solution-values solution) '((x . 6) (y . 0)))))
      ;; :sessions: its own session, which has statistics
      (let ((session (make-session problem :backend backend)))
        (ok (typep session 'session))
        (ok (eq (session-backend session) backend))
        (ok (statistics-shape-p (statistics session)))))))

(deftest loading-sets-the-default-backend
  ;; when *OPTIMIZE-BACKEND* is NIL
  (let ((*optimize-backend* nil))
    (reload-backend)
    (ok (typep *optimize-backend* 'cassowary-backend))
    (ok (eq (default-backend) *optimize-backend*))
    ;; so SOLVE and MAKE-SESSION need no :backend: maximise x on x <= 4
    (let ((problem (make-problem :variables '(x)
                                 :constraints '((<= x 4))
                                 :objective '(:maximize x))))
      (ok (eql (solution-objective (solve problem)) 4))
      (ok (typep (session-backend (make-session problem)) 'cassowary-backend))))
  ;; and only then: a backend that is already there stays
  (let* ((other (oracle))
         (*optimize-backend* other))
    (reload-backend)
    (ok (eq *optimize-backend* other))))

;;; Statuses

(deftest one-shot-statuses
  ;; Maximise 3x + 2y on x + y <= 4, x <= 3, x, y >= 0. The vertices are
  ;; (0 0) 0, (3 0) 9, (3 1) 11 and (0 4) 8: 11 at (3 1).
  (expect-answer (make-problem :variables '((x :lower 0) (y :lower 0))
                               :constraints '((<= (+ x y) 4) (<= x 3))
                               :objective '(:maximize (+ (* 3 x) (* 2 y))))
                 '((x . 3) (y . 1))
                 :objective 11)
  ;; No objective: x + y = 10 and x - y = 2 meet at (6 4) only.
  (expect-answer (make-problem :variables '(x y)
                               :constraints '((= (+ x y) 10) (= (- x y) 2)))
                 '((x . 6) (y . 4)))
  ;; x >= 5 against x <= 3, whatever the objective
  (expect-status (make-problem :variables '(x y)
                               :constraints '((>= x 5) (<= x 3) (<= y 10))
                               :objective '(:minimize y))
                 :infeasible)
  ;; lower above upper
  (expect-status (make-problem :variables '((x :lower 3 :upper 1))) :infeasible)
  ;; Maximise x + y on x - y <= 1, x, y >= 0: (t t) is feasible for every
  ;; t >= 0.
  (expect-status (make-problem :variables '((x :lower 0) (y :lower 0))
                               :constraints '((<= (- x y) 1))
                               :objective '(:maximize (+ x y)))
                 :unbounded))

;;; Exactness

(deftest exact-rationals
  ;; Maximise x + y on x + 2y <= 1, 2x + y <= 1, both free. The lines meet
  ;; at (1/3 1/3), and (1 1) lies strictly between their normals (1 2) and
  ;; (2 1): the only optimum, 2/3.
  (expect-answer (make-problem :variables '(x y)
                               :constraints '((<= (+ x (* 2 y)) 1)
                                              (<= (+ (* 2 x) y) 1))
                               :objective '(:maximize (+ x y)))
                 '((x . 1/3) (y . 1/3))
                 :objective 2/3)
  ;; a soft row that can hold: 3x = 1
  (expect-answer (make-problem
                  :variables '(x)
                  :constraints '((:constraint third (= (* 3 x) 1) :strength :weak)))
                 '((x . 1/3)))
  ;; a: |3x - 1| and b: 2 |3x - 2|. The sum falls by 9 per unit below
  ;; 1/3, by 3 between 1/3 and 2/3, and rises by 9 above: least at 2/3,
  ;; where a is missed by 1.
  (expect-answer (make-problem
                  :variables '(x)
                  :constraints '((:constraint a (= (* 3 x) 1) :strength :weak)
                                 (:constraint b (= (* 3 x) 2) :strength (:weak 2))))
                 '((x . 2/3))
                 :violations '((a . 1)))
  ;; the same under 2x <= 1: still falling at 1/2, where it must stop;
  ;; a is missed by 3/2 - 1, b by 2 - 3/2
  (expect-answer (make-problem
                  :variables '(x)
                  :constraints '((:constraint a (= (* 3 x) 1) :strength :weak)
                                 (:constraint b (= (* 3 x) 2) :strength (:weak 2))
                                 (:constraint half (<= (* 2 x) 1))))
                 '((x . 1/2))
                 :violations '((a . 1/2) (b . 1/2))))

;;; Strengths

(deftest a-level-is-never-traded-for-a-weaker-one
  (let ((huge (expt 10 30)))
    ;; x = 0 at :medium against x = 10 at :weak with a weight of 10^30
    (expect-answer (make-problem
                    :variables '(x)
                    :constraints `((:constraint m (= x 0) :strength :medium)
                                   (:constraint w (= x 10) :strength (:weak ,huge))))
                   '((x . 0))
                   :violations '((w . 10)))
    ;; and a weight of 10^-30 on the strongest level against 10^30 below
    (expect-answer (make-problem
                    :variables '(x)
                    :constraints `((:constraint w (= x 20) :strength (:weak ,huge))
                                   (:constraint m (= x 10) :strength (:medium ,huge))
                                   (:constraint s (= x 0) :strength (:strong ,(/ huge)))))
                   '((x . 0))
                   :violations '((w . 20) (m . 10)))
    ;; Two variables. :strong x + y = 10 holds; then :medium x = 100 holds,
    ;; so y = -90; :weak y = 100 is missed by 190 whatever its weight.
    (let* ((problem (make-problem
                     :variables '(x y)
                     :constraints `((:constraint w (= y 100) :strength (:weak ,huge))
                                    (:constraint m (= x 100) :strength (:medium ,huge))
                                    (:constraint s (= (+ x y) 10) :strength :strong))))
           (solution (expect-answer problem '((x . 100) (y . -90))
                                    :violations '((w . 190)))))
      (ok (equal (problem-violation-totals problem (solution-values solution))
                 (list 0 0 (* 190 huge)))))
    ;; A soft row comes before the objective whatever the objective's
    ;; coefficients: x <= 1 (weak) holds, then 10^30 x is greatest at 1.
    (expect-answer (make-problem
                    :variables '((x :upper 1000))
                    :constraints '((:constraint low (<= x 1) :strength :weak))
                    :objective `(:maximize (* ,huge x)))
                   '((x . 1))
                   :objective huge)))

(deftest weights-inside-a-level
  ;; |x| + 3 |x - 10| falls by 4 below 0, by 2 on [0, 10] and rises by 4
  ;; above: least at 10, where a is missed by 10
  (expect-answer (make-problem
                  :variables '(x)
                  :constraints '((:constraint a (= x 0) :strength :weak)
                                 (:constraint b (= x 10) :strength (:weak 3))))
                 '((x . 10))
                 :violations '((a . 10)))
  ;; equal weights at 0, 4 and 10: the median, 4, missing a by 4 and c by 6
  (expect-answer (make-problem
                  :variables '(x)
                  :constraints '((:constraint a (= x 0) :strength :medium)
                                 (:constraint b (= x 4) :strength :medium)
                                 (:constraint c (= x 10) :strength :medium)))
                 '((x . 4))
                 :violations '((a . 4) (c . 6)))
  ;; equal weights at 0 and 10: every x in [0, 10] costs 10
  (expect-optimum (make-problem
                   :variables '(x)
                   :constraints '((:constraint a (= x 0) :strength :weak)
                                  (:constraint b (= x 10) :strength :weak)))
                  '(0 0 10))
  ;; x + y = 10 is required. 2 |x - 10| + |y - 10| with y = 10 - x is
  ;; 2 |x - 10| + |x|: it falls by 3 below 0, by 1 on [0, 10] and rises by 3
  ;; above. So x = 10, y = 0, and wy is missed by 10.
  (expect-answer (make-problem
                  :variables '(x y)
                  :constraints '((= (+ x y) 10)
                                 (:constraint wx (= x 10) :strength (:weak 2))
                                 (:constraint wy (= y 10) :strength :weak)))
                 '((x . 10) (y . 0))
                 :violations '((wy . 10)))
  ;; a fractional weight: 1/3 |x| + 1/2 |x - 6| is least at 6
  (expect-answer (make-problem
                  :variables '(x)
                  :constraints '((:constraint a (= x 0) :strength (:strong 1/3))
                                 (:constraint b (= x 6) :strength (:strong 1/2))))
                 '((x . 6))
                 :violations '((a . 6))))

(deftest custom-levels
  (let ((huge (expt 10 30)))
    ;; must, should, may: x = 3 (must, weight 1/2) holds, should misses by 1,
    ;; may by 2 with its weight of 10^30
    (let* ((problem (make-problem
                     :variables '(x)
                     :levels '(must should may)
                     :constraints `((:constraint c (= x 1) :strength (may ,huge))
                                    (:constraint b (= x 2) :strength should)
                                    (:constraint a (= x 3) :strength (must 1/2)))))
           (solution (expect-answer problem '((x . 3))
                                    :violations '((c . 2) (b . 1)))))
      (ok (equal (problem-violation-totals problem (solution-values solution))
                 (list 0 1 (* 2 huge))))))
  ;; One level. With x = 10 - y: |3 - y| + 2 |y - 7| falls by 3 below 3, by
  ;; 1 on [3, 7] and rises by 3 above: y = 7, x = 3, wx missed by 4.
  (expect-answer (make-problem
                  :variables '(x y)
                  :levels '(wish)
                  :constraints '((= (+ x y) 10)
                                 (:constraint wx (= x 7) :strength wish)
                                 (:constraint wy (= y 7) :strength (wish 2))))
                 '((x . 3) (y . 7))
                 :violations '((wx . 4)))
  ;; Four levels, each deciding what the ones before left open: x <= 5 and
  ;; x >= 3 hold, x = 10 is nearest at 5, and x = 0 has no say.
  (expect-answer (make-problem
                  :variables '(x)
                  :levels '(first-of-all then after-that at-last)
                  :constraints '((:constraint d (= x 0) :strength at-last)
                                 (:constraint c (= x 10) :strength after-that)
                                 (:constraint b (>= x 3) :strength then)
                                 (:constraint a (<= x 5) :strength first-of-all)))
                 '((x . 5))
                 :violations '((d . 5) (c . 5))))

(deftest soft-inequalities
  ;; x >= 5 (weak) holds, then x is as small as it gets
  (expect-answer (make-problem
                  :variables '((x :lower 0))
                  :constraints '((:constraint want (>= x 5) :strength :weak))
                  :objective '(:minimize x))
                 '((x . 5))
                 :objective 5)
  ;; x <= 3 (strong) holds; x >= 5 (weak) is missed by 5 - x, least at 3
  (expect-answer (make-problem
                  :variables '(x)
                  :constraints '((:constraint hi (<= x 3) :strength :strong)
                                 (:constraint lo (>= x 5) :strength :weak)))
                 '((x . 3))
                 :violations '((lo . 2)))
  ;; x <= 7 (weak) holds under the bound 10, then x is as large as it gets
  (expect-answer (make-problem
                  :variables '((x :upper 10))
                  :constraints '((:constraint cap (<= x 7) :strength :weak))
                  :objective '(:maximize x))
                 '((x . 7))
                 :objective 7)
  ;; an inequality that holds with room costs nothing: x = 8
  (expect-answer (make-problem
                  :variables '(x)
                  :constraints '((:constraint floor (>= x 5) :strength :weak)
                                 (:constraint at (= x 8) :strength :weak)))
                 '((x . 8)))
  ;; out of reach under the required x <= 2: missed by 3, weight 3
  (let* ((problem (make-problem
                   :variables '(x)
                   :constraints '((<= x 2)
                                  (:constraint want (>= x 5) :strength (:medium 3)))))
         (solution (expect-answer problem '((x . 2)) :violations '((want . 3)))))
    (ok (equal (problem-violation-totals problem (solution-values solution))
               '(0 9 0))))
  ;; both hold on [2, 6]: any point there
  (let* ((problem (make-problem
                   :variables '(x)
                   :constraints '((:constraint lo (>= x 2) :strength :weak)
                                  (:constraint hi (<= x 6) :strength :weak))))
         (solution (expect-optimum problem '(0 0 0))))
    (ok (<= 2 (solution-value solution 'x) 6))))

;;; Objectives come after the levels

(deftest lex-objectives-come-after-the-levels
  (flet ((box (&key constraints objective)
           (make-problem :variables '((x :lower 0 :upper 10) (y :lower 0 :upper 10))
                         :constraints constraints
                         :objective objective)))
    ;; x + y = 6 (weak) can hold; on it x is at most 6, and then y is 0
    (expect-answer (box :constraints '((:constraint six (= (+ x y) 6) :strength :weak))
                        :objective '(:lex (:maximize x) (:minimize y)))
                   '((x . 6) (y . 0))
                   :objective '(6 0))
    ;; without it: the corner (10 0)
    (expect-answer (box :objective '(:lex (:maximize x) (:minimize y)))
                   '((x . 10) (y . 0))
                   :objective '(10 0))
    ;; The order decides. Under x - y <= 4: x first gives x = 10, then
    ;; y >= 6 is least at 6; y first gives y = 0, then x <= 4.
    (expect-answer (box :constraints '((<= (- x y) 4))
                        :objective '(:lex (:maximize x) (:minimize y)))
                   '((x . 10) (y . 6))
                   :objective '(10 6))
    (expect-answer (box :constraints '((<= (- x y) 4))
                        :objective '(:lex (:minimize y) (:maximize x)))
                   '((x . 4) (y . 0))
                   :objective '(0 4))
    ;; constants are part of each objective; one objective is a list of one
    (expect-answer (box :objective '(:lex (:maximize (+ x 1)) (:minimize (- y 3))))
                   '((x . 10) (y . 0))
                   :objective '(11 -3))
    (expect-answer (box :constraints '((= y 2))
                        :objective '(:lex (:maximize x)))
                   '((x . 10) (y . 2))
                   :objective '(10))
    ;; a single objective after a soft row: x = 2 (weak) holds, so the
    ;; greatest x is 2, not 10
    (expect-answer (box :constraints '((= y 0)
                                       (:constraint two (= x 2) :strength :weak))
                        :objective '(:maximize x))
                   '((x . 2) (y . 0))
                   :objective 2)
    ;; two levels, then two objectives: x <= 4 (medium) holds; x + y = 12
    ;; (weak) can hold with it, at y = 12 - x in [8, 10], so x is in [2, 4];
    ;; then x is greatest at 4, where y = 8
    (expect-answer (box :constraints '((:constraint sum (= (+ x y) 12) :strength :weak)
                                       (:constraint cap (<= x 4) :strength :medium))
                        :objective '(:lex (:maximize x) (:maximize y)))
                   '((x . 4) (y . 8))
                   :objective '(4 8))))

(deftest unbounded-objectives-under-soft-constraints
  ;; x = 1 (strong) holds and says nothing of y
  (expect-status (make-problem
                  :variables '(x y)
                  :constraints '((:constraint pin (= x 1) :strength :strong))
                  :objective '(:maximize y))
                 :unbounded)
  ;; along x = y (weak), x grows without end
  (expect-status (make-problem
                  :variables '(x y)
                  :constraints '((:constraint same (= x y) :strength :weak))
                  :objective '(:maximize x))
                 :unbounded)
  ;; the second objective of a :lex, and the first
  (expect-status (make-problem
                  :variables '((x :lower 0) y)
                  :objective '(:lex (:minimize x) (:maximize y)))
                 :unbounded)
  (expect-status (make-problem
                  :variables '((x :lower 0) y)
                  :objective '(:lex (:maximize y) (:minimize x)))
                 :unbounded)
  ;; A soft row bounds the objective: it comes first. x = 1 (weak) holds,
  ;; and on x = 1 the greatest x is 1.
  (expect-answer (make-problem
                  :variables '(x)
                  :constraints '((:constraint pin (= x 1) :strength :weak))
                  :objective '(:maximize x))
                 '((x . 1))
                 :objective 1)
  ;; y <= 5 (weak) holds, and there the greatest y is 5
  (expect-answer (make-problem
                  :variables '(y)
                  :constraints '((:constraint cap (<= y 5) :strength :weak))
                  :objective '(:maximize y))
                 '((y . 5))
                 :objective 5)
  ;; violations are never unbounded: x >= 5 (weak) on a free x
  (let ((solution (expect-optimum
                   (make-problem
                    :variables '(x)
                    :constraints '((:constraint floor (>= x 5) :strength :weak)))
                   '(0 0 0))))
    (ok (>= (solution-value solution 'x) 5)))
  ;; required rows that cannot hold come before everything
  (expect-status (make-problem
                  :variables '(x y)
                  :constraints '((>= x 5) (<= x 3)
                                 (:constraint pin (= x 4) :strength :strong))
                  :objective '(:maximize y))
                 :infeasible))
