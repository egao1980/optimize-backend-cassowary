(in-package #:optimize-backend-cassowary/tests)

;;; optimize-backend-cassowary: its own sessions. The protocol checks the
;;; changes and computes the deltas; the backend keeps a tableau across them.
;;; Every expected point is worked out by hand in the comment above it.

(defun split-problem ()
  "Two panels share a width of 100: TOTAL left + right = 100, ROOM
left >= 20, EVEN left = right at :weak, both at least 0. EVEN can hold:
the only optimal point is (50 50)."
  (make-problem :variables '((left :lower 0) (right :lower 0))
                :constraints '((:constraint total (= (+ left right) 100))
                               (:constraint room (>= left 20))
                               (:constraint even (= left right) :strength :weak))))

;;; Every operation

(deftest a-session-with-every-operation
  (let* ((session (open-session (split-problem)))
         (pivots (list (pivots session))))
    (flet ((note ()
             ;; after any operation the statistics have their shape, and
             ;; the pivots are those made since the session was made
             (ok (statistics-shape-p (statistics session)))
             (push (pivots session) pivots)))
      ;; MAKE-SESSION does not solve
      (ok (typep session 'session))
      (ok (typep (session-backend session) 'cassowary-backend))
      (ok (null (session-status session)))
      (ok (null (session-values session)))
      (ok (equal (checked-update session) '(((left nil 50) (right nil 50)) :optimal)))
      (note)
      ;; an edit variable, :strong by default, adds nothing before its
      ;; first suggestion
      (ok (eq (add-edit-variable session 'left) 'left))
      (note)
      (ok (equal (checked-update session) '(nil :optimal)))
      ;; left = 70 (strong) holds, so right = 30; EVEN is missed
      (ok (eql (suggest-value session 'left 70) 70))
      (note)
      (ok (equal (checked-update session) '(((left 50 70) (right 50 30)) :optimal)))
      (note)
      ;; left = 10 is out of reach under ROOM: nearest at 20
      (ok (eql (suggest-value session 'left 10) 10))
      (ok (equal (checked-update session) '(((left 70 20) (right 30 80)) :optimal)))
      (note)
      ;; a float is read as a rational; 1/2 is still below ROOM, so nothing
      ;; moves
      (ok (eql (suggest-value session 'left 0.5d0) 1/2))
      (ok (equal (checked-update session) '(nil :optimal)))
      (ok (equal (session-edit-variables session) '((left :strong 1/2))))
      (note)
      ;; a variable with bounds that nothing mentions: any value in [5, 15]
      (ok (eq (add-variable session '(middle :lower 5 :upper 15)) 'middle))
      (note)
      (destructuring-bind (delta status) (checked-update session)
        (ok (eq status :optimal))
        (ok (= (length delta) 1))
        (destructuring-bind (name old new) (first delta)
          (ok (eq name 'middle))
          (ok (null old))
          (ok (<= 5 new 15))))
      (note)
      ;; The three share the 100 now. left is 20 as before. right is
      ;; 80 - middle, in [65, 75]; EVEN (weak) wants it near left: 65, with
      ;; middle at its upper bound.
      (ok (eq (add-constraint session '(:constraint three (= (+ left middle right) 100)))
              'three))
      (note)
      (ok (eq (remove-constraint session 'total) t))
      (note)
      (ok (eq (second (checked-update session)) :optimal))
      (ok (equal (session-values session) '((left . 20) (right . 65) (middle . 15))))
      (note)
      ;; a bare relation gets the next integer id; middle <= 12 moves right
      ;; to 68
      (ok (eql (add-constraint session '(<= middle 12)) 0))
      (ok (equal (checked-update session) '(((right 65 68) (middle 15 12)) :optimal)))
      (ok (eql (add-constraint session '(>= middle 6)) 1))
      (note)
      ;; The edit ends, and MID (medium) puts middle at 10: left + right =
      ;; 90, and EVEN holds at (45 45).
      (ok (eq (remove-edit-variable session 'left) t))
      (ok (null (session-edit-variables session)))
      (note)
      (ok (eq (add-constraint session '(:constraint mid (= middle 10) :strength :medium))
              'mid))
      (ok (equal (checked-update session)
                 '(((left 20 45) (right 68 45) (middle 12 10)) :optimal)))
      (note)
      ;; TOTAL comes back and everything about middle goes; then middle
      ;; itself, which leaves the values at once
      (add-constraint session '(:constraint total (= (+ left right) 100)))
      (dolist (id '(three 0 1 mid))
        (ok (eq (remove-constraint session id) t))
        (note))
      (ok (eq (remove-variable session 'middle) t))
      (note)
      (ok (equal (session-values session) '((left . 45) (right . 45))))
      (ok (equal (checked-update session) '(((left 45 50) (right 45 50)) :optimal)))
      (note)
      (ok (equal (problem-form (session-problem session))
                 '(:problem
                   :variables ((left :lower 0) (right :lower 0))
                   :constraints ((:constraint room (>= left 20))
                                 (:constraint even (= left right) :strength :weak)
                                 (:constraint total (= (+ left right) 100)))
                   :objective nil)))
      ;; the pivots never went down
      (ok (apply #'<= (reverse pivots))))))

(deftest a-session-with-objectives
  ;; Levels first, then the objectives in order, as in a one-shot solve.
  ;; x and y in [0, 10]; (:lex (:maximize x) (:minimize y)): the corner
  ;; (10 0).
  (let ((session (open-session
                  (make-problem :variables '((x :lower 0 :upper 10) (y :lower 0 :upper 10))
                                :objective '(:lex (:maximize x) (:minimize y))))))
    (ok (equal (checked-update session) '(((x nil 10) (y nil 0)) :optimal)))
    ;; x + y = 6 (weak) can hold; on it x is at most 6, where y is 0
    (add-constraint session '(:constraint six (= (+ x y) 6) :strength :weak))
    (ok (equal (checked-update session) '(((x 10 6)) :optimal)))
    ;; a wish for y = 4 (strong): then x + y = 6 holds at x = 2
    (add-edit-variable session 'y)
    (suggest-value session 'y 4)
    (ok (equal (checked-update session) '(((x 6 2) (y 0 4)) :optimal)))
    ;; required x - y >= 3 against the wish: |y - 4| is least at the
    ;; greatest y, and y <= x - 3 <= 7, so y = 4 holds with x >= 7; then
    ;; x + y = 6 is missed by x - 2, least at x = 7
    (add-constraint session '(:constraint apart (>= (- x y) 3)))
    (ok (equal (checked-update session) '(((x 2 7)) :optimal)))
    (ok (equal (objectives-at (session-problem session) (session-values session))
               '(7 4))))
  ;; An objective without a bound: :UNBOUNDED at update, the values stay,
  ;; and a bound makes it :OPTIMAL.
  (let ((session (open-session
                  (make-problem :variables '((x :lower 0) y)
                                :constraints '((:constraint low (<= x 4)))
                                :objective '(:lex (:maximize x) (:maximize y))))))
    (ok (equal (checked-update session) '(nil :unbounded)))
    (ok (null (session-values session)))
    ;; a soft row is a bound for what comes after it: y <= 5 (weak) holds,
    ;; and there the greatest y is 5
    (add-constraint session '(:constraint cap (<= y 5) :strength :weak))
    (ok (equal (checked-update session) '(((x nil 4) (y nil 5)) :optimal)))
    (remove-constraint session 'cap)
    (ok (equal (checked-update session) '(nil :unbounded)))
    (ok (equal (session-values session) '((x . 4) (y . 5))))
    (remove-constraint session 'low)
    (ok (equal (checked-update session) '(nil :unbounded)))
    (add-constraint session '(<= (+ x y) 6))
    (add-constraint session '(>= y 0))
    ;; x + y <= 6 with x, y >= 0: x is greatest at 6, where y is 0
    (ok (equal (checked-update session) '(((x 4 6) (y 5 0)) :optimal)))))

(deftest strengths-in-a-session
  (let ((huge (expt 10 30))
        (session (open-session (make-problem :variables '(x y)
                                             :constraints '((= (+ x y) 10))))))
    ;; a :weak wish with a weight of 10^30 against a :medium constraint:
    ;; x = 3 holds, the wish x = 8 is missed by 5
    (add-constraint session '(:constraint three (= x 3) :strength :medium))
    (add-edit-variable session 'x `(:weak ,huge))
    (suggest-value session 'x 8)
    (ok (equal (checked-update session) '(((x nil 3) (y nil 7)) :optimal)))
    (ok (equal (problem-violation-totals (session-problem session) (session-values session))
               (list 0 0 (* 5 huge))))
    ;; a :strong wish for y with a weight of 10^-30 beats both: y = 0, x = 10
    (add-edit-variable session 'y `(:strong ,(/ huge)))
    (suggest-value session 'y 0)
    (ok (equal (checked-update session) '(((x 3 10) (y 7 0)) :optimal)))
    ;; weights inside a level: a second :medium constraint x = 5 with weight
    ;; 2, once the wish for y is gone. 1 |x - 3| + 2 |x - 5| is least at 5.
    (remove-edit-variable session 'y)
    (add-constraint session '(:constraint five (= x 5) :strength (:medium 2)))
    (ok (equal (checked-update session) '(((x 10 5) (y 0 5)) :optimal)))
    ;; without THREE and FIVE the weak wish holds
    (remove-constraint session 'three)
    (remove-constraint session 'five)
    (ok (equal (checked-update session) '(((x 5 8) (y 5 2)) :optimal))))
  ;; a session on a problem with its own levels
  (let ((session (open-session
                  (make-problem :variables '(x)
                                :levels '(must may)
                                :constraints '((:constraint low (<= x 4) :strength must))))))
    (add-edit-variable session 'x 'may)
    (suggest-value session 'x 9)
    (ok (equal (checked-update session) '(((x nil 4)) :optimal)))
    (suggest-value session 'x 1)
    (ok (equal (checked-update session) '(((x 4 1)) :optimal)))))

;;; Statistics

(deftest an-update-with-nothing-changed-makes-no-pivot
  ;; four equal panels of 250: one optimal point
  (let ((session (open-session (panel-row 4 :window 1030 :gap 10))))
    (ok (eq (second (checked-update session)) :optimal))
    (ok (equal (session-values session) (row-values '(250 250 250 250) :gap 10)))
    (let ((statistics (statistics session)))
      (dotimes (i 3)
        (ok (equal (checked-update session) '(nil :optimal)))
        (ok (equal (statistics session) statistics))))
    ;; and after a drag: left-2 = 400 leaves 380 to the first two and 620
    ;; to the others
    (add-edit-variable session 'left-2)
    (suggest-value session 'left-2 400)
    (ok (eq (second (checked-update session)) :optimal))
    (ok (equal (session-values session) (row-values '(190 190 310 310) :gap 10)))
    (let ((statistics (statistics session)))
      (ok (equal (checked-update session) '(nil :optimal)))
      (ok (equal (statistics session) statistics))
      ;; The same value suggested again: the tableau is as it was, kept, so
      ;; there is nothing to pivot on.
      (suggest-value session 'left-2 400)
      (ok (equal (checked-update session) '(nil :optimal)))
      (ok (eql (pivots session) (getf statistics :pivots))))))

(deftest statistics-of-a-session
  (let ((session (open-session (split-problem)))
        (other (open-session (split-problem))))
    (ok (statistics-shape-p (statistics session)))
    (let ((untouched (statistics other)))
      (checked-update session)
      (add-edit-variable session 'left)
      (suggest-value session 'left 70)
      (ok (equal (checked-update session) '(((left 50 70) (right 50 30)) :optimal)))
      ;; At (70 30) the wish holds and ROOM has 50 to spare. At (20 80),
      ;; where the wish for 10 takes the session, ROOM is tight and the wish
      ;; is missed by 10. What was zero is positive and what was positive is
      ;; zero (the error of the wish, the slack of ROOM, and EVEN is missed
      ;; from the other side), so no basis serves both points: at least one
      ;; pivot was made between them.
      (let ((before (pivots session)))
        (suggest-value session 'left 10)
        (ok (equal (checked-update session) '(((left 70 20) (right 30 80)) :optimal)))
        (ok (> (pivots session) before)))
      ;; the statistics are the session's own
      (ok (equal (statistics other) untouched)))))

;;; Required rows that cannot hold

(defun narrowed-session ()
  "A session on SPLIT-PROBLEM at (50 50), then NARROW: left <= 10 against
ROOM: left >= 20. The update that found it :INFEASIBLE was made."
  (let ((session (open-session (split-problem))))
    (ok (equal (checked-update session) '(((left nil 50) (right nil 50)) :optimal)))
    (ok (eq (add-constraint session '(:constraint narrow (<= left 10))) 'narrow))
    (ok (equal (checked-update session) '(nil :infeasible)))
    (ok (equal (session-values session) '((left . 50) (right . 50))))
    (ok (equal (multiple-value-list (session-infeasible-core session))
               '((room narrow) t)))
    session))

(deftest infeasible-until-the-newer-constraint-is-removed
  (let ((session (narrowed-session)))
    ;; still infeasible, and the session takes changes meanwhile
    (ok (equal (checked-update session) '(nil :infeasible)))
    (add-edit-variable session 'right)
    (suggest-value session 'right 70)
    (ok (equal (checked-update session) '(nil :infeasible)))
    (suggest-value session 'right 60)
    (ok (equal (checked-update session) '(nil :infeasible)))
    (ok (equal (session-values session) '((left . 50) (right . 50))))
    ;; NARROW goes: the last wish, right = 60, holds
    (ok (eq (remove-constraint session 'narrow) t))
    (ok (equal (checked-update session) '(((left 50 40) (right 50 60)) :optimal)))
    (ok (equal (multiple-value-list (session-infeasible-core session)) '(nil nil)))))

(deftest infeasible-until-the-older-constraint-is-removed
  (let ((session (narrowed-session)))
    ;; ROOM goes, NARROW stays: left <= 10, and EVEN (weak) is missed by
    ;; 100 - 2 left, least at left = 10
    (ok (eq (remove-constraint session 'room) t))
    (ok (equal (checked-update session) '(((left 50 10) (right 50 90)) :optimal)))
    ;; ROOM comes back: infeasible again, the values stay
    (add-constraint session '(:constraint room (>= left 20)))
    (ok (equal (checked-update session) '(nil :infeasible)))
    (ok (equal (session-values session) '((left . 10) (right . 90))))
    (ok (equal (multiple-value-list (session-infeasible-core session))
               '((narrow room) t)))
    ;; NARROW is replaced by left <= 45: (45 55)
    (remove-constraint session 'narrow)
    (add-constraint session '(:constraint narrow (<= left 45)))
    (ok (equal (checked-update session) '(((left 10 45) (right 90 55)) :optimal)))))

(deftest infeasible-from-the-first-update
  ;; no values to keep
  (let ((session (open-session
                  (make-problem :variables '(x)
                                :constraints '((:constraint lo (>= x 5))
                                               (:constraint hi (<= x 3))
                                               (:constraint s (= x 4) :strength :weak))))))
    (ok (equal (checked-update session) '(nil :infeasible)))
    (ok (null (session-values session)))
    (ok (equal (multiple-value-list (session-infeasible-core session)) '((lo hi) t)))
    ;; HI goes: x >= 5, and x = 4 (weak) is nearest at 5
    (remove-constraint session 'hi)
    (ok (equal (checked-update session) '(((x nil 5)) :optimal)))))

(deftest a-conflict-of-three-rows
  ;; SUM x + y >= 10 against CX x <= 3 and CY y <= 3: any two can hold.
  (let ((session (open-session
                  (make-problem
                   :variables '(x y)
                   :constraints '((:constraint sum (>= (+ x y) 10))
                                  (:constraint cx (<= x 3))
                                  (:constraint cy (<= y 3))
                                  (:constraint px (= x 0) :strength (:weak 2))
                                  (:constraint py (= y 8) :strength :weak))))))
    (ok (equal (checked-update session) '(nil :infeasible)))
    (ok (equal (multiple-value-list (session-infeasible-core session)) '((sum cx cy) t)))
    ;; CY goes. 2 |x| + |y - 8| on x + y >= 10, x <= 3: at y = 10 - x it is
    ;; 2 + x for x in [0, 2], more for x < 0, and a greater y only adds:
    ;; least at (0 10).
    (remove-constraint session 'cy)
    (ok (equal (checked-update session) '(((x nil 0) (y nil 10)) :optimal)))
    ;; CY comes back: infeasible, (0 10) stays
    (add-constraint session '(:constraint cy (<= y 3)))
    (ok (equal (checked-update session) '(nil :infeasible)))
    (ok (equal (session-values session) '((x . 0) (y . 10))))
    (ok (equal (multiple-value-list (session-infeasible-core session)) '((sum cx cy) t)))
    ;; SUM goes: x = 0 holds, y = 8 is nearest at 3
    (remove-constraint session 'sum)
    (ok (equal (checked-update session) '(((y 10 3)) :optimal)))))

(deftest infeasible-by-bounds-constant-rows-and-equalities
  (let ((session (open-session (split-problem))))
    (checked-update session)
    ;; a variable whose bounds cross
    (add-variable session '(v :lower 5 :upper 3))
    (ok (equal (checked-update session) '(nil :infeasible)))
    (ok (equal (multiple-value-list (session-infeasible-core session))
               '(((:lower v) (:upper v)) t)))
    (ok (eq (remove-variable session 'v) t))
    (ok (equal (checked-update session) '(nil :optimal)))
    ;; a constant row that is false
    (add-constraint session '(:constraint never (<= 1 0)))
    (ok (equal (checked-update session) '(nil :infeasible)))
    (ok (equal (multiple-value-list (session-infeasible-core session)) '((never) t)))
    (remove-constraint session 'never)
    (ok (equal (checked-update session) '(nil :optimal)))
    ;; an equality said twice changes nothing, and either one will do
    (add-constraint session '(:constraint again (= (+ left right) 100)))
    (ok (equal (checked-update session) '(nil :optimal)))
    (remove-constraint session 'total)
    (ok (equal (checked-update session) '(nil :optimal)))
    ;; a third that disagrees
    (add-constraint session '(:constraint ninety (= (+ left right) 90)))
    (ok (equal (checked-update session) '(nil :infeasible)))
    (ok (equal (session-values session) '((left . 50) (right . 50))))
    (ok (equal (multiple-value-list (session-infeasible-core session))
               '((again ninety) t)))
    ;; AGAIN goes: the two share 90 evenly
    (remove-constraint session 'again)
    (ok (equal (checked-update session) '(((left 50 45) (right 50 45)) :optimal)))))

;;; Budget: a step is a pivot, and every update takes at least one step

(deftest budget-in-an-update
  ;; Four equal panels of 250, whatever the preferred widths: one optimal
  ;; point. Sessions made alike make the same pivots.
  (flet ((fresh ()
           (open-session (panel-row 4 :window 1030 :gap 10
                                      :preferred '(100 200 300 400)))))
    (let* ((expected (row-values '(250 250 250 250) :gap 10))
           (session (fresh))
           (start (pivots session)))
      ;; one step at a time: the budget runs out once per step
      (multiple-value-bind (answer ran-out) (budget-update session 0 1)
        (ok (eq (second answer) :optimal))
        (ok (equal (session-values session) expected))
        (ok (>= ran-out 1))
        (ok (= ran-out (max 1 (- (pivots session) start))))
        (let ((steps ran-out))
          ;; one step short: :BUDGET, no values yet, and the next update
          ;; goes on to the answer
          (let* ((session (fresh))
                 (start (pivots session)))
            (multiple-value-bind (answer ran-out) (budget-update session (1- steps) nil)
              (ok (equal answer '(nil :budget)))
              (ok (= ran-out 1)))
            (ok (eq (session-status session) :budget))
            (ok (null (session-values session)))
            (ok (<= (- (pivots session) start) (1- steps)))
            (ok (eq (second (checked-update session)) :optimal))
            (ok (equal (session-values session) expected)))
          ;; exactly enough
          (let ((session (fresh)))
            (multiple-value-bind (answer ran-out) (budget-update session steps nil)
              (ok (eq (second answer) :optimal))
              (ok (zerop ran-out)))
            (ok (equal (session-values session) expected)))
          ;; STORE-VALUE goes on: once, with enough
          (let ((session (fresh)))
            (multiple-value-bind (answer ran-out) (budget-update session 0 steps)
              (ok (eq (second answer) :optimal))
              (ok (= ran-out 1)))
            (ok (equal (session-values session) expected))))))
    ;; With nothing to do an update still takes its one step.
    (let ((session (fresh)))
      (checked-update session)
      (let ((statistics (statistics session))
            (values (session-values session)))
        (ok (equal (multiple-value-list (budget-update session 0 nil)) '((nil :budget) 1)))
        (ok (eq (session-status session) :budget))
        (ok (equal (session-values session) values))
        (ok (equal (statistics session) statistics))
        (ok (equal (multiple-value-list (budget-update session 1 nil)) '((nil :optimal) 0)))
        (ok (equal (statistics session) statistics))
        ;; a drag that runs out: the last layout stays
        (add-edit-variable session 'left-2)
        (suggest-value session 'left-2 700)
        (ok (equal (multiple-value-list (budget-update session 0 nil)) '((nil :budget) 1)))
        (ok (equal (session-values session) values))
        ;; Changes go on after :BUDGET, and so does the update. left-2 =
        ;; 710 leaves 690 to the first two panels and 310 to the others.
        (suggest-value session 'left-2 710)
        (let ((before (session-values session)))
          (multiple-value-bind (answer ran-out) (budget-update session 0 1000000)
            (expect-sound-update session before answer)
            (ok (eq (second answer) :optimal))
            (ok (= ran-out 1))))
        (ok (equal (session-values session) (row-values '(345 345 155 155) :gap 10)))
        (ok (equal (checked-update session) '(nil :optimal)))))))
