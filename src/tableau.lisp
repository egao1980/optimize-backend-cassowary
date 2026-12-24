(in-package #:optimize-backend-cassowary)

;;; The tableau of the Cassowary method: one per session, kept across every
;;; change. Each row reads
;;;
;;;   basic = constant + sum of coefficient * nonbasic column
;;;
;;; over exact rationals. A column is a variable of the problem (:external,
;;; free in sign), a :slack or an :error (both non-negative). Every row of
;;; the problem, required or soft, has two columns of its own, its marker and
;;; the marker's twin, which stand in the row with opposite signs:
;;;
;;;   a.x <= b   a.x + slack - error = b     marker: the slack
;;;   a.x >= b   a.x - slack + error = b     marker: the slack
;;;   a.x  = b   a.x + under - over  = b     marker: under, an error
;;;
;;; So in every tableau the coefficients of a twin are the negated ones of
;;; its marker, and when one of the two is basic the other one stands in
;;; that row only, with coefficient 1. Three things follow. No row is ever
;;; refused: one of the two can always be its basic column with a constant
;;; that is not negative. A basic column that went negative can always be
;;; exchanged for its twin. And a row is removed through its marker alone.
;;;
;;; The objective is a vector per column, compared lexicographically and
;;; never folded into one number: position 0 is the internal level of the
;;; required rows (their errors cost 1 there), then one position per level
;;; of the problem, strongest first (a soft row's errors cost its weight),
;;; then one per objective. The required rows cannot hold exactly when
;;; position 0 is positive at its optimum.
;;;
;;; Every choice among columns or rows is by the lowest index, a counter of
;;; creation: two sessions made alike make the same pivots. Hash tables are
;;; keyed by these integers and are only looked up, summed over, or searched
;;; for a minimum.

(define-condition cassowary-internal-error (optimize-error)
  ((control :initarg :control :reader cassowary-internal-error-control)
   (arguments :initarg :arguments :initform '()
              :reader cassowary-internal-error-arguments))
  (:report (lambda (condition stream)
             (format stream "optimize-backend-cassowary: ~?"
                     (cassowary-internal-error-control condition)
                     (cassowary-internal-error-arguments condition))))
  (:documentation "A change the tableau cannot take as the protocol sends
changes (an unknown row, variable or level), or a broken invariant of the
tableau: a defect, of the caller of SESSION-CHANGE or of this backend."))

(defun internal-error (control &rest arguments)
  "Signal CASSOWARY-INTERNAL-ERROR with the message of CONTROL and ARGUMENTS."
  (error 'cassowary-internal-error :control control :arguments arguments))

;;; Cost vectors

(defun make-cost (size)
  "A fresh cost vector of SIZE zeros."
  (make-array size :initial-element 0))

(defun cost-leading-position (cost)
  "The position of the first entry of COST that is not zero, or NIL."
  (position-if-not #'zerop cost))

(defun add-scaled-cost (target source factor)
  "Add FACTOR times the cost vector SOURCE to TARGET, in place."
  (dotimes (position (length target) target)
    (let ((entry (svref source position)))
      (unless (zerop entry)
        (incf (svref target position) (* factor entry))))))

(defun ratio-less-p (cost-a divisor-a cost-b divisor-b)
  "True when COST-A / DIVISOR-A comes before COST-B / DIVISOR-B
lexicographically."
  (dotimes (position (length cost-a) nil)
    (let ((a (/ (svref cost-a position) divisor-a))
          (b (/ (svref cost-b position) divisor-b)))
      (cond ((< a b) (return t))
            ((> a b) (return nil))))))

;;; Columns, rows, the tableau

(defclass column ()
  ((index :initarg :index :reader column-index :type (integer 0)
          :documentation "The counter of creation: the total order of every choice.")
   (kind :initarg :kind :reader column-kind
         :type (member :external :slack :error))
   (name :initarg :name :initform nil :reader column-name
         :documentation "Of an :external column: the variable.")
   (twin :initform nil :accessor column-twin
         :documentation "The other column of the same row of the problem.")
   (level :initarg :level :initform nil :reader column-level
          :documentation "Of an :error: the position of its own cost.")
   (weight :initarg :weight :initform nil :reader column-weight
           :documentation "Of an :error: its own cost at that position.")
   (released-p :initform nil :accessor column-released-p
               :documentation "True once its row or variable was removed
while it stood in other rows: free in sign and without a cost of its own
until the next solve takes it out of the tableau.")
   (row :initform nil :accessor column-row
        :documentation "The row it is basic in, or NIL.")
   (cost :initarg :cost :accessor column-cost
         :documentation "While nonbasic: its coefficients in the objective
row, a cost vector of its own.")
   (uses :initform (make-hash-table) :reader column-uses
         :documentation "Row id to row, for the rows that mention it."))
  (:documentation "A column of the tableau."))

(defun column-free-p (column)
  "True when COLUMN may take either sign: a variable or a released column."
  (or (eq (column-kind column) :external)
      (column-released-p column)))

(defclass row ()
  ((id :initarg :id :reader row-id :type (integer 0))
   (basic :initarg :basic :accessor row-basic)
   (constant :initarg :constant :accessor row-constant :type rational)
   (terms :initarg :terms :reader row-terms
          :documentation "Column index to coefficient, never zero."))
  (:documentation "A row of the tableau: basic = constant + terms."))

(defclass constraint-record ()
  ((marker :initarg :marker :reader record-marker)
   (sign :initarg :sign :reader record-sign :type (member 1 -1)
         :documentation "The sign of the marker in the row as it was given.")
   (rhs :initarg :rhs :accessor record-rhs :type rational))
  (:documentation "What the tableau keeps of a row of the problem, by its id."))

(defclass tableau ()
  ((size :initarg :size :reader tableau-size
         :documentation "The length of a cost vector.")
   (objective-start :initarg :objective-start :reader tableau-objective-start
                    :documentation "The position of the first objective.")
   (levels :initarg :levels :reader tableau-levels)
   (stage-costs :initarg :stage-costs :reader tableau-stage-costs
                :documentation "Variable name to its cost in the objectives.")
   (next-index :initform 0 :accessor tableau-next-index)
   (next-row :initform 0 :accessor tableau-next-row)
   (pivots :initform 0 :accessor tableau-pivots)
   (columns :initform (make-hash-table) :reader tableau-columns)
   (rows :initform (make-hash-table) :reader tableau-rows)
   (variables :initform (make-hash-table :test 'eq) :reader tableau-variables)
   (records :initform (make-hash-table :test 'equal) :reader tableau-records))
  (:documentation "The tableau of a session."))

(defun make-tableau (problem)
  "An empty tableau for sessions on PROBLEM: its levels and objectives,
which do not change during a session, and no variable or row yet."
  (let* ((levels (problem-levels problem))
         (stages (problem-objective-stages problem))
         (start (1+ (length levels)))
         (size (+ start (length stages)))
         (stage-costs (make-hash-table :test 'eq)))
    (loop for (sense terms) in stages
          for position from start
          do (loop for (name . coefficient) in terms
                   for cost = (or (gethash name stage-costs)
                                  (setf (gethash name stage-costs) (make-cost size)))
                   do (incf (svref cost position)
                            (ecase sense
                              (:minimize coefficient)
                              (:maximize (- coefficient))))))
    (make-instance 'tableau :size size :objective-start start
                            :levels levels :stage-costs stage-costs)))

(defun find-column (tableau index)
  "The column INDEX of TABLEAU."
  (or (gethash index (tableau-columns tableau))
      (internal-error "no column ~D" index)))

(defun new-column (tableau kind &key name level weight)
  "A fresh nonbasic column of TABLEAU, in no row, with a zero cost."
  (let ((column (make-instance 'column :index (tableau-next-index tableau)
                                       :kind kind :name name
                                       :level level :weight weight
                                       :cost (make-cost (tableau-size tableau)))))
    (incf (tableau-next-index tableau))
    (setf (gethash (column-index column) (tableau-columns tableau)) column)))

(defun delete-column (tableau column)
  "Take the nonbasic COLUMN out of TABLEAU and out of every row."
  (let ((index (column-index column)))
    (maphash (lambda (id row)
               (declare (ignore id))
               (remhash index (row-terms row)))
             (column-uses column))
    (clrhash (column-uses column))
    (remhash index (tableau-columns tableau))))

(defun new-row (tableau basic constant terms)
  "Add the row BASIC = CONSTANT + TERMS to TABLEAU. TERMS, a table of column
index to coefficient, becomes the row's own."
  (let ((row (make-instance 'row :id (tableau-next-row tableau) :basic basic
                                 :constant constant :terms terms)))
    (incf (tableau-next-row tableau))
    (maphash (lambda (index coefficient)
               (declare (ignore coefficient))
               (setf (gethash (row-id row) (column-uses (find-column tableau index)))
                     row))
             terms)
    (setf (column-row basic) row
          (gethash (row-id row) (tableau-rows tableau)) row)))

(defun drop-row (tableau row)
  "Take ROW out of TABLEAU; its basic column is left in no row."
  (maphash (lambda (index coefficient)
             (declare (ignore coefficient))
             (remhash (row-id row) (column-uses (find-column tableau index))))
           (row-terms row))
  (remhash (row-id row) (tableau-rows tableau))
  (setf (column-row (row-basic row)) nil))

(defun add-to-term (tableau row index amount)
  "Add AMOUNT to the coefficient of the column INDEX in ROW."
  (unless (zerop amount)
    (let* ((terms (row-terms row))
           (old (gethash index terms))
           (new (if old (+ old amount) amount)))
      (cond ((zerop new)
             (remhash index terms)
             (remhash (row-id row) (column-uses (find-column tableau index))))
            (t
             (setf (gethash index terms) new)
             (unless old
               (setf (gethash (row-id row) (column-uses (find-column tableau index)))
                     row)))))))

(defun charge-error (tableau column sign)
  "Put the own cost of the error COLUMN into the objective row (SIGN 1) or
take it out (SIGN -1): on the column itself while it is nonbasic, else
through its row."
  (let ((level (column-level column))
        (weight (* sign (column-weight column)))
        (row (column-row column)))
    (if row
        (maphash (lambda (index coefficient)
                   (incf (svref (column-cost (find-column tableau index)) level)
                         (* weight coefficient)))
                 (row-terms row))
        (incf (svref (column-cost column) level) weight))))

(defun pivot (tableau entering row)
  "Exchange the nonbasic column ENTERING with the basic column of ROW: one
step of the method, atomic. ROW is solved for ENTERING, which is then
substituted out of every other row and of the objective row."
  (let* ((leaving (row-basic row))
         (index (column-index entering))
         (terms (row-terms row))
         (coefficient (or (gethash index terms)
                          (internal-error "column ~D is not in row ~D" index (row-id row))))
         (scale (/ -1 coefficient)))
    ;; leaving = c + a entering + rest  =>  entering = (leaving - c - rest) / a
    (remhash index terms)
    (remhash (row-id row) (column-uses entering))
    (setf (row-constant row) (* scale (row-constant row)))
    (maphash (lambda (other value)
               (setf (gethash other terms) (* scale value)))
             terms)
    (setf (gethash (column-index leaving) terms) (/ coefficient)
          (gethash (row-id row) (column-uses leaving)) row
          (row-basic row) entering
          (column-row entering) row
          (column-row leaving) nil)
    (let ((others '()))
      (maphash (lambda (id other)
                 (declare (ignore id))
                 (push other others))
               (column-uses entering))
      (clrhash (column-uses entering))
      (dolist (other others)
        (let ((factor (gethash index (row-terms other))))
          (remhash index (row-terms other))
          (incf (row-constant other) (* factor (row-constant row)))
          (maphash (lambda (column value)
                     (add-to-term tableau other column (* factor value)))
                   terms))))
    (let ((cost (column-cost entering)))
      (setf (column-cost leaving) (make-cost (tableau-size tableau)))
      (when (cost-leading-position cost)
        (maphash (lambda (column value)
                   (add-scaled-cost (column-cost (find-column tableau column)) cost value))
                 terms)))
    (incf (tableau-pivots tableau))
    row))

;;; Changes. None of them pivots, and none signals because the problem
;;; became infeasible: that is found by the next solve.

(defun variable-column (tableau name)
  "The column of the variable NAME of TABLEAU."
  (or (gethash name (tableau-variables tableau))
      (internal-error "no variable ~S" name)))

(defun constraint-record (tableau id)
  "The record of the row ID of TABLEAU."
  (or (gethash id (tableau-records tableau))
      (internal-error "no row ~S" id)))

(defun tableau-add-variable (tableau name)
  "A new variable NAME: a nonbasic column, value 0, with its cost in the
objectives."
  (let ((column (new-column tableau :external :name name))
        (cost (gethash name (tableau-stage-costs tableau))))
    (when cost
      (replace (column-cost column) cost))
    (setf (gethash name (tableau-variables tableau)) column)))

(defun tableau-remove-variable (tableau name)
  "Remove the variable NAME, which no row of the problem mentions any more.
Its column goes at once when it is basic or in no row; else rows whose
removal is not finished still mention it, and it is released."
  (let ((column (variable-column tableau name)))
    (remhash name (tableau-variables tableau))
    (cond ((column-row column)
           (drop-row tableau (column-row column))
           (delete-column tableau column))
          ((zerop (hash-table-count (column-uses column)))
           (delete-column tableau column))
          (t
           (setf (column-released-p column) t)))))

(defun level-position (tableau level)
  "The position in a cost vector of LEVEL; of NIL, the required rows: 0."
  (if level
      (1+ (or (position level (tableau-levels tableau))
              (internal-error "no level ~S" level)))
      0))

(defun tableau-add-row (tableau id relation terms rhs level weight)
  "Add the row ID, TERMS RELATION RHS, required when LEVEL is NIL, else soft
at LEVEL with WEIGHT. The row is written over the nonbasic columns; of its
marker and twin the one whose constant is not negative becomes basic, so
the tableau stays as feasible as it was; the errors get their cost."
  (let ((expression (make-hash-table))
        (constant rhs)
        (position (level-position tableau level))
        (weight (if level weight 1)))
    (flet ((add (index amount)
             (let ((new (+ (gethash index expression 0) amount)))
               (if (zerop new)
                   (remhash index expression)
                   (setf (gethash index expression) new))))
           (slack ()
             (new-column tableau :slack))
           (deviation ()
             (new-column tableau :error :level position :weight weight)))
      ;; rhs - a.x over the nonbasic columns
      (loop for (name . coefficient) in terms
            for column = (variable-column tableau name)
            for row = (column-row column)
            do (cond (row
                      (decf constant (* coefficient (row-constant row)))
                      (maphash (lambda (index value)
                                 (add index (- (* coefficient value))))
                               (row-terms row)))
                     (t
                      (add (column-index column) (- coefficient)))))
      ;; plus - minus = rhs - a.x
      (multiple-value-bind (plus minus marker sign)
          (ecase relation
            (<= (let* ((slack (slack)) (over (deviation)))
                  (values slack over slack 1)))
            (>= (let* ((slack (slack)) (under (deviation)))
                  (values under slack slack -1)))
            (= (let* ((under (deviation)) (over (deviation)))
                 (values under over under 1))))
        (setf (column-twin plus) minus
              (column-twin minus) plus)
        (let ((basic (cond ((plusp constant) plus)
                           ((minusp constant) minus)
                           ((eq (column-kind minus) :slack) minus)
                           (t plus))))
          (when (eq basic minus)
            (setf constant (- constant))
            (maphash (lambda (index value)
                       (setf (gethash index expression) (- value)))
                     expression))
          (setf (gethash (column-index (column-twin basic)) expression) 1)
          (new-row tableau basic constant expression))
        (dolist (column (list plus minus))
          (when (eq (column-kind column) :error)
            (charge-error tableau column 1)))
        (setf (gethash id (tableau-records tableau))
              (make-instance 'constraint-record :marker marker :sign sign :rhs rhs))))))

(defun tableau-set-rhs (tableau id rhs)
  "Give the row ID the right-hand side RHS: the constants of the rows that
mention its marker move, the objective row does not. Constants may become
negative: the dual steps of the next solve. The same RHS changes nothing."
  (let* ((record (constraint-record tableau id))
         (marker (record-marker record))
         (shift (* (record-sign record) (- rhs (record-rhs record)))))
    (unless (zerop shift)
      (let ((row (column-row marker))
            (index (column-index marker)))
        (if row
            (incf (row-constant row) shift)
            (maphash (lambda (id row)
                       (declare (ignore id))
                       (decf (row-constant row)
                             (* shift (gethash index (row-terms row)))))
                     (column-uses marker))))
      (setf (record-rhs record) rhs))))

(defun tableau-remove-row (tableau id)
  "Remove the row ID. When its marker or its twin is basic, that row of the
tableau is the row itself: it goes with both columns. Else the twin goes
and the marker is released: free and without cost, so the row binds
nothing; the next solve takes the marker out."
  (let* ((record (constraint-record tableau id))
         (marker (record-marker record))
         (twin (column-twin marker))
         (basic (cond ((column-row marker) marker)
                      ((column-row twin) twin))))
    (remhash id (tableau-records tableau))
    (cond (basic
           (when (eq (column-kind basic) :error)
             (charge-error tableau basic -1))
           (drop-row tableau (column-row basic))
           (delete-column tableau marker)
           (delete-column tableau twin))
          (t
           (when (eq (column-kind marker) :error)
             (charge-error tableau marker -1))
           (delete-column tableau twin)
           (setf (column-twin marker) nil
                 (column-released-p marker) t)))))

;;; Solving

(defun negative-row (tableau)
  "The row with a negative constant whose basic column must not be
negative; of several, the one whose basic column has the lowest index."
  (let ((best nil))
    (maphash (lambda (id row)
               (declare (ignore id))
               (when (and (minusp (row-constant row))
                          (not (column-free-p (row-basic row)))
                          (or (null best)
                              (< (column-index (row-basic row))
                                 (column-index (row-basic best)))))
                 (setf best row)))
             (tableau-rows tableau))
    best))

(defun dual-feasible-p (tableau)
  "True when the objective row is optimal: the cost of every nonbasic
column is zero when the column is free, and not negative otherwise."
  (maphash (lambda (index column)
             (declare (ignore index))
             (unless (column-row column)
               (let* ((cost (column-cost column))
                      (leading (cost-leading-position cost)))
                 (when (and leading
                            (or (column-free-p column)
                                (minusp (svref cost leading))))
                   (return-from dual-feasible-p nil)))))
           (tableau-columns tableau))
  t)

(defun dual-entering (tableau row)
  "The column that enters for ROW, whose constant is negative, in a dual
step: among the columns that can raise its basic column (a positive
coefficient, or a free column), the least cost / coefficient,
lexicographically; ties by the lowest index. The objective row stays
optimal."
  (let ((best nil)
        (best-coefficient nil))
    (maphash (lambda (index coefficient)
               (let ((column (find-column tableau index)))
                 (when (and (or (plusp coefficient) (column-free-p column))
                            (or (null best)
                                (ratio-less-p (column-cost column) coefficient
                                              (column-cost best) best-coefficient)
                                (and (< index (column-index best))
                                     (not (ratio-less-p (column-cost best) best-coefficient
                                                        (column-cost column) coefficient)))))
                   (setf best column
                         best-coefficient coefficient))))
             (row-terms row))
    (or best
        (internal-error "no column to enter for row ~D" (row-id row)))))

(defun limiting-row (column direction)
  "The row whose basic column reaches zero first as the nonbasic COLUMN
grows (DIRECTION 1) or falls (-1), among the rows whose basic column must
not be negative; ties by the lowest index of the basic column. NIL when
nothing limits COLUMN."
  (let ((index (column-index column))
        (best nil)
        (best-ratio nil))
    (maphash (lambda (id row)
               (declare (ignore id))
               (let ((basic (row-basic row))
                     (rate (* direction (gethash index (row-terms row)))))
                 (when (and (minusp rate)
                            (not (column-free-p basic)))
                   (let ((ratio (/ (row-constant row) (- rate))))
                     (when (or (null best)
                               (< ratio best-ratio)
                               (and (= ratio best-ratio)
                                    (< (column-index basic)
                                       (column-index (row-basic best)))))
                       (setf best row
                             best-ratio ratio))))))
             (column-uses column))
    best))

(defun free-row (column)
  "The row that mentions COLUMN whose basic column is free and has the
lowest index, or NIL."
  (let ((best nil))
    (maphash (lambda (id row)
               (declare (ignore id))
               (when (and (column-free-p (row-basic row))
                          (or (null best)
                              (< (column-index (row-basic row))
                                 (column-index (row-basic best)))))
                 (setf best row)))
             (column-uses column))
    best))

(defun released-column (tableau)
  "The released column of TABLEAU of lowest index, or NIL."
  (let ((best nil))
    (maphash (lambda (index column)
               (when (and (column-released-p column)
                          (or (null best) (< index (column-index best))))
                 (setf best column)))
             (tableau-columns tableau))
    best))

(defun primal-entering (tableau)
  "The column that enters in a primal step, or NIL when the objective row
is optimal. Three values: the column, the direction it moves in (1 or -1)
and the position of the objective row it improves. A nonbasic column
improves the position of the first entry of its cost that is not zero when
that entry is negative (it grows) or the column is free (it falls). The
lowest position wins, then the lowest index: Bland's rule, position by
position. A step at a position leaves every cost as it was before that
position, so the positions are finished in order."
  (let ((best nil)
        (best-position nil)
        (best-direction nil))
    (maphash (lambda (index column)
               (unless (column-row column)
                 (let* ((cost (column-cost column))
                        (position (cost-leading-position cost)))
                   (when (and position
                              (or (minusp (svref cost position))
                                  (column-free-p column))
                              (or (null best)
                                  (< position best-position)
                                  (and (= position best-position)
                                       (< index (column-index best)))))
                     (setf best column
                           best-position position
                           best-direction (if (minusp (svref cost position)) 1 -1))))))
             (tableau-columns tableau))
    (values best best-direction best-position)))

(defun required-rows-violated-p (tableau)
  "True when an error of a required row is positive."
  (maphash (lambda (id row)
             (declare (ignore id))
             (let ((basic (row-basic row)))
               (when (and (eq (column-kind basic) :error)
                          (eql (column-level basic) 0)
                          (plusp (row-constant row)))
                 (return-from required-rows-violated-p t))))
           (tableau-rows tableau))
  nil)

(defun solve-tableau (tableau budget)
  "Bring TABLEAU to its answer and return the status: :OPTIMAL, :INFEASIBLE,
:UNBOUNDED or :BUDGET. BUDGET is NIL or the number of steps allowed: one
is taken on entry and pays for the first pivot, each further pivot takes
one more, before it is made; when none is left SIGNAL-BUDGET-EXCEEDED
decides. Whatever the status, the tableau is left a basis that takes
further changes, and the next call finds what is left to do in the tableau
itself:

1. Rows that went negative (a right-hand side changed). While the
   objective row is optimal these are dual steps, which keep it optimal.
   Otherwise (rows were added or removed as well, or the last solve was cut
   short) each such row exchanges its basic column for its twin, which
   touches no other constant.
2. Released columns leave: each enters the basis, by the ratio test where
   a row limits it, and its row is dropped.
3. Primal steps, by Bland's rule position by position. Once position 0 is
   optimal, a positive error of a required row is :INFEASIBLE, and nothing
   weaker is optimised. A column that nothing limits is :UNBOUNDED: it
   improves an objective, the levels being bounded below.

It ends: step 1 by Bland's rule for the dual simplex over the ordered
field of cost vectors, or one exchange per row; step 2 one pivot per
released column; step 3 by Bland's rule at each position in turn."
  (let ((left budget)
        (prepaid t)
        (required-checked nil))
    (flet ((spend ()
             (cond ((null left))
                   ((plusp left) (decf left))
                   (t (let ((more (signal-budget-exceeded budget)))
                        (if more
                            (setf left (1- more))
                            (return-from solve-tableau :budget)))))))
      (spend)
      (flet ((exchange (column row)
               (if prepaid
                   (setf prepaid nil)
                   (spend))
               (pivot tableau column row)
               (when (column-released-p column)
                 (drop-row tableau row)
                 (delete-column tableau column))))
        (loop with dual = (dual-feasible-p tableau)
              for row = (negative-row tableau)
              while row
              do (exchange (if dual
                               (dual-entering tableau row)
                               (column-twin (row-basic row)))
                           row))
        (loop for column = (released-column tableau)
              while column
              do (if (zerop (hash-table-count (column-uses column)))
                     (delete-column tableau column)
                     (let* ((cost (column-cost column))
                            (leading (cost-leading-position cost))
                            (direction (if (and leading (plusp (svref cost leading))) -1 1)))
                       (exchange column
                                 (or (limiting-row column direction)
                                     (limiting-row column (- direction))
                                     (free-row column))))))
        (loop
          (multiple-value-bind (column direction position) (primal-entering tableau)
            (when (and (not required-checked)
                       (or (null column) (plusp position)))
              (when (required-rows-violated-p tableau)
                (return :infeasible))
              (setf required-checked t))
            (unless column
              (return :optimal))
            (let ((row (limiting-row column direction)))
              (cond (row
                     (exchange column row))
                    ((>= position (tableau-objective-start tableau))
                     (return :unbounded))
                    (t
                     (internal-error "position ~D of the objective row is unbounded"
                                     position))))))))))

;;; The answer

(defun tableau-values (tableau)
  "((name . value) ...) for every variable of TABLEAU, in order of adding:
the constant of its row, or 0 for a nonbasic one."
  (let ((columns '()))
    (maphash (lambda (name column)
               (declare (ignore name))
               (push column columns))
             (tableau-variables tableau))
    (loop for column in (sort columns #'< :key #'column-index)
          for row = (column-row column)
          collect (cons (column-name column) (if row (row-constant row) 0)))))

(defun tableau-statistics (tableau)
  "(:pivots n :rows n :columns n) of TABLEAU."
  (list :pivots (tableau-pivots tableau)
        :rows (hash-table-count (tableau-rows tableau))
        :columns (hash-table-count (tableau-columns tableau))))
