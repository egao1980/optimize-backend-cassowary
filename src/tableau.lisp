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
;;; creation: two sessions made alike make the same pivots, whatever the
;;; order in which the tableau keeps its columns, its rows and their terms.
;;;
;;; A term that is not zero is an ENTRY, and both its row and its column hold
;;; it: a pivot goes through the rows of a column and the columns of a row,
;;; and an entry leaves either in one step. In a chain, each thing placed
;;; after the one before, rows grow with the chain while the rows pivoted on
;;; stay short, so a pivot goes column by column and never through a long
;;; row. The columns that may enter and the rows that are negative wait in a
;;; heap while steps are made: a step does not search the whole tableau.

(define-condition cassowary-internal-error (optimize-error)
  ((message :initarg :message :reader internal-error-message))
  (:documentation "A change the tableau cannot take as the protocol sends
them, or a state the method cannot reach: a defect of this backend, not an
answer about a problem.")
  (:report (lambda (condition stream)
             (format stream "optimize-backend-cassowary: internal error: ~A"
                     (internal-error-message condition)))))

(defun internal-error (control &rest arguments)
  "Signal CASSOWARY-INTERNAL-ERROR with the message of CONTROL and ARGUMENTS."
  (error 'cassowary-internal-error :message (apply #'format nil control arguments)))

;;; Cost vectors

(defun make-cost (size)
  "A fresh cost vector of SIZE zeros."
  (make-array size :initial-element 0))

(defun cost-leading-position (cost)
  "The position of the first entry of COST that is not zero, or NIL."
  (declare (type simple-vector cost))
  (dotimes (position (length cost) nil)
    (unless (eql 0 (svref cost position))
      (return position))))

(defun add-scaled-cost (target source factor)
  "Add FACTOR times the cost vector SOURCE to TARGET, in place."
  (declare (type simple-vector target source))
  (dotimes (position (length target) target)
    (let ((entry (svref source position)))
      (unless (eql 0 entry)
        (incf (svref target position) (* factor entry))))))

(defun ratio-less-p (cost-a divisor-a cost-b divisor-b)
  "True when COST-A / DIVISOR-A comes before COST-B / DIVISOR-B
lexicographically."
  (declare (type simple-vector cost-a cost-b))
  (dotimes (position (length cost-a) nil)
    (let ((a (/ (svref cost-a position) divisor-a))
          (b (/ (svref cost-b position) divisor-b)))
      (cond ((< a b) (return t))
            ((> a b) (return nil))))))

;;; Vectors that grow, and a heap

(defun with-room (vector size)
  "VECTOR, or a longer copy of it, with room for SIZE entries."
  (declare (type simple-vector vector) (type fixnum size))
  (if (<= size (length vector))
      vector
      (replace (make-array (max 4 size (* 2 (length vector))) :initial-element nil)
               vector)))

(defstruct (heap (:constructor make-heap ()) (:copier nil) (:predicate nil))
  "Items under integer keys, the least key first."
  (keys #() :type simple-vector)
  (items #() :type simple-vector)
  (size 0 :type fixnum))

(defun heap-clear (heap)
  "Take everything out of HEAP."
  (fill (heap-items heap) nil :end (heap-size heap))
  (setf (heap-size heap) 0))

(defun heap-push (heap key item)
  "Put ITEM into HEAP under KEY."
  (let* ((place (heap-size heap))
         (keys (setf (heap-keys heap) (with-room (heap-keys heap) (1+ place))))
         (items (setf (heap-items heap) (with-room (heap-items heap) (1+ place)))))
    (declare (type fixnum place) (type simple-vector keys items))
    (incf (heap-size heap))
    (loop while (plusp place)
          do (let ((parent (ash (1- place) -1)))
               (unless (< key (svref keys parent))
                 (return))
               (setf (svref keys place) (svref keys parent)
                     (svref items place) (svref items parent)
                     place parent)))
    (setf (svref keys place) key
          (svref items place) item)))

(defun heap-pop (heap)
  "Take the first item out of HEAP, which has one."
  (let* ((size (decf (heap-size heap)))
         (keys (heap-keys heap))
         (items (heap-items heap))
         (key (svref keys size))
         (item (svref items size))
         (place 0))
    (declare (type fixnum size place) (type simple-vector keys items))
    (loop
      (let ((child (1+ (* 2 place))))
        (declare (type fixnum child))
        (when (and (< (1+ child) size)
                   (< (svref keys (1+ child)) (svref keys child)))
          (incf child))
        (unless (and (< child size) (< (svref keys child) key))
          (return))
        (setf (svref keys place) (svref keys child)
              (svref items place) (svref items child)
              place child)))
    (setf (svref keys place) key
          (svref items place) item
          (svref items size) nil)))

;;; Columns, rows, the tableau

(defstruct (column (:constructor %make-column (index kind name level weight cost))
                   (:copier nil)
                   (:predicate nil))
  "A column of the tableau."
  ;; the counter of creation: the total order of every choice
  (index 0 :type fixnum :read-only t)
  (kind :external :type (member :external :slack :error) :read-only t)
  ;; of an :external column: the variable
  (name nil :read-only t)
  ;; of an :error: the position of its own cost, and the cost there
  (level nil :read-only t)
  (weight nil :read-only t)
  ;; while nonbasic: its coefficients in the objective row, a vector of its own
  (cost #() :type simple-vector)
  ;; the other column of the same row of the problem
  (twin nil)
  ;; true once its row or variable was removed while it stood in other rows:
  ;; free in sign and without a cost of its own until the next solve takes it
  ;; out of the tableau
  (released-p nil)
  ;; the row it is basic in, or NIL
  (row nil)
  ;; its entries: the first SIZE, in no order
  (entries #() :type simple-vector)
  (size 0 :type fixnum)
  ;; its position among the tableau's columns
  (place 0 :type fixnum)
  ;; the key it waits under, or NIL
  (key nil)
  ;; its entry in the row at work, while that row is put together; else NIL
  (mark nil))

(defun column-free-p (column)
  "True when COLUMN may take either sign: a variable or a released column."
  (or (eq (column-kind column) :external)
      (column-released-p column)))

(defstruct (row (:constructor make-row (basic constant)) (:copier nil) (:predicate nil))
  "A row of the tableau: basic = constant + terms."
  (basic nil)
  (constant 0 :type rational)
  ;; how the constant moves with the right-hand side that TABLEAU-TRACK follows
  (slope 0 :type rational)
  ;; its terms: the first SIZE entries, in no order
  (entries #() :type simple-vector)
  (size 0 :type fixnum)
  ;; its position among the tableau's rows
  (place 0 :type fixnum)
  ;; the key it waits under, or NIL
  (key nil)
  ;; its entry in the column at work, while a pivot is at that column; else NIL
  (mark nil))

(defstruct (entry (:constructor make-entry (row column coefficient row-place column-place))
                  (:copier nil)
                  (:predicate nil))
  "The term COEFFICIENT * COLUMN of ROW, never zero."
  (row (error "no row") :type row :read-only t)
  (column (error "no column") :type column)
  (coefficient 0 :type rational)
  ;; its positions among the entries of its row and of its column
  (row-place 0 :type fixnum)
  (column-place 0 :type fixnum))

(defstruct (constraint-record (:conc-name record-)
                              (:constructor make-constraint-record (marker sign rhs))
                              (:copier nil)
                              (:predicate nil))
  "What the tableau keeps of a row of the problem, by its id."
  (marker nil :read-only t)
  ;; the sign of the marker in the row as it was given
  (sign 1 :type (member 1 -1) :read-only t)
  (rhs 0 :type rational))

(defstruct (tableau (:constructor %make-tableau (size objective-start levels stage-costs))
                    (:copier nil)
                    (:predicate nil))
  "The tableau of a session."
  ;; the length of a cost vector, and the position of the first objective
  (size 0 :type fixnum :read-only t)
  (objective-start 0 :type fixnum :read-only t)
  (levels '() :read-only t)
  ;; variable name to its cost in the objectives
  (stage-costs nil :read-only t)
  (next-index 0 :type fixnum)
  (pivots 0 :type (integer 0))
  (low nil :type (or null rational)) ; see KEEP-SIGN; NIL: no end
  (high nil :type (or null rational))
  ;; the first so many of each vector, in no order
  (columns #() :type simple-vector)
  (column-count 0 :type fixnum)
  (rows #() :type simple-vector)
  (row-count 0 :type fixnum)
  (variables (make-hash-table :test 'eq) :read-only t)
  (records (make-hash-table :test 'equal) :read-only t)
  ;; what may be next: rows in a :NEGATIVE phase, columns in an :ENTERING one
  (heap (make-heap) :read-only t)
  (phase nil :type (member nil :negative :entering)))

(defmethod print-object ((column column) stream)
  (print-unreadable-object (column stream :type t)
    (format stream "~D ~(~A~)~@[ ~S~]" (column-index column) (column-kind column)
            (column-name column))))

(defmethod print-object ((row row) stream)
  (print-unreadable-object (row stream :type t)
    (format stream "~A = ~A + ~D terms" (row-basic row) (row-constant row)
            (row-size row))))

(defmethod print-object ((entry entry) stream)
  (print-unreadable-object (entry stream :type t)
    (format stream "~A * ~A" (entry-coefficient entry) (entry-column entry))))

(defmethod print-object ((tableau tableau) stream)
  (print-unreadable-object (tableau stream :type t :identity t)
    (format stream "~D rows, ~D columns" (tableau-row-count tableau)
            (tableau-column-count tableau))))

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
    (%make-tableau size start levels stage-costs)))

(defmacro do-columns ((column tableau) &body body)
  "BODY for each COLUMN of TABLEAU, in no order. BODY adds and deletes none."
  (let ((columns (gensym "COLUMNS")) (place (gensym "PLACE")) (owner (gensym "TABLEAU")))
    `(let* ((,owner ,tableau) (,columns (tableau-columns ,owner)))
       (dotimes (,place (tableau-column-count ,owner))
         (let ((,column (svref ,columns ,place)))
           ,@body)))))

(defmacro do-rows ((row tableau) &body body)
  "BODY for each ROW of TABLEAU, in no order. BODY adds and drops none."
  (let ((rows (gensym "ROWS")) (place (gensym "PLACE")) (owner (gensym "TABLEAU")))
    `(let* ((,owner ,tableau) (,rows (tableau-rows ,owner)))
       (dotimes (,place (tableau-row-count ,owner))
         (let ((,row (svref ,rows ,place)))
           ,@body)))))

(defmacro do-uses ((row coefficient column) &body body)
  "BODY for each ROW that mentions COLUMN and the COEFFICIENT there, in no order.
BODY changes no entry of COLUMN."
  (let ((entries (gensym "ENTRIES")) (entry (gensym "ENTRY")) (place (gensym "PLACE"))
        (owner (gensym "COLUMN")))
    `(let* ((,owner ,column) (,entries (column-entries ,owner)))
       (dotimes (,place (column-size ,owner))
         (let* ((,entry (svref ,entries ,place))
                (,row (entry-row ,entry))
                (,coefficient (entry-coefficient ,entry)))
           ,@body)))))

(defmacro do-terms ((column coefficient row) &body body)
  "BODY for each term of ROW, in no order. BODY changes no entry of ROW."
  (let ((entries (gensym "ENTRIES")) (entry (gensym "ENTRY")) (place (gensym "PLACE"))
        (owner (gensym "ROW")))
    `(let* ((,owner ,row) (,entries (row-entries ,owner)))
       (dotimes (,place (row-size ,owner))
         (let* ((,entry (svref ,entries ,place))
                (,column (entry-column ,entry))
                (,coefficient (entry-coefficient ,entry)))
           ,@body)))))

;;; Terms and uses. A row and the columns it mentions change together.

(defun add-entry (row column coefficient)
  "Give ROW, which does not mention COLUMN, the term COEFFICIENT * COLUMN, not
zero. -> the entry"
  (let* ((row-place (row-size row))
         (column-place (column-size column))
         (entry (make-entry row column coefficient row-place column-place)))
    (setf (row-entries row) (with-room (row-entries row) (1+ row-place))
          (svref (row-entries row) row-place) entry
          (row-size row) (1+ row-place)
          (column-entries column) (with-room (column-entries column) (1+ column-place))
          (svref (column-entries column) column-place) entry
          (column-size column) (1+ column-place))
    entry))

(defun remove-entry (entry)
  "Take ENTRY out of its row and out of its column."
  (let* ((row (entry-row entry))
         (column (entry-column entry))
         (row-entries (row-entries row))
         (column-entries (column-entries column))
         (row-last (svref row-entries (decf (row-size row))))
         (column-last (svref column-entries (decf (column-size column)))))
    (setf (svref row-entries (entry-row-place entry)) row-last
          (entry-row-place row-last) (entry-row-place entry)
          (svref row-entries (row-size row)) nil
          (svref column-entries (entry-column-place entry)) column-last
          (entry-column-place column-last) (entry-column-place entry)
          (svref column-entries (column-size column)) nil)))

(defun add-to-entry (entry amount)
  "Add AMOUNT to the coefficient of ENTRY, which goes when that is zero then. ->
the entry, or NIL when it went"
  (let ((sum (+ (entry-coefficient entry) amount)))
    (cond ((eql 0 sum)
           (remove-entry entry)
           nil)
          (t
           (setf (entry-coefficient entry) sum)
           entry))))

(defun entry-at (row column)
  "The entry of ROW, which mentions COLUMN, in COLUMN."
  (or (if (< (row-size row) (column-size column))
          (find column (row-entries row) :end (row-size row) :key #'entry-column)
          (find row (column-entries column) :end (column-size column) :key #'entry-row))
      (internal-error "~A is not in ~A" column row)))

(defun scale-terms (row factor)
  "Multiply the coefficients of ROW by FACTOR, not zero."
  (unless (eql factor 1)
    (let ((entries (row-entries row)))
      (dotimes (place (row-size row))
        (let ((entry (svref entries place)))
          (setf (entry-coefficient entry) (* factor (entry-coefficient entry))))))))

(defun mark-rows (column)
  "Give each row that mentions COLUMN its entry there as its mark."
  (let ((entries (column-entries column)))
    (dotimes (place (column-size column))
      (let ((entry (svref entries place)))
        (setf (row-mark (entry-row entry)) entry)))))

(defun unmark-rows (column)
  "Take the mark off each row that mentions COLUMN."
  (let ((entries (column-entries column)))
    (dotimes (place (column-size column))
      (setf (row-mark (entry-row (svref entries place))) nil))))

(defun add-scaled-column (column source factor)
  "Add FACTOR times the entries of the column SOURCE, another one, to those of
COLUMN, row by row."
  (mark-rows column)
  (do-uses (row coefficient source)
    (let ((amount (* factor coefficient))
          (entry (row-mark row)))
      (cond ((null entry)
             (add-entry row column amount))
            ((null (add-to-entry entry amount))
             (setf (row-mark row) nil)))))
  (unmark-rows column))

(defun new-column (tableau kind &key name level weight)
  "A fresh nonbasic column of TABLEAU, in no row, with a zero cost."
  (let ((column (%make-column (tableau-next-index tableau) kind name level weight
                              (make-cost (tableau-size tableau))))
        (count (tableau-column-count tableau)))
    (setf (tableau-columns tableau) (with-room (tableau-columns tableau) (1+ count))
          (svref (tableau-columns tableau) count) column
          (column-place column) count)
    (incf (tableau-column-count tableau))
    (incf (tableau-next-index tableau))
    column))

(defun delete-column (tableau column)
  "Take the nonbasic COLUMN out of TABLEAU and out of every row."
  (loop while (plusp (column-size column))
        do (remove-entry (svref (column-entries column) (1- (column-size column)))))
  (let* ((columns (tableau-columns tableau))
         (last (svref columns (decf (tableau-column-count tableau)))))
    (setf (svref columns (column-place column)) last
          (column-place last) (column-place column)
          (svref columns (tableau-column-count tableau)) nil)))

(defun new-row (tableau basic constant)
  "Add the row BASIC = CONSTANT to TABLEAU."
  (let ((row (make-row basic constant))
        (count (tableau-row-count tableau)))
    (setf (tableau-rows tableau) (with-room (tableau-rows tableau) (1+ count))
          (svref (tableau-rows tableau) count) row
          (row-place row) count)
    (incf (tableau-row-count tableau))
    (when basic
      (setf (column-row basic) row))
    row))

(defun drop-row (tableau row)
  "Take ROW out of TABLEAU; its basic column is left in no row."
  (loop while (plusp (row-size row))
        do (remove-entry (svref (row-entries row) (1- (row-size row)))))
  (let* ((rows (tableau-rows tableau))
         (last (svref rows (decf (tableau-row-count tableau)))))
    (setf (svref rows (row-place row)) last
          (row-place last) (row-place row)
          (svref rows (tableau-row-count tableau)) nil))
  (setf (row-key row) nil
        (column-row (row-basic row)) nil))

(defun charge-error (column sign)
  "Put the own cost of the error COLUMN into the objective row (SIGN 1) or
take it out (SIGN -1): on the column itself while it is nonbasic, else
through its row."
  (let ((level (column-level column))
        (weight (* sign (column-weight column)))
        (row (column-row column)))
    (if row
        (do-terms (other coefficient row)
          (incf (svref (column-cost other) level) (* weight coefficient)))
        (incf (svref (column-cost column) level) weight))))

;;; What waits. During steps of one kind the heap holds everything that may be
;;; next, under a key that puts the right one first; a row or a column knows
;;; its key. When the key changes it is put in again, and what is found in the
;;; heap under another key than its own is out of date.

(defun negative-key (row)
  "The key of ROW while it waits for a dual step: the index of its basic column
when its constant is negative and that column must not be, else NIL."
  (and (minusp (row-constant row))
       (not (column-free-p (row-basic row)))
       (column-index (row-basic row))))

(defun entering-key (column)
  "The key of COLUMN while it waits for a primal step: by the position of the
objective row it improves, then by its index; NIL when it is basic or improves
nothing. A nonbasic column improves the position of the first entry of its cost
that is not zero when that entry is negative (it grows) or the column is free
(it falls)."
  (unless (column-row column)
    (let* ((cost (column-cost column))
           (position (cost-leading-position cost)))
      (when (and position
                 (or (minusp (svref cost position))
                     (column-free-p column)))
        (+ (ash position 40) (column-index column))))))

(defun row-changed (tableau row)
  "Let ROW, whose constant or basic column is new, wait or not."
  (when (eq :negative (tableau-phase tableau))
    (let ((key (negative-key row)))
      (unless (eql key (row-key row))
        (setf (row-key row) key)
        (when key
          (heap-push (tableau-heap tableau) key row))))))

(defun column-changed (tableau column)
  "Let COLUMN, whose cost is new or which became basic or nonbasic, wait or not."
  (when (eq :entering (tableau-phase tableau))
    (let ((key (entering-key column)))
      (unless (eql key (column-key column))
        (setf (column-key column) key)
        (when key
          (heap-push (tableau-heap tableau) key column))))))

(defun begin-phase (tableau phase)
  "Begin steps of the kind PHASE, or none for NIL."
  (heap-clear (tableau-heap tableau))
  (setf (tableau-phase tableau) phase)
  (ecase phase
    (:negative
     (do-rows (row tableau)
       (setf (row-key row) nil)
       (row-changed tableau row)))
    (:entering
     (do-columns (column tableau)
       (setf (column-key column) nil)
       (column-changed tableau column)))
    ((nil))))

(defun first-waiting (tableau key-of)
  "What waits under the least key in TABLEAU, where KEY-OF reads a key; or NIL."
  (let ((heap (tableau-heap tableau)))
    (loop
      (when (zerop (heap-size heap))
        (return nil))
      (let ((item (svref (heap-items heap) 0)))
        (when (eql (svref (heap-keys heap) 0) (funcall key-of item))
          (return item))
        (heap-pop heap)))))

(defun hand-over-entries (entering leaving divisor)
  "Give LEAVING, which has none, the entries of ENTERING, over DIVISOR."
  (rotatef (column-entries entering) (column-entries leaving))
  (rotatef (column-size entering) (column-size leaving))
  (let ((entries (column-entries leaving)))
    (dotimes (place (column-size leaving))
      (let ((entry (svref entries place)))
        (setf (entry-column entry) leaving)
        (unless (eql divisor 1)
          (setf (entry-coefficient entry) (/ (entry-coefficient entry) divisor)))))))

(defun pivot (tableau entering row)
  "Exchange the nonbasic column ENTERING with the basic column of ROW: one
step of the method, atomic. ROW is solved for ENTERING, which is then
substituted out of every other row and of the objective row."
  (let* ((leaving (row-basic row))
         (entry (entry-at row entering))
         (coefficient (entry-coefficient entry))
         (cost (column-cost entering))
         (costs-p (cost-leading-position cost)))
    ;; leaving = c + a entering + rest  =>  entering = (leaving - c - rest) / a
    (remove-entry entry)
    (let ((scale (/ -1 coefficient)))
      (setf (row-constant row) (* scale (row-constant row))
            (row-slope row) (* scale (row-slope row)))
      (scale-terms row scale))
    (setf (row-basic row) entering
          (column-row entering) row
          (column-row leaving) nil)
    (row-changed tableau row)
    ;; entering = c' + rest' + leaving / a, put into the rows that mention it:
    ;; the constants, the columns of rest', and LEAVING, which is in no row
    (let ((constant (row-constant row))
          (slope (row-slope row)))
      (unless (eql 0 constant)
        (do-uses (other factor entering)
          (incf (row-constant other) (* factor constant))
          (row-changed tableau other)))
      (unless (eql 0 slope)
        (do-uses (other factor entering)
          (incf (row-slope other) (* factor slope)))))
    (do-terms (column value row)
      (when (plusp (column-size entering))
        (add-scaled-column column entering value))
      (when costs-p
        (add-scaled-cost (column-cost column) cost value)
        (column-changed tableau column)))
    (hand-over-entries entering leaving coefficient)
    (add-entry row leaving (/ coefficient))
    ;; the cost of a basic column is never read: the vectors change hands
    (rotatef (column-cost entering) (column-cost leaving))
    (unless (eql coefficient 1)
      (dotimes (position (length cost))
        (setf (svref cost position) (/ (svref cost position) coefficient))))
    (column-changed tableau entering)
    (column-changed tableau leaving)
    (incf (tableau-pivots tableau))
    row))

;;; Changes. None of them pivots, and none signals because the problem became
;;; infeasible: that is for the next solve to say.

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
          ((zerop (column-size column))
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
  (let ((new (new-row tableau nil rhs))
        (position (level-position tableau level))
        (weight (if level weight 1)))
    (flet ((add (column amount)
             (setf (column-mark column)
                   (if (column-mark column)
                       (add-to-entry (column-mark column) amount)
                       (add-entry new column amount))))
           (slack ()
             (new-column tableau :slack))
           (deviation ()
             (new-column tableau :error :level position :weight weight)))
      ;; rhs - a.x over the nonbasic columns
      (loop for (name . coefficient) in terms
            for column = (variable-column tableau name)
            for row = (column-row column)
            do (cond ((zerop coefficient))
                     (row
                      (decf (row-constant new) (* coefficient (row-constant row)))
                      (do-terms (other value row)
                        (add other (- (* coefficient value)))))
                     (t
                      (add column (- coefficient)))))
      (do-terms (column value new)
        (declare (ignore value))
        (setf (column-mark column) nil))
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
        (let* ((constant (row-constant new))
               (basic (cond ((plusp constant) plus)
                            ((minusp constant) minus)
                            ((eq (column-kind minus) :slack) minus)
                            (t plus))))
          (when (eq basic minus)
            (setf (row-constant new) (- constant))
            (scale-terms new -1))
          (add-entry new (column-twin basic) 1)
          (setf (row-basic new) basic
                (column-row basic) new))
        (dolist (column (list plus minus))
          (when (eq (column-kind column) :error)
            (charge-error column 1)))
        (setf (gethash id (tableau-records tableau))
              (make-constraint-record marker sign rhs))))))

(defun tableau-set-rhs (tableau id rhs)
  "Give the row ID the right-hand side RHS: the constants of the rows that
mention its marker move, the objective row does not. Constants may become
negative: the dual steps of the next solve. The same RHS changes nothing."
  (let* ((record (constraint-record tableau id))
         (marker (record-marker record))
         (shift (* (record-sign record) (- rhs (record-rhs record)))))
    (unless (zerop shift)
      (let ((row (column-row marker)))
        (if row
            (incf (row-constant row) shift)
            (do-uses (row coefficient marker)
              (decf (row-constant row) (* shift coefficient)))))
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
             (charge-error basic -1))
           (drop-row tableau (column-row basic))
           (delete-column tableau marker)
           (delete-column tableau twin))
          (t
           (when (eq (column-kind marker) :error)
             (charge-error marker -1))
           (delete-column tableau twin)
           (setf (column-twin marker) nil
                 (column-released-p marker) t)))))

;;; Solving

(defun negative-row (tableau)
  "The row with a negative constant whose basic column must not be
negative; of several, the one whose basic column has the lowest index. In a
:NEGATIVE phase."
  (first-waiting tableau #'row-key))

(defun dual-feasible-p (tableau)
  "True when the objective row is optimal: the cost of every nonbasic
column is zero when the column is free, and not negative otherwise."
  (do-columns (column tableau)
    (when (entering-key column)
      (return-from dual-feasible-p nil)))
  t)

(defun dual-entering (row)
  "The column that enters for ROW, whose constant is negative, in a dual
step: among the columns that can raise its basic column (a positive
coefficient, or a free column), the least cost / coefficient,
lexicographically; ties by the lowest index. The objective row stays
optimal."
  (let ((best nil)
        (best-coefficient nil))
    (do-terms (column coefficient row)
      (when (and (or (plusp coefficient) (column-free-p column))
                 (or (null best)
                     (ratio-less-p (column-cost column) coefficient
                                   (column-cost best) best-coefficient)
                     (and (< (column-index column) (column-index best))
                          (not (ratio-less-p (column-cost best) best-coefficient
                                             (column-cost column) coefficient)))))
        (setf best column
              best-coefficient coefficient)))
    (or best
        (internal-error "no column to enter for ~A" row))))

;;; Ranges. A solve that follows a right-hand side carries, beside each
;;; constant c, its slope s: with that side moved by t the constant is c + s t.
;;; The terms and the costs do not depend on it. So the pivots stay the same for
;;; every t at which each comparison of constants on the way comes out as it did
;;; at t = 0, and there are three kinds: the sign of a new row's constant, the
;;; order of two ratios, and whether the error of a required row is positive.
;;; KEEP-SIGN narrows the range of t at each. This is for a tableau solved once,
;;; from its first pivot on: no row of it is ever negative.

(defun keep-sign (tableau constant slope)
  "Note that the way through TABLEAU depends on the sign of CONSTANT + SLOPE * t
at t = 0: narrow the range of t to where the sign is the same."
  (unless (eql 0 slope)
    (let ((root (- (/ constant slope)))
          (low (tableau-low tableau))
          (high (tableau-high tableau)))
      (when (and (<= root 0) (or (null low) (< low root)))
        (setf (tableau-low tableau) root))
      (when (and (>= root 0) (or (null high) (< root high)))
        (setf (tableau-high tableau) root)))))

(defun tableau-track (tableau id)
  "Follow how the answer of TABLEAU, in which no pivot was made yet, moves with
the right-hand side of the row ID: that is rhs + t from here on."
  (let* ((record (constraint-record tableau id))
         (marker (record-marker record))
         (row (column-row marker))
         (sign (record-sign record)))
    (unless row
      (setf row (column-row (column-twin marker))
            sign (- sign)))
    (setf (row-slope row) sign)
    (keep-sign tableau (row-constant row) sign)))

(defun limiting-row (tableau column direction)
  "The row whose basic column reaches zero first as the nonbasic COLUMN
grows (DIRECTION 1) or falls (-1), among the rows whose basic column must
not be negative; ties by the lowest index of the basic column. NIL when
nothing limits COLUMN."
  (let ((best nil)
        (best-ratio nil)
        (best-slope nil))
    (do-uses (row coefficient column)
      (let ((basic (row-basic row))
            (rate (* direction coefficient)))
        (when (and (minusp rate)
                   (not (column-free-p basic)))
          (let ((ratio (/ (row-constant row) (- rate)))
                (slope (if (eql 0 (row-slope row))
                           0
                           (/ (row-slope row) (- rate)))))
            (unless (or (null best) (eql slope best-slope))
              (keep-sign tableau (- ratio best-ratio) (- slope best-slope)))
            (when (or (null best)
                      (< ratio best-ratio)
                      (and (= ratio best-ratio)
                           (< (column-index basic)
                              (column-index (row-basic best)))))
              (setf best row
                    best-ratio ratio
                    best-slope slope))))))
    best))

(defun free-row (column)
  "The row that mentions COLUMN whose basic column is free and has the
lowest index, or NIL."
  (let ((best nil))
    (do-uses (row coefficient column)
      (declare (ignore coefficient))
      (when (and (column-free-p (row-basic row))
                 (or (null best)
                     (< (column-index (row-basic row))
                        (column-index (row-basic best)))))
        (setf best row)))
    best))

(defun released-columns (tableau)
  "The released columns of TABLEAU by index."
  (let ((released '()))
    (do-columns (column tableau)
      (when (column-released-p column)
        (push column released)))
    (sort released #'< :key #'column-index)))

(defun primal-entering (tableau)
  "The column that enters in a primal step, or NIL when the objective row
is optimal. Three values: the column, the direction it moves in (1 or -1)
and the position of the objective row it improves (ENTERING-KEY). The
lowest position wins, then the lowest index: Bland's rule, position by
position. A step at a position leaves every cost as it was before that
position, so the positions are finished in order. In an :ENTERING phase."
  (let ((column (first-waiting tableau #'column-key)))
    (when column
      (let* ((cost (column-cost column))
             (position (cost-leading-position cost)))
        (values column (if (minusp (svref cost position)) 1 -1) position)))))

(defun required-rows-violated-p (tableau)
  "True when an error of a required row is positive."
  (do-rows (row tableau)
    (let ((basic (row-basic row)))
      (when (and (eq (column-kind basic) :error)
                 (eql (column-level basic) 0))
        (keep-sign tableau (row-constant row) (row-slope row))
        (when (plusp (row-constant row))
          (return-from required-rows-violated-p t)))))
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
        (begin-phase tableau :negative)
        (loop with dual = (dual-feasible-p tableau)
              for row = (negative-row tableau)
              while row
              do (exchange (if dual
                               (dual-entering row)
                               (column-twin (row-basic row)))
                           row))
        (begin-phase tableau nil)
        (dolist (column (released-columns tableau))
          (if (zerop (column-size column))
              (delete-column tableau column)
              (let* ((cost (column-cost column))
                     (leading (cost-leading-position cost))
                     (direction (if (and leading (plusp (svref cost leading))) -1 1)))
                (exchange column
                          (or (limiting-row tableau column direction)
                              (limiting-row tableau column (- direction))
                              (free-row column))))))
        (begin-phase tableau :entering)
        (loop
          (multiple-value-bind (column direction position) (primal-entering tableau)
            (when (and (not required-checked)
                       (or (null column) (plusp position)))
              (when (required-rows-violated-p tableau)
                (return :infeasible))
              (setf required-checked t))
            (unless column
              (return :optimal))
            (let ((row (limiting-row tableau column direction)))
              (cond (row
                     (exchange column row))
                    ((>= position (tableau-objective-start tableau))
                     (return :unbounded))
                    (t
                     (internal-error "position ~D of the objective row is unbounded"
                                     position))))))))))

;;; The answer

(defun variable-columns (tableau)
  "The columns of the variables of TABLEAU, in order of adding."
  (let ((columns '()))
    (maphash (lambda (name column)
               (declare (ignore name))
               (push column columns))
             (tableau-variables tableau))
    (sort columns #'< :key #'column-index)))

(defun tableau-values (tableau)
  "((name . value) ...) for every variable of TABLEAU, in order of adding:
the constant of its row, or 0 for a nonbasic one."
  (loop for column in (variable-columns tableau)
        for row = (column-row column)
        collect (cons (column-name column) (if row (row-constant row) 0))))

(defun tableau-range (tableau)
  "(:low l :high h :slopes ((name . slope) ...)) of TABLEAU, solved after
TABLEAU-TRACK; or NIL when no other right-hand side is known to take the same
pivots."
  (let ((low (tableau-low tableau))
        (high (tableau-high tableau)))
    (unless (eql low 0)
      (list :low low :high high
            :slopes (loop for column in (variable-columns tableau)
                          for row = (column-row column)
                          collect (cons (column-name column)
                                        (if row (row-slope row) 0)))))))

(defun tableau-statistics (tableau)
  "(:pivots n :rows n :columns n) of TABLEAU."
  (list :pivots (tableau-pivots tableau)
        :rows (tableau-row-count tableau)
        :columns (tableau-column-count tableau)))
