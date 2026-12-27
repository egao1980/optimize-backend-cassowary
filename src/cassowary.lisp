(in-package #:optimize-backend-cassowary)

;;; optimize-backend-cassowary 0.1.0: the backend, its sessions on one
;;; tableau each (tableau.lisp), and the one-shot solve as a session used
;;; once.

(defclass cassowary-backend ()
  ()
  (:documentation "The Cassowary method behind optimize-protocol: one tableau
kept across changes, strengths and :LEX objectives natively, incremental
sessions, exact rationals."))

(defmethod backend-capabilities ((backend cassowary-backend))
  (list :linear :exact :strengths :lex :sessions :ranges))

(defclass cassowary-session (session)
  ((tableau :initarg :tableau :reader session-tableau))
  (:documentation "A session of a CASSOWARY-BACKEND: the protocol's part,
and the one tableau that every change and every update works on."))

(defmethod backend-session ((backend cassowary-backend) problem)
  (make-instance 'cassowary-session :tableau (make-tableau problem)))

(defmethod session-change ((session cassowary-session) change)
  "Apply CHANGE to the tableau. No pivot is made here, and an infeasible
problem is not signalled: both belong to the next SESSION-SOLVE."
  (let ((tableau (session-tableau session)))
    (destructuring-bind (operation &rest arguments) change
      (case operation
        (:add-variable (apply #'tableau-add-variable tableau arguments))
        (:remove-variable (apply #'tableau-remove-variable tableau arguments))
        (:add-row (apply #'tableau-add-row tableau arguments))
        (:remove-row (apply #'tableau-remove-row tableau arguments))
        (:set-rhs (apply #'tableau-set-rhs tableau arguments))
        (t (internal-error "unknown change ~S" change)))))
  session)

(defmethod session-solve ((session cassowary-session) &key budget)
  "Go on from the tableau as the changes left it. A step is a pivot; one
is taken even when there is nothing to do."
  (check-type budget (or null (integer 0)))
  (let* ((tableau (session-tableau session))
         (status (solve-tableau tableau budget)))
    (if (eq status :optimal)
        (values :optimal (tableau-values tableau))
        status)))

(defmethod backend-solve ((backend cassowary-backend) problem &key budget)
  "A session on PROBLEM used once. No duals and no certificates."
  (check-type budget (or null (integer 0)))
  (multiple-value-bind (status values)
      (session-solve (make-session problem :backend backend) :budget budget)
    (if (eq status :optimal)
        (make-solution problem :optimal :values values)
        (make-solution problem status))))

(defmethod backend-solve-range ((backend cassowary-backend) problem id &key budget)
  "As BACKEND-SOLVE, with the range in which every pivot stays the same."
  (check-type budget (or null (integer 0)))
  (let* ((session (make-session problem :backend backend))
         (tableau (session-tableau session)))
    (tableau-track tableau id)
    (multiple-value-bind (status values) (session-solve session :budget budget)
      (if (eq status :optimal)
          (values (make-solution problem :optimal :values values)
                  (tableau-range tableau))
          (values (make-solution problem status) nil)))))

(defgeneric cassowary-session-statistics (session)
  (:documentation "(:pivots n :rows n :columns n) of SESSION, a session of a
CASSOWARY-BACKEND: the pivots made since the session was made, and the size
of its tableau as it stands."))

(defmethod cassowary-session-statistics ((session cassowary-session))
  (tableau-statistics (session-tableau session)))

;;; Loading the system makes this backend the default when there is none.
(unless *optimize-backend*
  (setf *optimize-backend* (make-instance 'cassowary-backend)))
