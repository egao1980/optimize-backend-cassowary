(in-package #:optimize-backend-cassowary)

;;; optimize-backend-cassowary 0.1.0: the contract's stubs. The class, its
;;; capabilities and the exported names are the contract's; everything that
;;; solves signals until the implementation replaces it. The tests under
;;; tests/ are the specification.

(defclass cassowary-backend ()
  ()
  (:documentation "The Cassowary method behind optimize-protocol: one tableau
kept across changes, strengths and :LEX objectives natively, incremental
sessions, exact rationals."))

(defmethod backend-capabilities ((backend cassowary-backend))
  (list :linear :exact :strengths :lex :sessions))

(defun not-implemented (what)
  (error "optimize-backend-cassowary: ~A is not implemented in the contract" what))

(defmethod backend-solve ((backend cassowary-backend) problem &key budget)
  (declare (ignore problem budget))
  (not-implemented 'backend-solve))

(defmethod backend-session ((backend cassowary-backend) problem)
  (declare (ignore problem))
  (not-implemented 'backend-session))

(defgeneric cassowary-session-statistics (session)
  (:documentation "(:pivots n :rows n :columns n) of SESSION, a session of a
CASSOWARY-BACKEND: the pivots made since the session was made, and the size
of its tableau as it stands.")
  (:method (session)
    (declare (ignore session))
    (not-implemented 'cassowary-session-statistics)))
