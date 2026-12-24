(in-package #:optimize-backend-cassowary/tests)

;;; optimize-backend-cassowary: what the tests share. Only exported symbols
;;; of optimize-protocol, optimize-protocol/conformance,
;;; optimize-backend-simplex and optimize-backend-cassowary are used.

(defun run-with-cassowary ()
  "Run the tests of this package, then the optimize-protocol conformance
suite on a CASSOWARY-BACKEND. True only when both passed. The test-op of
optimize-backend-cassowary/tests calls this."
  (let ((own (rove:run-suite '#:optimize-backend-cassowary/tests))
        (conformance (run-conformance (make-instance 'cassowary-backend))))
    (and own conformance t)))

(defun cassowary ()
  "A fresh backend under test."
  (make-instance 'cassowary-backend))

(defun oracle ()
  "A fresh simplex backend: the oracle at sizes the reference cannot reach.
It has neither :STRENGTHS, :LEX nor :SESSIONS, so the protocol's stages and
its re-solving session answer for it."
  (make-instance 'simplex-backend))

(defun answer (problem &rest keys)
  "PROBLEM solved once by a fresh backend under test."
  (apply #'solve problem :backend (cassowary) keys))

(defun open-session (problem)
  "A session of a fresh backend under test on PROBLEM."
  (make-session problem :backend (cassowary)))

(defun updated (session &rest keys)
  "What UPDATE returns, as a list: (delta status)."
  (multiple-value-list (apply #'update session keys)))

;;; Points

(defun objectives-at (problem values)
  "The objectives of PROBLEM at VALUES, one number per objective in order,
their constants included; NIL without an objective."
  (loop for (nil terms constant) in (problem-objective-stages problem)
        collect (+ constant
                   (loop for (name . coefficient) in terms
                         sum (* coefficient (cdr (assoc name values)))))))

(defun expected-delta (before after)
  "The delta UPDATE must return when the values went from BEFORE to AFTER:
(name old new) for each name of AFTER whose value is not = to the one in
BEFORE, OLD being NIL for a name BEFORE does not have."
  (loop for (name . value) in after
        for old = (assoc name before)
        unless (and old (= (cdr old) value))
          collect (list name (and old (cdr old)) value)))

;;; One-shot answers

(defun expect-answer (problem values &key objective violations)
  "The backend finds PROBLEM :OPTIMAL at VALUES, its only optimal point (the
caller shows that by hand), with OBJECTIVE and VIOLATIONS; exact, and with
neither duals nor a certificate, which this backend does not declare."
  (let ((solution (answer problem)))
    (ok (eq (solution-status solution) :optimal))
    (ok (eq (solution-problem solution) problem))
    (ok (equal (solution-values solution) values))
    (ok (equal (solution-objective solution) objective))
    (ok (equal (solution-violations solution) violations))
    (ok (null (solution-duals solution)))
    (ok (null (solution-certificate solution)))
    (ok (solution-exact-p solution))
    solution))

(defun expect-optimum (problem totals &optional objective)
  "The backend finds PROBLEM :OPTIMAL at some point that satisfies the
required rows and has the violation TOTALS, one per level, and OBJECTIVE.
For problems with more than one optimal point."
  (let* ((solution (answer problem))
         (values (solution-values solution)))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (mapcar #'car values)
               (mapcar #'variable-name (problem-variables problem))))
    (ok (problem-satisfied-p problem values))
    (ok (equal (problem-violation-totals problem values) totals))
    (ok (equal (solution-objective solution) objective))
    (ok (null (solution-certificate solution)))
    solution))

(defun expect-status (problem status)
  "The backend answers PROBLEM with STATUS, :INFEASIBLE or :UNBOUNDED: no
values, and no certificate either (this backend declares none)."
  (let ((solution (answer problem)))
    (ok (eq (solution-status solution) status))
    (ok (eq (solution-problem solution) problem))
    (ok (null (solution-values solution)))
    (ok (null (solution-objective solution)))
    (ok (null (solution-violations solution)))
    (ok (null (solution-duals solution)))
    (ok (null (solution-certificate solution)))
    solution))

(defun expect-irreducible (problem ids)
  "The rows IDS of PROBLEM cannot hold together, and without any one of
them the rest can. Checked with the simplex backend."
  (ok (eq (solution-status (solve (restrict-problem problem ids) :backend (oracle)))
          :infeasible))
  (ok (every (lambda (id)
               (not (eq (solution-status
                         (solve (restrict-problem problem (remove id ids :test #'equal))
                                :backend (oracle)))
                        :infeasible)))
             ids)))

;;; Statistics

(defun statistics (session)
  (cassowary-session-statistics session))

(defun pivots (session)
  (getf (cassowary-session-statistics session) :pivots))

(defun counter-p (x)
  (typep x '(integer 0)))

(defun statistics-shape-p (statistics)
  "True when STATISTICS is (:pivots n :rows n :columns n), each N a
non-negative integer."
  (and (listp statistics)
       (= (length statistics) 6)
       (equal (list (first statistics) (third statistics) (fifth statistics))
              '(:pivots :rows :columns))
       (every #'counter-p
              (list (second statistics) (fourth statistics) (sixth statistics)))))

;;; Updates

(defun expect-sound-update (session before answer)
  "What holds for every update. ANSWER is the (delta status) of an update
of SESSION whose values were BEFORE. The status is the session's. When
:OPTIMAL: the values name the session's variables in order and satisfy
the required rows and bounds of SESSION-PROBLEM, and the delta is exactly
what changed. Otherwise the delta is NIL and the values stayed."
  (destructuring-bind (delta status) answer
    (let ((values (session-values session))
          (problem (session-problem session)))
      (ok (eq (session-status session) status))
      (cond ((eq status :optimal)
             (ok (equal (mapcar #'car values)
                        (mapcar #'variable-name (problem-variables problem))))
             (ok (problem-satisfied-p problem values))
             (ok (equal delta (expected-delta before values))))
            (t
             (ok (member status '(:infeasible :unbounded :budget)))
             (ok (null delta))
             (ok (equal values before)))))))

(defun checked-update (session &rest keys)
  "UPDATE SESSION, assert what holds for every update and for the
statistics, and return (delta status)."
  (let* ((before (session-values session))
         (pivots (pivots session))
         (answer (apply #'updated session keys)))
    (expect-sound-update session before answer)
    (ok (statistics-shape-p (statistics session)))
    (ok (>= (pivots session) pivots))
    answer))

(defun budget-update (session budget allowance)
  "UPDATE SESSION under BUDGET. Each time the budget runs out ALLOWANCE more
steps are allowed, or none when ALLOWANCE is NIL. Two values: (delta
status), and the number of times the budget ran out."
  (let ((ran-out 0))
    (values (handler-bind ((optimize-budget-exceeded
                             (lambda (condition)
                               (incf ran-out)
                               (when allowance
                                 (store-value allowance condition)))))
              (updated session :budget budget))
            ran-out)))

;;; The same session on the backend under test and, re-solving, on the
;;; simplex backend

(defun open-pair (problem)
  "(cassowary-session . simplex-session) on PROBLEM."
  (cons (open-session problem)
        (make-session problem :backend (oracle))))

(defun on-both (pair function)
  "Call FUNCTION on each session of PAIR; what it returned for the session
under test."
  (prog1 (funcall function (car pair))
    (funcall function (cdr pair))))

(defun expect-agreement (pair)
  "Update both sessions of PAIR. The session under test is sound
(CHECKED-UPDATE) and agrees with the re-solving session on the simplex
backend in status and, when :OPTIMAL, in violation totals and objectives:
optimal points are not unique, these are. Returns the (delta status) of
the session under test."
  (let* ((answer (checked-update (car pair)))
         (status (nth-value 1 (update (cdr pair)))))
    (ok (eq (second answer) status))
    (when (and (eq status :optimal) (eq (second answer) :optimal))
      (let ((problem (session-problem (car pair)))
            (mine (session-values (car pair)))
            (theirs (session-values (cdr pair))))
        (ok (equal (problem-violation-totals problem mine)
                   (problem-violation-totals problem theirs)))
        (ok (equal (objectives-at problem mine)
                   (objectives-at problem theirs)))))
    answer))

;;; Loading again

(defun reload-backend ()
  "Load the source files of optimize-backend-cassowary again, in the order
of its system, quietly. What loading the system does to *OPTIMIZE-BACKEND*
is thereby tested whatever was loaded first in this image."
  (handler-bind ((warning #'muffle-warning))
    (dolist (component (asdf:required-components
                        (asdf:find-system "optimize-backend-cassowary")
                        :other-systems nil
                        :component-type 'asdf:cl-source-file))
      (load (asdf:component-pathname component) :verbose nil :print nil))))
