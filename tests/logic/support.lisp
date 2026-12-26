(in-package #:optimize-backend-cassowary/logic/tests)

(defvar *sink* nil
  "Where a test puts the value of a call that must signal, so that the
compiler cannot drop the call.")

(defun run-optimize-tests ()
  "Run the tests of optimize-protocol/logic. True when every one passed.
ROVE:RUN returns NIL on failure and does not signal."
  (rove:run "optimize-backend-cassowary/logic/tests"))

;;; Backends and programs

(defun simplex (&rest initargs)
  (apply #'make-instance 'optimize-backend-simplex:simplex-backend initargs))

(defun cassowary ()
  (make-instance 'optimize-backend-cassowary:cassowary-backend))

(defun backend-named (name)
  (ecase name (:simplex (simplex)) (:cassowary (cassowary))))

(defun program-of (facts &optional rules)
  "A program on a fresh Datalog backend with RULES and the base FACTS."
  (stack-logic:make-program :backend (logic-backend-datalog:make-datalog-backend)
                            :rules rules :facts facts))

(defparameter *panel-rules*
  '((rule (:variable width ?p) :- (panel ?p))
    (rule (:row min-width ?p :>= ?m) :- (panel ?p) (min-width ?p ?m))
    (rule (:term min-width ?p width ?p 1) :- (panel ?p) (min-width ?p ?m))
    (rule (:row fits window :<= ?w) :- (window-width ?w))
    (rule (:term fits window width ?p 1) :- (panel ?p) (window-width ?w)))
  "Panels in a window: a width per panel, a minimum per panel that has one,
and all widths together inside the window.")

(defparameter *layout-rules*
  (append *panel-rules*
          '((rule (:row max-width ?p :<= ?m) :- (panel ?p) (max-width ?p ?m))
            (rule (:term max-width ?p width ?p 1) :- (panel ?p) (max-width ?p ?m))
            (rule (:row prefer ?p := ?w :weak ?g) :- (panel ?p) (prefers ?p ?w ?g))
            (rule (:term prefer ?p width ?p 1) :- (panel ?p) (prefers ?p ?w ?g))))
  "The panels, with a maximum and a weak preferred width of weight G.")

(defun panels (&rest facts) (program-of facts *panel-rules*))
(defun layout (&rest facts) (program-of facts *layout-rules*))

(defun two-panels ()
  "The editor at least 300, the sidebar at least 200, a window of 800."
  (panels '(panel editor) '(panel sidebar)
          '(min-width editor 300) '(min-width sidebar 200) '(window-width 800)))

(defun two-panel-layout ()
  "TWO-PANELS with preferences: the editor 500 (weight 2), the sidebar 250
(weight 1). The optimum is unique: 500 and 250."
  (layout '(panel editor) '(panel sidebar)
          '(min-width editor 300) '(min-width sidebar 200) '(window-width 800)
          '(prefers editor 500 2) '(prefers sidebar 250 1)))

;;; The problem through the keys

(defun keyed-terms (fs terms)
  (loop for (symbol . coefficient) in terms
        collect (cons (variable-key fs symbol) coefficient)))

(defun keyed-id (fs id)
  "The pair of a row id; (:LOWER pair) / (:UPPER pair) for a bound id."
  (if (consp id)
      (list (first id) (variable-key fs (second id)))
      (row-key fs id)))

(defun rows (fs)
  "OPTIMIZE-PROTOCOL:PROBLEM-ROWS of the session's problem, pairs for symbols."
  (loop for (id relation terms rhs)
          in (stack-optimize:problem-rows (fact-session-problem fs))
        collect (list (keyed-id fs id) relation (keyed-terms fs terms) rhs)))

(defun soft-rows (fs)
  "OPTIMIZE-PROTOCOL:PROBLEM-SOFT-ROWS of the session's problem, pairs for symbols."
  (loop for (id relation terms rhs level weight)
          in (stack-optimize:problem-soft-rows (fact-session-problem fs))
        collect (list (keyed-id fs id) relation (keyed-terms fs terms) rhs level weight)))

(defun variables (fs)
  "The pairs of the problem's variables, in its order."
  (loop for form in (stack-optimize:problem-variables (fact-session-problem fs))
        collect (variable-key fs (stack-optimize:variable-name form))))

(defun kinds (fs)
  (mapcar #'stack-optimize:variable-kind
          (stack-optimize:problem-variables (fact-session-problem fs))))

(defun unordered (rows)
  "ROWS with the terms of each row and the rows themselves in one fixed
order: two sessions that reached the same problem by different histories
have EQUAL results."
  (flet ((printed (x) (let ((*package* (find-package '#:keyword))) (prin1-to-string x))))
    (sort (loop for (id relation terms . more) in rows
                collect (list* id relation (sort (copy-list terms) #'string< :key #'printed)
                               more))
          #'string< :key #'printed)))

(defun fresh-comparison (fs &rest keys)
  "Three booleans: FS reflects exactly the vocabulary facts of its program's
model; its rows are those of a fresh session on the program, up to symbols
and order; so are its soft rows. KEYS go to the fresh MAKE-FACT-SESSION."
  (let ((fresh (apply #'make-fact-session (fact-session-program fs) :backend (simplex) keys)))
    (list (equal (fact-session-facts fs) (problem-facts (fact-session-program fs)))
          (equal (unordered (rows fs)) (unordered (rows fresh)))
          (equal (unordered (soft-rows fs)) (unordered (soft-rows fresh))))))

(defun snapshot (fs)
  "What must not change when a call signals and nobody handles it."
  (list (fact-session-facts fs)
        (stack-optimize:problem-form (fact-session-problem fs))
        (fact-values fs)
        (stack-optimize:session-status (fact-session-session fs))))

(defun same-members-p (a b)
  (and (= (length a) (length b))
       (null (set-difference a b :test #'equal))
       (null (set-difference b a :test #'equal))))

(defun lines (&rest lines)
  "LINES joined by newlines, none after the last."
  (format nil "~{~A~^~%~}" lines))

;;; Conditions. The handlers sit around the signalling call itself and the
;;; restarts are looked up inside them, while the condition is live.

(defmacro refusal (form)
  "Evaluate FORM. When it signals a LOGIC-OPTIMIZE-ERROR, unwind and return
(REASON FACTS CONTINUE-P): the reason, the offending facts, and whether the
restart CONTINUE was there. :NO-ERROR when FORM returns.
CONTINUE-P is about a restart FORM itself offers: a CONTINUE that was already
there around the test (sbcl --eval has one) does not count."
  (let ((c (gensym "C")) (tag (gensym "REFUSAL")) (ambient (gensym "AMBIENT"))
        (found (gensym "FOUND")))
    `(block ,tag
       (let ((,ambient (find-restart 'continue)))
         (handler-bind ((logic-optimize-error
                          (lambda (,c)
                            (let ((,found (find-restart 'continue ,c)))
                              (return-from ,tag
                                (list (logic-optimize-error-reason ,c)
                                      (logic-optimize-error-facts ,c)
                                      (and ,found (not (eq ,found ,ambient)) t)))))))
           (setf *sink* ,form)
           :no-error)))))

(defmacro refusing-condition (form)
  "The LOGIC-OPTIMIZE-ERROR that FORM signals (unwinding), or NIL."
  (let ((c (gensym "C")) (tag (gensym "REFUSAL")))
    `(block ,tag
       (handler-bind ((logic-optimize-error (lambda (,c) (return-from ,tag ,c))))
         (setf *sink* ,form)
         nil))))

(defun call-continuing (thunk)
  "Call THUNK, answering every LOGIC-OPTIMIZE-ERROR with CONTINUE. Values:
what THUNK returned as a list, and ((REASON FACTS) ...) of the conditions,
oldest first. A condition without CONTINUE is not handled."
  (let ((log '()))
    (let ((values (multiple-value-list
                   (handler-bind ((logic-optimize-error
                                    (lambda (c)
                                      (let ((restart (find-restart 'continue c)))
                                        (when restart
                                          (push (list (logic-optimize-error-reason c)
                                                      (logic-optimize-error-facts c))
                                                log)
                                          (invoke-restart restart))))))
                     (funcall thunk)))))
      (values values (reverse log)))))

(defmacro continuing (form)
  "(CALL-CONTINUING (LAMBDA () FORM))."
  `(call-continuing (lambda () ,form)))
