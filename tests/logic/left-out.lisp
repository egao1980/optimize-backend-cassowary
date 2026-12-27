(in-package #:optimize-backend-cassowary/logic/tests)

;;; What a restart left out of a fact session (egao1980/logic-protocol#36): the
;;; next deltas try it again, silently while the answer still stands.

(defun one-row-session ()
  "A session of (a) >= 1, and its program."
  (let ((p (stack-logic:make-program
            :backend (logic-backend-datalog:make-datalog-backend)
            :facts '((:variable w a) (:row lo a :>= 1) (:term lo a w a 1)))))
    (values (make-fact-session p :backend (cassowary)) p)))

(defun keeping (thunk)
  "Call THUNK, answering a conflict with KEEP-REFLECTED. The reasons, oldest first."
  (let ((reasons '()))
    (handler-bind ((logic-optimize-error
                     (lambda (c)
                       (push (logic-optimize-error-reason c) reasons)
                       (keep-reflected c))))
      (funcall thunk))
    (reverse reasons)))

(deftest a-repaired-row-has-its-terms
  (multiple-value-bind (fs p) (one-row-session)
    (multiple-value-bind (values log)
        (continuing (update-facts fs :assert '((:row hi a :<= oops) (:term hi a w a 1))))
      (declare (ignore values))
      (ok (equal (mapcar #'first log) '(:malformed-fact :unknown-row))))
    (ok (equal (fact-session-left-out fs) '((:row hi a :<= oops) (:term hi a w a 1))))
    (testing "a delta about something else stays silent"
      (ok (eq :no-error (refusal (update-facts fs :retract '((:row lo a :>= 1))
                                                  :assert '((:row lo a :>= 2))))))
      (ok (= 2 (length (fact-session-left-out fs)))))
    (testing "the repair by delta brings the term back"
      (update-facts fs :retract '((:row hi a :<= oops)) :assert '((:row hi a :<= 5)))
      (ok (member '((hi a) <= (((w a) . 1)) 5) (rows fs) :test #'equal))
      (ok (null (fact-session-left-out fs)))
      (ok (equal (fact-session-facts fs) (problem-facts p)))
      (ok (equal (fresh-comparison fs) '(t t t))))))

(deftest a-new-reason-is-signalled
  (let ((fs (one-row-session)))
    (continuing (update-facts fs :assert '((:term hi a w b 1))))
    (ok (equal (refusal (update-facts fs :assert '((:row hi a :<= 5))))
               '(:unknown-variable ((:term hi a w b 1)) t))
        "it was left out for its row, now it lacks its variable")))

(deftest a-retracted-fact-is-forgotten
  (let ((fs (one-row-session)))
    (continuing (update-facts fs :assert '((:row hi a :<= oops))))
    (update-facts fs :retract '((:row hi a :<= oops)))
    (ok (null (fact-session-left-out fs)))
    (ok (equal (refusal (update-facts fs :assert '((:row hi a :<= oops))))
               '(:malformed-fact ((:row hi a :<= oops)) t))
        "and asserted again it is a new question")))

(deftest keep-reflected-keeps-the-variable
  (multiple-value-bind (fs p) (panel-session)
    (let ((before (fact-session-facts fs))
          (extra '(:variable width editor :integer)))
      (ok (equal (keeping (lambda () (update-facts fs :assert (list extra))))
                 '(:conflicting-variable)))
      (ok (equal (fact-session-facts fs) before))
      (ok (equal (fact-session-left-out fs) (list extra)))
      (testing "the answer stands for the next delta"
        (ok (eq :no-error (refusal (update-facts fs :assert '((:variable w other))))))
        (ok (member '(:variable width editor) (fact-session-facts fs) :test #'equal)))
      (testing "a third fact of the pair is a new question"
        (ok (eq :conflicting-variable
                (first (refusal (update-facts fs :assert '((:variable width editor :boolean)))))))
        (stack-logic:update p :retract '((:variable width editor :boolean))))
      (testing "without the extra fact nothing is left out"
        (update-facts fs :retract (list extra))
        (ok (null (fact-session-left-out fs)))
        (ok (equal (fresh-comparison fs) '(t t t)))))))

(deftest keep-reflected-keeps-the-row
  (let ((fs (one-row-session)))
    (ok (equal (keeping (lambda () (update-facts fs :assert '((:row lo a :>= 7)))))
               '(:conflicting-row)))
    (ok (member '(:row lo a :>= 1) (fact-session-facts fs) :test #'equal))
    (testing "the other one takes its place when the first goes"
      (update-facts fs :retract '((:row lo a :>= 1)))
      (ok (member '(:row lo a :>= 7) (fact-session-facts fs) :test #'equal))
      (ok (null (fact-session-left-out fs))))))

(deftest keep-reflected-only-where-the-session-has-one
  (flet ((offered-p (assert)
           (let ((fs (one-row-session)))
             (block nil
               (handler-bind ((logic-optimize-error
                                (lambda (c)
                                  (return (and (find-restart 'keep-reflected c) t)))))
                 (update-facts fs :assert assert))))))
    (ok (offered-p '((:variable w a :integer))))
    (ng (offered-p '((:variable w b) (:variable w b :integer))) "both are new")
    (ng (offered-p '((:row hi a :<= oops))) "no conflict")))

(deftest continue-on-a-conflict-still-drops-both
  (let ((fs (one-row-session)))
    (continuing (update-facts fs :assert '((:variable w a :integer))))
    (ok (equal (fact-session-left-out fs)
               '((:term lo a w a 1) (:variable w a) (:variable w a :integer))))
    (testing "and retracting one brings the other and the terms back"
      (update-facts fs :retract '((:variable w a :integer)))
      (ok (null (fact-session-left-out fs)))
      (ok (equal (fresh-comparison fs) '(t t t))))))

(deftest a-session-made-with-continue-remembers-too
  (let* ((p (stack-logic:make-program
             :backend (logic-backend-datalog:make-datalog-backend)
             :facts '((:variable w a) (:row lo a :>= oops) (:term lo a w a 1))))
         (fs (first (continuing (make-fact-session p :backend (cassowary))))))
    (ok (= 2 (length (fact-session-left-out fs))))
    (update-facts fs :retract '((:row lo a :>= oops)) :assert '((:row lo a :>= 3)))
    (ok (equal (fact-session-facts fs) (problem-facts p)))))
