(in-package #:optimize-backend-cassowary/logic/tests)

;;; SYNCHRONIZE, and the law that ties APPLY-DELTA and SYNCHRONIZE to a fresh
;;; session on the program.

(deftest synchronize-makes-the-changes-of-the-delta
  (flet ((write-to (p)
           (stack-logic:update
            p :retract '((panel sidebar) (window-width 800))
              :assert '((window-width 900) (panel preview) (min-width preview 100)))))
    (multiple-value-bind (by-delta p1) (panel-session)
      (multiple-value-bind (by-model p2) (panel-session)
        (let ((changes (apply-delta by-delta (write-to p1))))
          (write-to p2)
          (ok (equal (synchronize by-model)
                     '((:remove-row fits window)
                       (:remove-row min-width sidebar)
                       (:remove-variable width sidebar)
                       (:add-variable width preview :real)
                       (:add-row fits window)
                       (:add-row min-width preview))))
          (ok (equal (synchronize by-model) nil))
          (ok (equal changes
                     '((:remove-row fits window)
                       (:remove-row min-width sidebar)
                       (:remove-variable width sidebar)
                       (:add-variable width preview :real)
                       (:add-row fits window)
                       (:add-row min-width preview))))
          (ok (equal (rows by-model) (rows by-delta)))
          (ok (equal (fact-session-facts by-model) (fact-session-facts by-delta)))
          (ok (equal (fresh-comparison by-model) '(t t t)))
          (ok (equal (fresh-comparison by-delta) '(t t t))))))))

(deftest synchronize-with-nothing-to-do
  (multiple-value-bind (fs p) (panel-session)
    (update-facts fs)
    (let ((before (snapshot fs)))
      (ok (null (synchronize fs)))
      (stack-logic:update p :assert '((colour editor red)))
      (ok (null (synchronize fs)))
      (ok (equal (snapshot fs) before)))))

(deftest synchronize-after-several-writes
  (multiple-value-bind (fs p) (panel-session)
    (stack-logic:update p :assert '((panel preview)))
    (stack-logic:update p :retract '((panel preview)))
    (stack-logic:update p :retract '((min-width editor 300)) :assert '((min-width editor 350)))
    (stack-logic:update p :assert '((panel aside)))
    (testing "only what differs in the end"
      (ok (equal (synchronize fs)
                 '((:remove-row fits window)
                   (:remove-row min-width editor)
                   (:add-variable width aside :real)
                   (:add-row fits window)
                   (:add-row min-width editor)))))
    (ok (equal (fresh-comparison fs) '(t t t)))
    (testing "it does not solve"
      (ok (null (stack-optimize:session-status (fact-session-session fs)))))))

(deftest deltas-of-rules
  (let ((rules '((rule (:row max-width ?p :<= ?m) :- (panel ?p) (max-width ?p ?m))
                 (rule (:term max-width ?p width ?p 1) :- (panel ?p) (max-width ?p ?m)))))
    (testing "ADD-RULES returns a delta like UPDATE"
      (multiple-value-bind (fs p) (panel-session)
        (stack-logic:update p :assert '((max-width editor 600)))
        (ok (equal (apply-delta fs (stack-logic:add-rules p rules))
                   '((:add-row max-width editor))))
        (ok (equal (rows fs)
                   '(((fits window) <= (((width editor) . 1) ((width sidebar) . 1)) 800)
                     ((min-width editor) >= (((width editor) . 1)) 300)
                     ((min-width sidebar) >= (((width sidebar) . 1)) 200)
                     ((max-width editor) <= (((width editor) . 1)) 600))))
        (ok (equal (fresh-comparison fs) '(t t t)))))
    (testing "a caller that dropped it synchronizes"
      (multiple-value-bind (fs p) (panel-session)
        (stack-logic:add-rules p rules)
        (ok (null (synchronize fs)))
        (stack-logic:update p :assert '((max-width sidebar 400)))
        (ok (equal (synchronize fs) '((:add-row max-width sidebar))))
        (ok (equal (fresh-comparison fs) '(t t t)))))))

(deftest the-law-holds-under-given-levels
  (let* ((p (program-of '((:variable x a)
                          (:row want a := 3 :nice) (:term want a x a 1))))
         (fs (make-fact-session p :backend (cassowary) :levels '(:must :nice))))
    (ok (equal (apply-delta fs (stack-logic:update
                                p :assert '((:row floor a :>= 4 :must) (:term floor a x a 1))))
               '((:add-row floor a))))
    (ok (equal (fresh-comparison fs :levels '(:must :nice)) '(t t t)))
    (ok (eq :optimal (nth-value 1 (update-facts fs))))
    (ok (equal (fact-values fs) '((x a 4))))))

;;; A generated sequence of writes of application facts. Panels come and go,
;;; minimum widths, preferred widths and the window change. Every panel has a
;;; weak preference whose weight is its own (1, 2, 4, 8), so the optimum is
;;; unique whenever there is one: space is taken from the lightest panel
;;; first. After each write, a session kept by UPDATE-FACTS (Cassowary) and
;;; one kept by SYNCHRONIZE (simplex) are compared with a fresh session.

(defparameter *generated-panels* '(a b c d))

(defun generated-program ()
  (apply #'layout '(panel a) '(panel b) '(window-width 700)
         (loop for panel in *generated-panels*
               for weight in '(1 2 4 8)
               collect (list 'prefers panel 200 weight))))

(defun next-random (state)
  (mod (+ (* state 1103515245) 12345) 2147483648))

(defun generated-write (p state)
  "The next write to P. Values: the facts to assert, to retract, the new state."
  (let* ((s1 (next-random state))
         (s2 (next-random s1))
         (s3 (next-random s2))
         (panel (nth (mod (ash s2 -16) 4) *generated-panels*))
         (pick (mod (ash s3 -16) 3))
         (base (stack-logic:program-base-facts p)))
    (flet ((having (relation &optional (of nil of-p))
             (remove-if-not (lambda (fact)
                              (and (eq (first fact) relation)
                                   (or (not of-p) (eq (second fact) of))))
                            base)))
      (multiple-value-bind (assert retract)
          (ecase (mod (ash s1 -16) 4)
            (0 (if (having 'panel panel)
                   (values '() (list (list 'panel panel)))
                   (values (list (list 'panel panel)) '())))
            (1 (let ((new (list 'min-width panel (nth pick '(50 150 250))))
                     (old (having 'min-width panel)))
                 (if (member new old :test #'equal)
                     (values '() old)
                     (values (list new) old))))
            (2 (values (list (list 'window-width (nth pick '(300 500 900))))
                       (having 'window-width)))
            (3 (let ((old (first (having 'prefers panel))))
                 (values (list (list 'prefers panel (nth pick '(100 200 300)) (fourth old)))
                         (list old)))))
        (values assert retract s3)))))

(deftest-parametrize a-generated-sequence-of-writes
    ((seed steps)
     :rows (loop for seed from 1 to 12 collect (list seed 10)))
  (let* ((p (generated-program))
         (kept (make-fact-session p :backend (cassowary)))
         (synced (make-fact-session p :backend (simplex)))
         (state seed))
    (dotimes (step steps)
      (multiple-value-bind (assert retract next) (generated-write p state)
        (setf state next)
        (multiple-value-bind (delta status changes)
            (update-facts kept :assert assert :retract retract)
          (declare (ignore delta))
          (let* ((fresh (make-fact-session p :backend (simplex)))
                 (fresh-status (nth-value 1 (update-facts fresh)))
                 (synced-changes (synchronize synced))
                 (synced-status (nth-value 1 (stack-optimize:update
                                              (fact-session-session synced)))))
            (testing (format nil "step ~D: assert ~S retract ~S" step assert retract)
              (ok (equal (fresh-comparison kept) '(t t t)))
              (ok (equal (fresh-comparison synced) '(t t t)))
              (ok (equal synced-changes changes))
              (ok (member fresh-status '(:optimal :infeasible)))
              (ok (eq status fresh-status))
              (ok (eq synced-status fresh-status))
              (when (eq fresh-status :optimal)
                (ok (same-members-p (fact-values kept) (fact-values fresh)))
                (ok (same-members-p (fact-values synced) (fact-values fresh)))
                (ok (equal (value-facts kept) (value-facts fresh)))))))))))
