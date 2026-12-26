(in-package #:optimize-backend-cassowary/logic/tests)

;;; FACT-VALUES, FACT-VALUE, VALUE-FACTS.

(deftest before-the-first-answer
  (let ((fs (make-fact-session (two-panel-layout) :backend (cassowary))))
    (ok (null (fact-values fs)))
    (ok (null (value-facts fs)))
    (ok (equal (multiple-value-list (fact-value fs 'width 'editor)) '(nil nil)))))

(deftest values-with-pairs
  (let ((fs (make-fact-session (two-panel-layout) :backend (cassowary))))
    (update-facts fs)
    (testing "FACT-VALUES is SESSION-VALUES with pairs, in the session's order"
      (ok (equal (fact-values fs) '((width editor 500) (width sidebar 250))))
      (ok (equal (fact-values fs)
                 (loop for (symbol . value)
                         in (stack-optimize:session-values (fact-session-session fs))
                       collect (append (variable-key fs symbol) (list value))))))
    (testing "FACT-VALUE: the value and T"
      (ok (equal (multiple-value-list (fact-value fs 'width 'editor)) '(500 t)))
      (ok (equal (multiple-value-list (fact-value fs 'width 'sidebar)) '(250 t))))
    (testing "FACT-VALUE: NIL and NIL for a pair that is no variable"
      (ok (equal (multiple-value-list (fact-value fs 'width 'nobody)) '(nil nil)))
      (ok (equal (multiple-value-list (fact-value fs 'fits 'window)) '(nil nil))))
    (testing "VALUE-FACTS: ground atoms, sorted by FACT<"
      (ok (equal (value-facts fs) '((:value width editor 500) (:value width sidebar 250)))))))

(deftest a-variable-without-a-value-yet
  (multiple-value-bind (fs p) (panel-session)
    (update-facts fs)
    (let ((editor (fact-value fs 'width 'editor)))
      (apply-delta fs (stack-logic:update p :assert '((panel preview))))
      (testing "added since the last answer: NIL and NIL"
        (ok (variable-symbol fs 'width 'preview))
        (ok (equal (multiple-value-list (fact-value fs 'width 'preview)) '(nil nil)))
        (ok (equal (multiple-value-list (fact-value fs 'width 'editor)) (list editor t)))
        (ok (= 2 (length (fact-values fs)))))
      (testing "a removed variable leaves the values at the change"
        (apply-delta fs (stack-logic:update p :retract '((panel editor))))
        (ok (equal (multiple-value-list (fact-value fs 'width 'editor)) '(nil nil)))
        (ok (equal (mapcar (lambda (entry) (subseq entry 0 2)) (fact-values fs))
                   '((width sidebar))))
        (ok (equal (mapcar (lambda (fact) (subseq fact 0 3)) (value-facts fs))
                   '((:value width sidebar))))))))

(deftest values-are-exact
  (let ((fs (make-fact-session
             (program-of '((:variable x a) (:variable x b)
                           (:row third a := 1) (:term third a x a 3)
                           (:row twice b := 0) (:term twice b x b 1) (:term twice b x a -2)))
             :backend (cassowary))))
    (ok (equal (multiple-value-list (update-facts fs))
               '(((x a nil 1/3) (x b nil 2/3)) :optimal nil)))
    (ok (equal (fact-values fs) '((x a 1/3) (x b 2/3))))
    (ok (equal (value-facts fs) '((:value x a 1/3) (:value x b 2/3))))))

(deftest value-facts-are-sorted-not-in-session-order
  (multiple-value-bind (fs p) (panel-session)
    (update-facts fs :assert '((panel aside) (min-width aside 20)))
    (testing "the session's order: the added variable last"
      (ok (equal (mapcar (lambda (entry) (subseq entry 0 2)) (fact-values fs))
                 '((width editor) (width sidebar) (width aside)))))
    (testing "FACT< order"
      (ok (equal (mapcar (lambda (fact) (subseq fact 0 3)) (value-facts fs))
                 '((:value width aside) (:value width editor) (:value width sidebar))))
      (ok (equal (value-facts fs) (stack-logic:sort-facts (value-facts fs)))))
    (ok (equal (problem-facts p) (fact-session-facts fs)))))

(deftest value-facts-can-be-asserted
  (let* ((p (two-panel-layout))
         (fs (make-fact-session p :backend (cassowary))))
    (update-facts fs)
    (testing "into another program"
      (let ((other (program-of '())))
        (stack-logic:update other :assert (value-facts fs))
        (ok (equal (stack-logic:program-facts other)
                   '((:value width editor 500) (:value width sidebar 250))))
        (ok (stack-logic:holds-p other '(:value width editor 500)))))
    (testing "into its own program: :value is not vocabulary"
      (let ((before (snapshot fs)))
        (ok (equal (update-list fs :assert (value-facts fs)) '(nil :optimal nil)))
        (ok (equal (stack-logic:program-facts p :relation :value)
                   '((:value width editor 500) (:value width sidebar 250))))
        (ok (equal (snapshot fs) before))))
    (testing "the bridge itself never writes them"
      (let ((fs2 (make-fact-session (two-panel-layout) :backend (cassowary))))
        (update-facts fs2)
        (ok (null (stack-logic:program-facts (fact-session-program fs2) :relation :value)))))))
