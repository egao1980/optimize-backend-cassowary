(in-package #:optimize-backend-cassowary/logic/tests)

;;; Acceptance is optimize-protocol/acceptance's. The bridge adds NAME-FACTS,
;;; so that criteria can speak of pairs.

(defun judged (fs criteria)
  "The judgement of a solve of the session's problem, with the name facts."
  (optimize-protocol/acceptance:judge
   (stack-optimize:solve (fact-session-problem fs) :backend (simplex))
   :criteria criteria
   :facts (name-facts fs)))

(defun sidebar-at-most (limit)
  "Criteria: there is an answer and the sidebar is not wider than LIMIT."
  (optimize-protocol/acceptance:extend-criteria
   optimize-protocol/acceptance:*default-criteria*
   :rules `((rule (:too-wide) :- (:variable-name ?x width sidebar)
                  (:measured :value ?x ?lo ?hi) (> ?lo ,limit)))
   :goal '(and (:answered) (not (:too-wide)))))

(defun window-filled-to (limit)
  "Criteria: the widths in the window's row add up to no more than LIMIT."
  (optimize-protocol/acceptance:extend-criteria
   optimize-protocol/acceptance:*default-criteria*
   :rules `((rule (:overfull) :- (:row-name ?r fits window)
                  (:measured :row ?r ?lo ?hi) (> ?hi ,limit)))
   :goal '(and (:answered) (not (:overfull)))))

(deftest criteria-that-speak-of-pairs
  ;; TWO-PANEL-LAYOUT has one optimum: the editor 500, the sidebar 250.
  (let ((fs (make-fact-session (two-panel-layout) :backend (cassowary))))
    (testing "a variable by its pair"
      (let ((accepted (judged fs (sidebar-at-most 300)))
            (refused (judged fs (sidebar-at-most 200))))
        (ok (optimize-protocol/acceptance:judgement-accepted-p accepted))
        (ok (not (optimize-protocol/acceptance:judgement-accepted-p refused)))
        (ok (eq :optimal (optimize-protocol/acceptance:judgement-status refused)))
        (ok (equal (optimize-protocol/acceptance:judgement-results refused)
                   '(((:answered) . t) ((not (:too-wide)) . nil))))
        (testing "the name facts are among the judgement's facts"
          (ok (subsetp (name-facts fs)
                       (optimize-protocol/acceptance:judgement-facts refused)
                       :test #'equal))
          (ok (= 1 (length (optimize-protocol/acceptance:judgement-query
                            refused '(:variable-name ?x width sidebar))))))))
    (testing "at the limit itself the answer is accepted"
      (ok (optimize-protocol/acceptance:judgement-accepted-p (judged fs (sidebar-at-most 250))))
      (ok (not (optimize-protocol/acceptance:judgement-accepted-p
                (judged fs (sidebar-at-most 249))))))
    (testing "a row by its pair"
      (ok (optimize-protocol/acceptance:judgement-accepted-p (judged fs (window-filled-to 750))))
      (ok (not (optimize-protocol/acceptance:judgement-accepted-p
                (judged fs (window-filled-to 700))))))))

(deftest name-facts-of-a-layout
  (let ((fs (make-fact-session (two-panel-layout) :backend (cassowary))))
    (ok (equal (name-facts fs)
               (list (list :variable-name (variable-symbol fs 'width 'editor) 'width 'editor)
                     (list :variable-name (variable-symbol fs 'width 'sidebar) 'width 'sidebar)
                     (list :row-name (row-symbol fs 'fits 'window) 'fits 'window)
                     (list :row-name (row-symbol fs 'min-width 'editor) 'min-width 'editor)
                     (list :row-name (row-symbol fs 'min-width 'sidebar) 'min-width 'sidebar)
                     (list :row-name (row-symbol fs 'prefer 'editor) 'prefer 'editor)
                     (list :row-name (row-symbol fs 'prefer 'sidebar) 'prefer 'sidebar))))
    (testing "the names are not vocabulary: the program does not hold them"
      (ok (null (stack-logic:program-facts (fact-session-program fs) :relation :variable-name)))
      (ok (null (stack-logic:program-facts (fact-session-program fs) :relation :row-name))))))

(deftest judging-the-session-of-a-changed-program
  (let* ((p (two-panel-layout))
         (fs (make-fact-session p :backend (cassowary))))
    (update-facts fs :assert '((window-width 700)) :retract '((window-width 800)))
    (testing "in a window of 700 the sidebar is 200"
      (ok (optimize-protocol/acceptance:judgement-accepted-p (judged fs (sidebar-at-most 200))))
      (ok (not (optimize-protocol/acceptance:judgement-accepted-p
                (judged fs (sidebar-at-most 199)))))
      (ok (optimize-protocol/acceptance:judgement-accepted-p (judged fs (window-filled-to 700)))))))
