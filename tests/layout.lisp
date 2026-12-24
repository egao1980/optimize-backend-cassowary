(in-package #:optimize-backend-cassowary/tests)

;;; optimize-backend-cassowary: layout sessions. A row of panels (see
;;; panels.lisp) whose window is resized and whose dividers are dragged.
;;; Points are asserted only where the head of panels.lisp or the comment
;;; above shows there is one optimal point; otherwise the session is compared
;;; with a re-solving session on the simplex backend in status, violation
;;; totals and objectives.

(defun first-delta (values)
  "The delta of a first update that arrives at VALUES."
  (loop for (name . value) in values collect (list name nil value)))

(defun violations-now (session)
  "The soft constraints SESSION misses at its values: ((id . amount) ...)."
  (problem-violations (session-problem session) (session-values session)))

(defun totals-now (session)
  (problem-violation-totals (session-problem session) (session-values session)))

;;; Equal panels

(deftest a-row-of-equal-panels
  ;; three panels in 800: 800/3 each, whatever the preferred widths, which
  ;; are missed by 800/3 - 100, 300 - 800/3 and 500 - 800/3
  (let ((values (row-values '(800/3 800/3 800/3))))
    (ok (equal values '((left-0 . 0) (width-0 . 800/3) (left-1 . 800/3)
                        (width-1 . 800/3) (left-2 . 1600/3) (width-2 . 800/3))))
    (expect-answer (panel-row 3) values)
    (expect-answer (panel-row 3 :preferred '(100 300 500)) values
                   :violations '((pref-0 . 500/3) (pref-1 . 100/3) (pref-2 . 700/3)))
    (let ((session (open-session (panel-row 3 :preferred '(100 300 500)))))
      (ok (equal (checked-update session) (list (first-delta values) :optimal)))
      (ok (equal (totals-now session) '(0 0 1300/3)))))
  ;; one panel takes the window
  (let ((session (open-session (panel-row 1))))
    (ok (equal (checked-update session) '(((left-0 nil 0) (width-0 nil 800)) :optimal))))
  ;; five panels with gaps of 10 in 1040: 1000 to share
  (let ((session (open-session (panel-row 5 :window 1040 :gap 10)))
        (values (row-values '(200 200 200 200 200) :gap 10)))
    (ok (eql (cdr (assoc 'left-4 values)) 840))
    (ok (equal (checked-update session) (list (first-delta values) :optimal)))
    (ok (null (violations-now session)))))

;;; The window as a required constraint, replaced on resize

(deftest a-window-that-changes
  ;; three panels with gaps of 10: the widths share window - 20
  (let ((session (open-session (panel-row 3 :window 620 :gap 10))))
    (ok (equal (checked-update session)
               (list (first-delta (row-values '(200 200 200) :gap 10)) :optimal)))
    ;; 920: 300 each. left-0 stays at 0 and is not in the delta.
    (ok (eq (resize session 3 920) 'fits))
    (ok (equal (checked-update session)
               '(((width-0 200 300) (left-1 210 310) (width-1 200 300)
                  (left-2 420 620) (width-2 200 300))
                 :optimal)))
    ;; the same width again: nothing moves
    (resize session 3 920)
    (ok (equal (checked-update session) '(nil :optimal)))
    ;; 170: every panel at its minimum of 50
    (resize session 3 170)
    (ok (eq (second (checked-update session)) :optimal))
    (ok (equal (session-values session) (row-values '(50 50 50) :gap 10)))
    ;; a width no double holds: 1/3 each of 21 - 20, with a minimum of 0
    (let ((session (open-session (panel-row 3 :window 21 :gap 10 :minimum 0))))
      (ok (eq (second (checked-update session)) :optimal))
      (ok (equal (session-values session) (row-values '(1/3 1/3 1/3) :gap 10)))
      (resize session 3 22)
      (ok (equal (checked-update session)
                 '(((width-0 1/3 2/3) (left-1 31/3 32/3) (width-1 1/3 2/3)
                    (left-2 62/3 64/3) (width-2 1/3 2/3))
                   :optimal))))))

(deftest an-impossible-window-width
  (let ((session (open-session (panel-row 3 :window 620 :gap 10)))
        (at-620 (row-values '(200 200 200) :gap 10)))
    ;; a required row that has no part in what follows
    (add-constraint session '(:constraint cap (<= width-0 1000)))
    (checked-update session)
    ;; 169 is one short of three minimums and two gaps
    (resize session 3 169)
    (ok (equal (checked-update session) '(nil :infeasible)))
    (ok (equal (session-values session) at-620))
    ;; The core, by constraint id, in row order (FITS was added last). Every
    ;; row of the row of panels is part of it: without ORIGIN or a CHAIN a
    ;; left is free, without a MIN a width is. CAP is not.
    (multiple-value-bind (core infeasible-p) (session-infeasible-core session)
      (ok (eq infeasible-p t))
      (ok (equal core '(origin chain-1 chain-2 min-0 min-1 min-2 fits)))
      (expect-irreducible (session-problem session) core))
    ;; any infeasible subset will do when it need not be minimal
    (multiple-value-bind (core infeasible-p) (session-infeasible-core session :minimal nil)
      (ok (eq infeasible-p t))
      (ok (eq (solution-status (solve (restrict-problem (session-problem session) core)
                                      :backend (oracle)))
              :infeasible)))
    ;; the session goes on: a drag while the window is impossible
    (add-edit-variable session 'left-1)
    (suggest-value session 'left-1 100)
    (ok (equal (checked-update session) '(nil :infeasible)))
    (ok (equal (session-values session) at-620))
    ;; Recovery. 320 leaves 300 to the widths. The wish left-1 = 100 holds:
    ;; width-0 is 90 (the gap is 10) and the other two share 210.
    (resize session 3 320)
    (ok (eq (second (checked-update session)) :optimal))
    (ok (equal (session-values session) (row-values '(90 105 105) :gap 10)))
    (ok (equal (multiple-value-list (session-infeasible-core session)) '(nil nil)))
    ;; and 170 holds only at the minimums: left-1 is 60, the wish is missed
    ;; by 40
    (resize session 3 170)
    (ok (eq (second (checked-update session)) :optimal))
    (ok (equal (session-values session) (row-values '(50 50 50) :gap 10)))
    (ok (equal (violations-now session) '(((:edit left-1) . 40))))))

(deftest a-conflict-inside-a-row
  (let ((session (open-session (panel-row 3 :window 620 :gap 10)))
        (at-620 (row-values '(200 200 200) :gap 10)))
    (add-constraint session '(:constraint cap (<= width-0 1000)))
    (checked-update session)
    ;; WIDE: width-1 >= 520 leaves 80 to two panels that need 50 each.
    ;; MIN-1 and CAP have no part in it; everything else has.
    (add-constraint session '(:constraint wide (>= width-1 520)))
    (ok (equal (checked-update session) '(nil :infeasible)))
    (ok (equal (session-values session) at-620))
    (multiple-value-bind (core infeasible-p) (session-infeasible-core session)
      (ok (eq infeasible-p t))
      (ok (equal core '(origin chain-1 chain-2 fits min-0 min-2 wide)))
      (expect-irreducible (session-problem session) core))
    ;; WIDE goes: the row is as it was
    (remove-constraint session 'wide)
    (ok (equal (checked-update session) '(nil :optimal)))
    ;; width-1 >= 400. The :medium total is (w1 - w0) + (w1 - w2) =
    ;; 3 w1 - 600, least at w1 = 400: 600, however the other two share 200.
    (add-constraint session '(:constraint wide (>= width-1 400)))
    (ok (eq (second (checked-update session)) :optimal))
    (ok (eql (session-value session 'width-1) 400))
    (ok (equal (totals-now session) '(0 600 0)))))

;;; Preferred widths

(deftest preferred-widths
  ;; No EQUAL. Preferred 200, 300, 200 with weights 4, 1, 2. The widths
  ;; sum to the window, so they miss their preferences by at least
  ;; |window - 700| in all, and the cheapest panel to miss is the second.
  (let ((session (open-session
                  (panel-row 3 :window 1000 :equal nil
                               :preferred '((200 4) (300 1) (200 2))))))
    ;; 1000: the second takes all 300 over
    (ok (equal (checked-update session)
               (list (first-delta (row-values '(200 600 200))) :optimal)))
    (ok (equal (violations-now session) '((pref-1 . 300))))
    ;; 700: every preference holds
    (resize session 3 700)
    (checked-update session)
    (ok (equal (session-values session) (row-values '(200 300 200))))
    (ok (null (violations-now session)))
    ;; 600: the second gives 100
    (resize session 3 600)
    (checked-update session)
    (ok (equal (session-values session) (row-values '(200 200 200))))
    ;; 400: 300 short. The second gives 250 and is at its minimum; the
    ;; other 50 come from the third, weight 2, not from the first, weight 4.
    (resize session 3 400)
    (checked-update session)
    (ok (equal (session-values session) (row-values '(200 50 150))))
    (ok (equal (violations-now session) '((pref-1 . 250) (pref-2 . 50))))
    (ok (equal (totals-now session) '(0 0 350)))
    ;; 150: the minimums; 149: impossible, the last row stays
    (resize session 3 150)
    (checked-update session)
    (ok (equal (session-values session) (row-values '(50 50 50))))
    (resize session 3 149)
    (ok (equal (checked-update session) '(nil :infeasible)))
    (ok (equal (session-values session) (row-values '(50 50 50))))
    (resize session 3 1000)
    (checked-update session)
    (ok (equal (session-values session) (row-values '(200 600 200)))))
  ;; A sidebar and two editors. EQUAL-2 (medium) keeps the editors equal;
  ;; PREF-0 (weak) keeps the sidebar at 200.
  (let ((session (open-session
                  (panel-row 3 :window 1000 :equal '(2) :preferred '(200 nil nil)))))
    (checked-update session)
    (ok (equal (session-values session) (row-values '(200 400 400))))
    ;; 260: the editors, equal, need 50 each, which leaves 160
    (resize session 3 260)
    (checked-update session)
    (ok (equal (session-values session) (row-values '(160 50 50))))
    (ok (equal (violations-now session) '((pref-0 . 40))))))

;;; A dragged divider

(deftest a-dragged-divider
  ;; three panels in 600, minimum 50: 200 each
  (let ((session (open-session (panel-row 3 :window 600))))
    (checked-update session)
    (ok (eq (add-edit-variable session 'left-1 :strong) 'left-1))
    (flet ((drag (position)
             (suggest-value session 'left-1 position)
             (checked-update session)))
      ;; 300: the first panel is 300, the others share the rest
      (ok (equal (drag 300)
                 '(((width-0 200 300) (left-1 200 300) (width-1 200 150)
                    (left-2 400 450) (width-2 200 150))
                   :optimal)))
      (ok (equal (violations-now session) '((equal-1 . 150))))
      ;; 310: one move of the pointer
      (ok (equal (drag 310)
                 '(((width-0 300 310) (left-1 300 310) (width-1 150 145)
                    (left-2 450 455) (width-2 150 145))
                   :optimal)))
      ;; 20: below the minimum of the first panel. The wish is nearest at
      ;; 50, and it still comes before the equal widths.
      (drag 20)
      (ok (equal (session-values session) (row-values '(50 275 275))))
      (ok (equal (violations-now session) '((equal-1 . 225) ((:edit left-1) . 30))))
      ;; 580: the other two need 100, so 500 is as far as it goes
      (drag 580)
      (ok (equal (session-values session) (row-values '(500 50 50))))
      (ok (equal (violations-now session) '((equal-1 . 450) ((:edit left-1) . 80))))
      ;; 500 and 501: the divider is there already, nothing moves
      (ok (equal (drag 500) '(nil :optimal)))
      (ok (equal (violations-now session) '((equal-1 . 450))))
      (ok (equal (drag 501) '(nil :optimal)))
      ;; a pointer between pixels
      (drag 601/2)
      (ok (equal (session-values session) (row-values '(601/2 599/4 599/4)))))
    ;; the drag ends: equal again
    (ok (eq (remove-edit-variable session 'left-1) t))
    (checked-update session)
    (ok (equal (session-values session) (row-values '(200 200 200)))))
  ;; Two dividers held at once, four panels in 800: the outer panels are
  ;; 100 each. The widths go from 100 up to the widest and back to 100, so
  ;; the :medium total is at least twice (widest - 100), and the widest of
  ;; the two in the middle is at least 300: both 300.
  (let ((session (open-session (panel-row 4 :window 800))))
    (add-edit-variable session 'left-1)
    (add-edit-variable session 'left-3)
    (suggest-value session 'left-1 100)
    (suggest-value session 'left-3 700)
    (ok (equal (checked-update session)
               (list (first-delta (row-values '(100 300 300 100))) :optimal)))
    (ok (equal (totals-now session) '(0 400 0)))))

;;; The window as an edit variable

(deftest the-window-as-an-edit-variable
  (let ((session (open-session (panel-row 3 :window :variable))))
    ;; nothing says how wide the window is: equal panels of any width
    (ok (eq (second (checked-update session)) :optimal))
    (ok (equal (totals-now session) '(0 0 0)))
    (ok (eq (add-edit-variable session 'window) 'window))
    (flet ((window (width)
             (suggest-value session 'window width)
             (checked-update session)))
      (window 600)
      (ok (equal (session-values session) (row-values '(200 200 200) :window 600)))
      ;; 900: everything but left-0 moves
      (ok (equal (window 900)
                 '(((width-0 200 300) (left-1 200 300) (width-1 200 300)
                    (left-2 400 600) (width-2 200 300) (window 600 900))
                   :optimal)))
      ;; 120 is below three minimums. The window is a wish here, not a
      ;; required row: it is missed by 30 and nothing is infeasible.
      (window 120)
      (ok (equal (session-values session) (row-values '(50 50 50) :window 150)))
      (ok (equal (violations-now session) '(((:edit window) . 30))))
      (ok (equal (window 150) '(nil :optimal)))
      (window 600)
      ;; A divider with twice the weight of the window, both :strong.
      ;; With window = 600 + a and left-1 = 580 - b, the other two panels
      ;; need 100: a + b >= 80. |a| + 2 |b| is at least 80 + |b|: least at
      ;; b = 0, a = 80. The divider holds and the window gives.
      (ok (eq (add-edit-variable session 'left-1 '(:strong 2)) 'left-1))
      (suggest-value session 'left-1 580)
      (checked-update session)
      (ok (equal (session-values session) (row-values '(580 50 50) :window 680)))
      (ok (equal (violations-now session)
                 '((equal-1 . 530) ((:edit window) . 80))))
      ;; The same divider at :weak: the window holds, the equal widths
      ;; (medium) hold, and the divider is missed by 380.
      (remove-edit-variable session 'left-1)
      (add-edit-variable session 'left-1 :weak)
      (suggest-value session 'left-1 580)
      (checked-update session)
      (ok (equal (session-values session) (row-values '(200 200 200) :window 600)))
      (ok (equal (violations-now session) '(((:edit left-1) . 380))))
      (ok (equal (session-edit-variables session)
                 '((window :strong 600) (left-1 :weak 580)))))))

;;; Against a re-solving session on the simplex backend

(defparameter *row-scripts*
  '(;; count, PANEL-ROW keys, the divider, where it is dragged, window widths
    ;; (the least possible width and one less among them)
    (4 (:window 800)
     2 (400 410 100 60 20 0 700 780 395 801/2)
     (1000 640 200 199 150 800))
    ;; no EQUAL and equal weights: the room over the preferences can go to
    ;; any panel, so the optimal points are many
    (4 (:window 1000 :equal nil :preferred (200 200 200 200))
     2 (400 500 150 90 880 420)
     (600 800 1200 199 200 2000))
    (6 (:window 1200 :gap 8 :minimum 40 :preferred (100 200 nil (300 2) 150 (120 3)))
     3 (600 640 700 1000 1150 300 120 80 0 596)
     (1500 900 500 280 279 1200))
    (8 (:window 1600 :gap 4 :minimum 30 :equal (1 2 5 6)
        :preferred ((300 5) nil 120 (200 1/2) nil 90 (400 2) 100))
     4 (800 820 900 1300 1560 200 100 804)
     (2000 1000 400 268 267 1600))
    (12 (:window 2400 :gap 4 :minimum 30
         :preferred (100 (150 2) nil 300 (300 3) nil 80 80 (500 1/3) nil 120 60))
     6 (1200 1210 1220 1500 2300 2390 600 200 100 1202)
     (3000 1200 404 403 2400))
    (16 (:window 3200 :gap 2 :minimum 20 :equal (1 2 3 8 9 12 15)
         :preferred (nil 100 100 (250 4) nil 80 80 300 (40 2) nil nil 150 (500 1/2) 60 nil 200))
     8 (1600 1610 1700 2400 3100 3190 800 300 100 1601)
     (4000 1000 350 349 3200))))

(deftest-parametrize layout-sessions-agree-with-re-solving-on-simplex
    ((count keys divider moves windows) :rows *row-scripts*)
  (let ((pair (open-pair (apply #'panel-row count keys)))
        (name (left-of divider)))
    (expect-agreement pair)
    ;; the drag: one SUGGEST-VALUE and one UPDATE per move
    (on-both pair (lambda (session) (add-edit-variable session name :strong)))
    (expect-agreement pair)
    (dolist (position moves)
      (on-both pair (lambda (session) (suggest-value session name position)))
      (expect-agreement pair))
    ;; the window changes while the divider is held, an impossible width
    ;; included
    (dolist (window windows)
      (on-both pair (lambda (session) (resize session count window)))
      (expect-agreement pair))
    ;; the drag ends
    (on-both pair (lambda (session) (remove-edit-variable session name)))
    (expect-agreement pair)))

(deftest-parametrize window-and-dividers-as-edit-variables-agree-with-simplex
    ((count keys)
     :rows '((3 (:window :variable))
             (5 (:window :variable :gap 6 :minimum 40
                 :preferred (100 (200 3) nil 150 (300 2))))
             (7 (:window :variable :gap 2 :equal (1 3 4)
                 :preferred (nil 100 100 (250 4) nil 80 80)))))
  (let ((pair (open-pair (apply #'panel-row count keys)))
        (first-divider (left-of 1))
        (last-divider (left-of (1- count))))
    (expect-agreement pair)
    (on-both pair (lambda (session) (add-edit-variable session 'window '(:strong 3))))
    (on-both pair (lambda (session) (add-edit-variable session first-divider :strong)))
    (on-both pair (lambda (session) (add-edit-variable session last-divider '(:medium 2))))
    ;; (window, first divider, last divider), NIL for no new wish
    (loop for (window first last) in '((1000 nil nil) (1000 200 nil) (1000 200 800)
                                       (1100 210 800) (700 220 800) (300 230 100)
                                       (100 30 20) (2000 1900 1950) (1000 500 500)
                                       (1001/2 nil 1001/3))
          do (when window
               (on-both pair (lambda (session) (suggest-value session 'window window))))
             (when first
               (on-both pair (lambda (session) (suggest-value session first-divider first))))
             (when last
               (on-both pair (lambda (session) (suggest-value session last-divider last))))
             (expect-agreement pair))
    (on-both pair (lambda (session) (remove-edit-variable session 'window)))
    (expect-agreement pair)))
