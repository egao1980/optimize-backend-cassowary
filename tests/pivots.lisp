(in-package #:optimize-backend-cassowary/tests)

;;; optimize-backend-cassowary: the way to an answer. Where several answers
;;; are optimal, the pivots decide which one a caller gets, so a faster
;;; tableau must make the same ones. The numbers below were recorded with
;;; version 0.1.1, whose rows and columns were hash tables.

(defun chain-name (kind place)
  (intern (format nil "~A-~D" kind place) '#:optimize-backend-cassowary/tests))

(defun chain-of (count)
  "COUNT things in a row, each after the one before with a gap of 8: at least
10 wide, preferably 20 to 50, the odd ones half as wide again as the one
before, all of them in 40 each, which is less than they want."
  (let ((places (loop for place below count collect place)))
    (flet ((left (place) (chain-name "LEFT" place))
           (width (place) (chain-name "WIDTH" place)))
      (make-problem
       :variables (loop for place in places
                        collect (left place) collect (width place))
       :constraints
       `((:constraint origin (= ,(left 0) 0))
         ,@(loop for place in (rest places)
                 collect `(:constraint ,(chain-name "AFTER" place)
                           (= ,(left place)
                              (+ ,(left (1- place)) ,(width (1- place)) 8))))
         (:constraint fits (<= (+ ,(left (1- count)) ,(width (1- count)))
                               ,(* 40 count)))
         ,@(loop for place in places
                 collect `(:constraint ,(chain-name "LEAST" place)
                           (>= ,(width place) 10)))
         ,@(loop for place in places
                 collect `(:constraint ,(chain-name "WANTED" place)
                           (= ,(width place) ,(+ 20 (* 10 (mod place 4))))
                           :strength (:weak ,(1+ (mod place 3)))))
         ,@(loop for place in places
                 when (oddp place)
                   collect `(:constraint ,(chain-name "EQUAL" place)
                             (= (* 2 ,(width place)) (* 3 ,(width (1- place))))
                             :strength (:weak 2))))))))

(defun digest (values)
  "One number for VALUES, an alist of a name and a rational: it changes with
any value and with the order."
  (let ((sum 0))
    (loop for (nil . value) in values
          do (setf sum (mod (+ (* sum 1009) (* 31 (numerator value)) (denominator value))
                            1000000007)))
    sum))

(defun chain-script (count)
  "What a session on (CHAIN-OF COUNT) goes through: after each update its
status, its pivots and the digest of its values. The window gets narrower and
wider, too narrow, and wide again, and a thing is dragged."
  (let ((session (open-session (chain-of count)))
        (end `(+ ,(chain-name "LEFT" (1- count)) ,(chain-name "WIDTH" (1- count))))
        (middle (chain-name "LEFT" (floor count 2))))
    (flet ((seen ()
             (list (second (updated session))
                   (pivots session)
                   (digest (session-values session))))
           (window (width)
             (remove-constraint session 'fits)
             (add-constraint session `(:constraint fits (<= ,end ,width)))))
      (append
       (list (seen))
       (loop for width in (list (* 38 count) (* 45 count) (* 12 count) (* 41 count))
             do (window width)
             collect (seen))
       (progn
         (add-edit-variable session middle)
         (loop for value in (list (* 15 count) (* 25 count))
               do (suggest-value session middle value)
               collect (seen)))))))

(deftest chains-take-the-pivots-of-0-1-1
  (ok (equal (chain-script 6)
             '((:optimal 21 73191177) (:optimal 22 991492468) (:optimal 23 73191177)
               (:infeasible 32 73191177) (:optimal 41 73191177)
               (:optimal 44 911192040) (:optimal 51 756602675))))
  (ok (equal (chain-script 25)
             '((:optimal 75 432592883) (:optimal 80 435272695) (:optimal 89 877625006)
               (:infeasible 120 877625006) (:optimal 150 444185628)
               (:optimal 169 443856608) (:optimal 189 613940519))))
  (ok (equal (chain-script 80)
             '((:optimal 241 884495601) (:optimal 264 451727917)
               (:optimal 292 811680415) (:infeasible 393 811680415)
               (:optimal 473 80776101) (:optimal 528 945001676)
               (:optimal 593 650087828)))))

(deftest a-chain-moves-with-its-end
  ;; the conformance suite holds every range to its word; this is what a layout
  ;; asks for: the window's row, over the widths at which all things fit
  (let* ((problem (make-problem
                   :variables '(left (width :lower 0))
                   :constraints '((:constraint origin (= left 0))
                                  (:constraint window (<= (+ left width) 300))
                                  (:constraint wanted (= width 120) :strength :weak)
                                  (:constraint half (= width 150) :strength :strong)))))
    (multiple-value-bind (solution range)
        (solve-range problem 'window :backend (cassowary))
      (ok (equal (solution-values solution) '((left . 0) (width . 150))))
      (ok (equal range '(:low -150 :high nil :slopes ((left . 0) (width . 0))))))
    (multiple-value-bind (solution range)
        (solve-range problem 'half :backend (cassowary))
      (ok (equal (solution-values solution) '((left . 0) (width . 150))))
      (ok (equal (getf range :slopes) '((left . 0) (width . 1)))))))
