(in-package #:optimize-backend-cassowary/tests)

;;; A row of panels: the layout problem of the first consumer, ui-protocol's
;;; layout slice. Panel I has the variables LEFT-I and WIDTH-I.
;;;
;;; Required:
;;;   ORIGIN    left-0 = 0
;;;   CHAIN-I   left-i = left-(i-1) + width-(i-1) + gap        (i >= 1)
;;;   FITS      left-(n-1) + width-(n-1) = the window width
;;;   MIN-I     width-i >= minimum
;;; :medium:
;;;   EQUAL-I   width-(i-1) = width-i                          (neighbours)
;;; :weak:
;;;   PREF-I    width-i = a preferred width, with a weight
;;;
;;; With W' = window - (n - 1) gap, the required rows say: the widths sum to
;;; W' and each is at least the minimum; the lefts follow from the widths.
;;; So the row can hold exactly when W' >= n minimum.
;;;
;;; What EQUAL decides (used by the tests). The :medium total is the total
;;; variation of the widths, sum of |w(i-1) - w(i)|, which is at least
;;; max w - min w.
;;; - Nothing else in the way: zero exactly when all widths are W'/n, which
;;;   the minimum allows whenever the row can hold. One optimal point, and
;;;   the preferred widths have no say.
;;; - A divider at left-k held where it is asked (a :strong wish that can
;;;   hold): the first k widths sum to A, the others to B. The widest of the
;;;   first k is at least A/k and the narrowest of the others at most
;;;   B/(n-k) (or the other way round), so the total is at least
;;;   |A/k - B/(n-k)|, with equality only when the first k are all A/k and
;;;   the others all B/(n-k). When both are at least the minimum that is
;;;   the one optimal point.

(defun panel-symbol (prefix index)
  "The symbol PREFIX-INDEX of this package, as LEFT-0."
  (intern (format nil "~A-~D" prefix index) '#:optimize-backend-cassowary/tests))

(defun left-of (index) (panel-symbol "LEFT" index))
(defun width-of (index) (panel-symbol "WIDTH" index))

(defun fits-constraint (count window)
  "The constraint FITS of a row of COUNT panels: its right edge is WINDOW, a
number or the name of a variable."
  `(:constraint fits (= (+ ,(left-of (1- count)) ,(width-of (1- count))) ,window)))

(defun panel-row (count &key (window 800) (gap 0) (minimum 50) (equal t) preferred)
  "The problem of a row of COUNT panels, see the head of this file.
WINDOW is the window width: a number, for a required constraint that
RESIZE replaces, or :VARIABLE, for a variable WINDOW (declared last) that a
session makes an edit variable. EQUAL is T for EQUAL-I between all
neighbours, or the list of the I that have it. PREFERRED lists, per panel,
NIL, a width, or (width weight)."
  (let ((variable-p (eq window :variable)))
    (make-problem
     :variables (append (loop for i below count
                              collect (left-of i)
                              collect (width-of i))
                        (when variable-p '(window)))
     :constraints
     (append
      `((:constraint origin (= ,(left-of 0) 0)))
      (loop for i from 1 below count
            collect `(:constraint ,(panel-symbol "CHAIN" i)
                                  (= ,(left-of i)
                                     (+ ,(left-of (1- i)) ,(width-of (1- i)) ,gap))))
      (list (fits-constraint count (if variable-p 'window window)))
      (loop for i below count
            collect `(:constraint ,(panel-symbol "MIN" i) (>= ,(width-of i) ,minimum)))
      (loop for i from 1 below count
            when (or (eq equal t) (member i equal))
              collect `(:constraint ,(panel-symbol "EQUAL" i)
                                    (= ,(width-of (1- i)) ,(width-of i))
                                    :strength :medium))
      (loop for i below count
            for wish in preferred
            when wish
              collect `(:constraint ,(panel-symbol "PREF" i)
                                    (= ,(width-of i) ,(if (consp wish) (first wish) wish))
                                    :strength ,(if (consp wish)
                                                   (list :weak (second wish))
                                                   :weak)))))))

(defun resize (session count window)
  "Replace the required constraint FITS of SESSION, a row of COUNT panels:
the window is WINDOW wide now. FITS becomes the last constraint."
  (remove-constraint session 'fits)
  (add-constraint session (fits-constraint count window)))

(defun row-values (widths &key (gap 0) window)
  "The values of a row with WIDTHS, in declaration order: each left follows
from the widths before it and GAP. WINDOW, when given, is the value of the
variable WINDOW, declared last."
  (let ((left 0)
        (values '()))
    (loop for width in widths
          for i from 0
          do (push (cons (left-of i) left) values)
             (push (cons (width-of i) width) values)
             (incf left (+ width gap)))
    (when window
      (push (cons 'window window) values))
    (nreverse values)))
