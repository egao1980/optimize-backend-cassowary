(in-package #:optimize-backend-cassowary/tests)

;;; optimize-backend-cassowary: generated session scripts beyond the
;;; reference backend's reach. RUN-SESSION-SCRIPT compares every update with
;;; a fresh solve of SESSION-PROBLEM by the simplex backend, in status,
;;; violation totals and objectives, and checks the delta, the kept values
;;; and the empty delta of an update with nothing changed.

(defun expect-session-script (seed &rest keys)
  "The script that SEED and KEYS name, run on a fresh backend under test
with the simplex backend as oracle, agrees at every update."
  (multiple-value-bind (problem script) (apply #'random-session-script seed keys)
    (multiple-value-bind (agreed disagreements)
        (run-session-script (cassowary) problem script :oracle (oracle))
      (ok (null disagreements))
      (ok (eq agreed t)))))

(deftest-parametrize generated-sessions-of-6-variables
    ((seed) :rows (loop for seed from 0 below 40 collect (list seed)))
  (expect-session-script seed :length 60 :variables 6 :max-variables 8
                              :max-constraints 12 :max-soft 6))

(deftest-parametrize generated-sessions-of-10-variables
    ((seed) :rows (loop for seed from 0 below 24 collect (list seed)))
  (expect-session-script seed :length 100 :variables 10 :max-variables 14
                              :max-constraints 24 :max-soft 10))

(deftest-parametrize generated-sessions-of-12-variables
    ((seed) :rows (loop for seed from 0 below 16 collect (list seed)))
  (expect-session-script seed :length 120 :variables 12 :max-variables 16
                              :max-constraints 30 :max-soft 12))

(deftest-parametrize generated-sessions-of-16-variables
    ((seed) :rows (loop for seed from 0 below 8 collect (list seed)))
  (expect-session-script seed :length 160 :variables 16 :max-variables 20
                              :max-constraints 40 :max-soft 16))

(deftest-parametrize generated-sessions-of-20-variables
    ((seed) :rows (loop for seed from 0 below 6 collect (list seed)))
  (expect-session-script seed :length 200 :variables 20 :max-variables 24
                              :max-constraints 48 :max-soft 20))

;;; Long scripts on a small problem: many changes on one tableau.

(deftest-parametrize generated-long-sessions
    ((seed) :rows (loop for seed from 100 below 112 collect (list seed)))
  (expect-session-script seed :length 400 :variables 4 :max-variables 6
                              :max-constraints 10 :max-soft 6))
