;;; The tests of optimize-protocol/logic (brief: cl-stack
;;; docs/capabilities/optimize.md, "OP4 contract"). They use only what
;;; optimize-protocol/logic, logic-protocol (STACK-LOGIC), optimize-protocol
;;; (STACK-OPTIMIZE), optimize-protocol/acceptance and the three backends
;;; export. They live here because this backend stands above all of them.

(defpackage #:optimize-backend-cassowary/logic/tests
  (:use #:cl #:rove #:optimize-protocol/logic)
  (:export #:run-optimize-tests))
