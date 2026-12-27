(defsystem "optimize-backend-cassowary"
  :version "0.2.0"
  :description "optimize-protocol backend: the Cassowary method, incremental solving over exact rationals for interactive use, pure Lisp"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ((:version "optimize-protocol" "0.13.0"))
  :serial t
  :pathname "src"
  :components ((:file "package")
               (:file "tableau")
               (:file "cassowary"))
  :in-order-to ((test-op (test-op "optimize-backend-cassowary/tests"))))

(defsystem "optimize-backend-cassowary/tests"
  :version "0.2.0"
  :description "Tests of optimize-backend-cassowary, the optimize-protocol conformance suite on it, and the tests of optimize-protocol/logic"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ("optimize-backend-cassowary"
               "optimize-protocol/conformance"
               "optimize-backend-simplex"
               "optimize-backend-cassowary/logic/tests"
               (:version "rove" "0.15.1"))
  :serial t
  :pathname "tests"
  :components ((:file "package")
               (:file "support")
               (:file "panels")
               (:file "solve")
               (:file "sessions")
               (:file "layout")
               (:file "generated")
               (:file "pivots"))
  ;; Both suites always run; the test-op fails when either one failed.
  :perform (test-op (o c)
                    (let ((own (symbol-call :optimize-backend-cassowary/tests
                                            :run-with-cassowary))
                          (logic (symbol-call :optimize-backend-cassowary/logic/tests
                                              :run-optimize-tests)))
                      (unless (and own logic)
                        (error "tests failed for ~A~:[ (its own suite)~;~]~:[ (optimize-protocol/logic)~;~]"
                               (component-name c) own logic)))))

;;; Moved from logic-protocol 0.9.0 (logic-protocol/optimize/tests). They run
;;; on three backends; this repo stands above all of them.
(defsystem "optimize-backend-cassowary/logic/tests"
  :version "0.1.1"
  :description "The tests of optimize-protocol/logic, on logic-backend-datalog, optimize-backend-simplex and optimize-backend-cassowary"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ("logic-protocol"
               (:version "optimize-protocol/logic" "0.11.0")
               (:version "logic-backend-datalog" "0.8.1")
               (:version "optimize-backend-simplex" "0.2.0")
               "optimize-backend-cassowary"
               "optimize-protocol/acceptance"
               (:version "rove" "0.15.1"))
  :serial t
  :pathname "tests/logic"
  :components ((:file "package")
               (:file "support")
               (:file "facts")
               (:file "session")
               (:file "symbols")
               (:file "checks")
               (:file "objective")
               (:file "delta")
               (:file "synchronize")
               (:file "update")
               (:file "left-out")
               (:file "values")
               (:file "integer")
               (:file "core")
               (:file "text")
               (:file "acceptance")
               (:file "review"))
  :perform (test-op (o c)
                    (unless (symbol-call :optimize-backend-cassowary/logic/tests :run-optimize-tests)
                      (error "tests failed for ~A" (component-name c)))))
