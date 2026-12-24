(defsystem "optimize-backend-cassowary"
  :version "0.1.0"
  :description "optimize-protocol backend: the Cassowary method, incremental solving over exact rationals for interactive use, pure Lisp"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ((:version "optimize-protocol" "0.2.0"))
  :serial t
  :pathname "src"
  :components ((:file "package")
               (:file "tableau")
               (:file "cassowary"))
  :in-order-to ((test-op (test-op "optimize-backend-cassowary/tests"))))

(defsystem "optimize-backend-cassowary/tests"
  :version "0.1.0"
  :description "Tests of optimize-backend-cassowary, and the optimize-protocol conformance suite on it"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ("optimize-backend-cassowary"
               "optimize-protocol/conformance"
               "optimize-backend-simplex"
               (:version "rove" "0.11.1"))
  :serial t
  :pathname "tests"
  :components ((:file "package")
               (:file "support")
               (:file "panels")
               (:file "solve")
               (:file "sessions")
               (:file "layout")
               (:file "generated"))
  :perform (test-op (o c)
                    (unless (symbol-call :optimize-backend-cassowary/tests
                                         :run-with-cassowary)
                      (error "tests failed for ~A" (component-name c)))))
