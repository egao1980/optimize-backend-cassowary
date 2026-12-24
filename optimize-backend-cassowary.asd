(defsystem "optimize-backend-cassowary"
  :version "0.0.1"
  :description "optimize-protocol backend: the Cassowary method, incremental solving over exact rationals for interactive use, pure Lisp"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ((:version "optimize-protocol" "0.1.0"))
  :serial t
  :pathname "src"
  :components ((:file "package")))
