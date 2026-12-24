(defpackage #:optimize-backend-cassowary/tests
  (:use #:cl #:rove #:optimize-protocol #:optimize-backend-cassowary)
  (:import-from #:optimize-protocol/conformance
                #:run-conformance
                #:random-session-script
                #:run-session-script)
  (:import-from #:optimize-backend-simplex
                #:simplex-backend)
  (:export #:run-with-cassowary))
