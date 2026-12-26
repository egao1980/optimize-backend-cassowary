(in-package #:optimize-backend-cassowary/logic/tests)

;;; Names: pairs in logic, symbols in optimize-protocol.

(deftest symbols-are-uninterned-and-named-by-the-pair
  (let* ((fs (make-fact-session (two-panels) :backend (cassowary)))
         (variable (variable-symbol fs 'width 'sidebar))
         (row (row-symbol fs 'min-width 'sidebar)))
    (ok (symbolp variable))
    (ok (null (symbol-package variable)))
    (ok (equal (symbol-name variable) "WIDTH.SIDEBAR"))
    (ok (symbolp row))
    (ok (null (symbol-package row)))
    (ok (equal (symbol-name row) "MIN-WIDTH.SIDEBAR"))
    (testing "the same symbol at every call"
      (ok (eq variable (variable-symbol fs 'width 'sidebar)))
      (ok (eq row (row-symbol fs 'min-width 'sidebar))))
    (testing "they are the names and ids of the problem"
      (ok (equal (mapcar #'stack-optimize:variable-name
                         (stack-optimize:problem-variables (fact-session-problem fs)))
                 (list (variable-symbol fs 'width 'editor) variable)))
      (ok (equal (mapcar #'first (stack-optimize:problem-rows (fact-session-problem fs)))
                 (list (row-symbol fs 'fits 'window)
                       (row-symbol fs 'min-width 'editor)
                       row))))))

(deftest names-of-other-constants
  (testing "the two constants printed with ~A, joined by a dot"
    (let ((fs (make-fact-session
               (program-of '((:variable "left edge" 3) (:variable :k 1/2)
                             (:row "at most" :k :<= 4) (:term "at most" :k :k 1/2 1)))
               :backend (cassowary))))
      (ok (equal (symbol-name (variable-symbol fs "left edge" 3)) "left edge.3"))
      (ok (equal (symbol-name (variable-symbol fs :k 1/2)) "K.1/2"))
      (ok (equal (symbol-name (row-symbol fs "at most" :k)) "at most.K"))
      (ok (equal (variable-key fs (variable-symbol fs "left edge" 3)) '("left edge" 3)))
      (ok (equal (rows fs) '((("at most" :k) <= (((:k 1/2) . 1)) 4)))))))

(deftest a-variable-and-a-row-of-one-pair-differ
  (let* ((fs (make-fact-session
              (program-of '((:variable same pair) (:row same pair :>= 0)
                            (:term same pair same pair 1)))
              :backend (cassowary)))
         (variable (variable-symbol fs 'same 'pair))
         (row (row-symbol fs 'same 'pair)))
    (ok (equal (symbol-name variable) "SAME.PAIR"))
    (ok (equal (symbol-name row) "SAME.PAIR"))
    (ok (not (eq variable row)))
    (ok (equal (variable-key fs variable) '(same pair)))
    (ok (equal (row-key fs row) '(same pair)))
    (testing "a row's symbol is not a variable, a variable's not a row"
      (ok (null (variable-key fs row)))
      (ok (null (row-key fs variable))))))

(deftest pairs-that-print-alike-have-different-symbols
  (let* ((fs (make-fact-session
              (program-of '((:variable w a) (:variable w :a) (:variable "W" a)))
              :backend (cassowary)))
         (symbol (variable-symbol fs 'w 'a))
         (keyword (variable-symbol fs 'w :a))
         (string (variable-symbol fs "W" 'a)))
    (ok (equal (mapcar #'symbol-name (list symbol keyword string)) '("W.A" "W.A" "W.A")))
    (ok (not (eq symbol keyword)))
    (ok (not (eq symbol string)))
    (ok (not (eq keyword string)))
    (ok (equal (variable-key fs symbol) '(w a)))
    (ok (equal (variable-key fs keyword) '(w :a)))
    (ok (equal (variable-key fs string) '("W" a)))))

(deftest keys-are-the-inverses
  (let ((fs (make-fact-session (two-panels) :backend (cassowary))))
    (loop for (n k) in '((width editor) (width sidebar))
          do (ok (equal (variable-key fs (variable-symbol fs n k)) (list n k))))
    (loop for (f k) in '((fits window) (min-width editor) (min-width sidebar))
          do (ok (equal (row-key fs (row-symbol fs f k)) (list f k))))))

(deftest unknown-names-are-nil
  (let ((fs (make-fact-session (two-panels) :backend (cassowary))))
    (ok (null (variable-symbol fs 'width 'nobody)))
    (ok (null (variable-symbol fs 'editor 'width)))
    (ok (null (row-symbol fs 'max-width 'editor)))
    (ok (null (row-symbol fs 'width 'editor)))
    (ok (null (variable-key fs 'width)))
    (ok (null (variable-key fs (make-symbol "WIDTH.SIDEBAR"))))
    (ok (null (row-key fs (make-symbol "FITS.WINDOW"))))
    (testing "ROW-KEY of any other id"
      (ok (null (row-key fs 0)))
      (ok (null (row-key fs (list :upper (variable-symbol fs 'width 'editor)))))
      (ok (null (row-key fs (list :edit (variable-symbol fs 'width 'editor))))))))

(deftest each-fact-session-has-its-own-symbols
  (let* ((p (two-panels))
         (one (make-fact-session p :backend (cassowary)))
         (two (make-fact-session p :backend (cassowary))))
    (ok (not (eq (variable-symbol one 'width 'editor) (variable-symbol two 'width 'editor))))
    (ok (null (variable-key two (variable-symbol one 'width 'editor))))
    (ok (null (row-key two (row-symbol one 'fits 'window))))))

(deftest a-pair-keeps-its-symbol-through-removal-and-return
  (let* ((p (two-panels))
         (fs (make-fact-session p :backend (cassowary)))
         (variable (variable-symbol fs 'width 'sidebar))
         (row (row-symbol fs 'min-width 'sidebar))
         (kept (variable-symbol fs 'width 'editor)))
    (update-facts fs :retract '((panel sidebar)))
    (testing "gone: no symbol, no key"
      (ok (null (variable-symbol fs 'width 'sidebar)))
      (ok (null (row-symbol fs 'min-width 'sidebar)))
      (ok (null (variable-key fs variable)))
      (ok (null (row-key fs row)))
      (ok (eq kept (variable-symbol fs 'width 'editor))))
    (update-facts fs :assert '((panel sidebar)))
    (testing "back: the symbols it had"
      (ok (eq variable (variable-symbol fs 'width 'sidebar)))
      (ok (eq row (row-symbol fs 'min-width 'sidebar)))
      (ok (equal (variable-key fs variable) '(width sidebar)))
      (ok (equal (row-key fs row) '(min-width sidebar)))
      (ok (member variable
                  (mapcar #'stack-optimize:variable-name
                          (stack-optimize:problem-variables (fact-session-problem fs))))))))
