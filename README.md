# optimize-backend-cassowary

An [optimize-protocol](https://github.com/egao1980/optimize-protocol) backend for interactive use: the Cassowary method, an incremental simplex over exact rationals. A session keeps one tableau; adding and removing constraints and variables and suggesting values for edit variables change that tableau, and `update` goes on from where the last one stopped. Pure Lisp, no dependency besides optimize-protocol 0.13.0.

Version 0.2.0, built from the [optimize brief](https://github.com/egao1980/cl-stack/blob/main/docs/capabilities/optimize.md) (slice OP1).

```lisp
(asdf:load-system "optimize-backend-cassowary")
```

Loading the system sets `optimize-protocol:*optimize-backend*` to a `cassowary-backend` when it is NIL.

## What it does

```lisp
(make-instance 'cassowary-backend)
(backend-capabilities backend)          ; (:linear :exact :strengths :lex :sessions :ranges)
(cassowary-session-statistics session)  ; (:pivots n :rows n :columns n)
```

- **Strengths.** Required constraints, and soft ones at the problem's levels with weights. A level is never traded for a weaker one, whatever the weights: the objective row holds one coefficient per level and is compared lexicographically, never folded into one number.
- **Objectives**, single and `:lex`, after the levels. An unbounded one answers `:unbounded`.
- **Exact.** Rationals throughout: no floats, no tolerance.
- **Sessions.** Changes do not rebuild the tableau. After a suggested value changed, `update` makes dual simplex steps; after a row was added, primal steps. An `update` with nothing changed makes no pivot.
- **Infeasible is a status.** Required constraints that cannot hold together answer `:infeasible` at `update`; the values of the last layout that worked stay. The session keeps working and answers `:optimal` again once a change removes the conflict, whichever side of it goes. `session-infeasible-core` names the constraints in the way.
- **Budget.** A step is a pivot. Every `update` and every one-shot `solve` takes at least one. When the budget runs out the answer is `:budget` (or the handler of `optimize-budget-exceeded` allows more with `store-value`); the session stays usable and the next `update` goes on.
- **Ranges** (0.2.0). `optimize-protocol:solve-range` answers with the range of one right-hand side in which every pivot stays the same, and how each value moves in it. The right-hand side is followed through the tableau as a second constant per row, and each comparison that decides a pivot narrows the range. So the answers in the range are the ones `solve` gives, exactly, also where several are optimal.
- **One-shot.** `solve` is a session used once. No duals and no certificates in 0.1.0; `infeasible-core` works through the protocol's default method.

It does not do integer variables.

## A session: a row of panels and a dragged divider

Three panels fill a window of 900. Each is at least 100 wide (required), and neighbours should be equally wide (`:medium`). The divider before the third panel is dragged: an edit variable, `:strong` by default, so it beats the equal widths and loses to the required minimum.

```lisp
(defpackage #:readme-example
  (:use #:cl #:optimize-protocol #:optimize-backend-cassowary))
(in-package #:readme-example)

(defparameter *row*
  (make-problem
   :variables '(left-0 width-0 left-1 width-1 left-2 width-2)
   :constraints
   '((:constraint origin (= left-0 0))
     (:constraint chain-1 (= left-1 (+ left-0 width-0)))
     (:constraint chain-2 (= left-2 (+ left-1 width-1)))
     (:constraint fits (= (+ left-2 width-2) 900))
     (:constraint min-0 (>= width-0 100))
     (:constraint min-1 (>= width-1 100))
     (:constraint min-2 (>= width-2 100))
     (:constraint equal-1 (= width-0 width-1) :strength :medium)
     (:constraint equal-2 (= width-1 width-2) :strength :medium))))

(defparameter *session*
  (make-session *row* :backend (make-instance 'cassowary-backend)))

(update *session*)
;; => ((LEFT-0 NIL 0) (WIDTH-0 NIL 300) (LEFT-1 NIL 300) (WIDTH-1 NIL 300)
;;     (LEFT-2 NIL 600) (WIDTH-2 NIL 300)),
;;    :OPTIMAL
(cassowary-session-statistics *session*)
;; => (:PIVOTS 9 :ROWS 9 :COLUMNS 24)

;; Drag the divider to 500: the delta lists what moved.
(add-edit-variable *session* 'left-2)
(suggest-value *session* 'left-2 500)
(update *session*)
;; => ((WIDTH-0 300 250) (LEFT-1 300 250) (WIDTH-1 300 250) (LEFT-2 600 500)
;;     (WIDTH-2 300 400)),
;;    :OPTIMAL

;; Drag it too far: the third panel keeps its minimum, the divider stops at 800.
(suggest-value *session* 'left-2 850)
(update *session*)
;; => ((WIDTH-0 250 400) (LEFT-1 250 400) (WIDTH-1 250 400) (LEFT-2 500 800)
;;     (WIDTH-2 400 100)),
;;    :OPTIMAL
(cassowary-session-statistics *session*)
;; => (:PIVOTS 14 :ROWS 10 :COLUMNS 26)

;; The window shrinks to 250: three panels of at least 100 do not fit.
(remove-constraint *session* 'fits)
(add-constraint *session* '(:constraint fits (= (+ left-2 width-2) 250)))
(update *session*)
;; => NIL, :INFEASIBLE
(session-infeasible-core *session*)
;; => (ORIGIN CHAIN-1 CHAIN-2 MIN-0 MIN-1 MIN-2 FITS), T
(session-values *session*)                ; the last layout that worked
;; => ((LEFT-0 . 0) (WIDTH-0 . 400) (LEFT-1 . 400) (WIDTH-1 . 400)
;;     (LEFT-2 . 800) (WIDTH-2 . 100))

;; Let the middle panel go below its minimum: the session answers again.
(remove-constraint *session* 'min-1)
(update *session*)
;; => ((WIDTH-0 400 100) (LEFT-1 400 100) (WIDTH-1 400 50) (LEFT-2 800 150)),
;;    :OPTIMAL
(cassowary-session-statistics *session*)
;; => (:PIVOTS 20 :ROWS 9 :COLUMNS 24)
```

## Statistics

`(cassowary-session-statistics session)` answers `(:pivots n :rows n :columns n)` for a session of this backend:

- `:pivots`: the pivots made since the session was made. It never goes down, and it does not move in an `update` that had nothing to do.
- `:rows`: the rows of the tableau as it stands, one per constraint, bound and suggested value of the session.
- `:columns`: its columns: one per variable and two per row (a slack and an error, or the two errors of an equality).

Two sessions made the same way make the same pivots.

## How it works

Every constraint, required or soft, enters the tableau with two columns of its own, which stand in it with opposite signs. One of them can always be the row's basic variable, so no constraint is ever refused and adding one never pivots. The errors of required constraints cost 1 at an internal level that comes before every level of the problem: the required constraints cannot hold exactly when that level is positive at its optimum. Removing a constraint whose columns are both nonbasic frees its marker; the next `update` takes it out of the tableau with one pivot. Choices among columns and rows are by Bland's rule, level by level, on a numbering by order of creation, so the method ends on degenerate problems. A pivot goes column by column and touches only the terms that change; the candidates for the next step wait in a heap. A chain of N things, each placed after the one before, takes about 6.5 N pivots and leaves about N² terms in the tableau, so its time still grows faster than N. The source, `src/tableau.lisp`, says the rest.

## Speed

First solve of a ui-layout column of N siblings, SBCL 2.6.11 on Windows, medians of 7 alternating runs on a busy machine:

| N | pivots | 0.1.1 | 0.1.2 |
|---|---|---|---|
| 10 | 69 | 0.83 ms | 0.18 ms |
| 30 | 199 | 5.9 ms | 0.84 ms |
| 100 | 654 | 63 ms | 6.2 ms |
| 200 | 1304 | 284 ms | 23 ms |
| 400 | 2604 | 1090 ms | 250 ms (170 to 320) |

0.1.2 makes the pivots of 0.1.1, one for one, so every answer is the same one, also where several are optimal. So does 0.2.0.

## Tests

```lisp
(asdf:test-system "optimize-backend-cassowary")
```

runs the backend's own tests (one-shot answers, sessions, layout sessions, generated session scripts compared with re-solving sessions on `optimize-backend-simplex`, chains whose pivots and values were recorded with 0.1.1) and the conformance suite of optimize-protocol on a `cassowary-backend`.

It also runs `optimize-backend-cassowary/logic/tests`, the tests of [`optimize-protocol/logic`](https://github.com/egao1980/optimize-protocol) (problems from facts), on this backend, `optimize-backend-simplex` and `logic-backend-datalog`. They live here because this repo stands above all of those.

MIT.
