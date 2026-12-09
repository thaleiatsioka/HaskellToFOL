# Guards as conditions (`--guards conditional`)

## The two encodings

`--guards aux` (the current default) turns a guard, like any `case`/`if` on
something that is not a pattern variable, into an auxiliary function that
matches on the guard's value:

```
fof(union_Nat_7, axiom, ![…]: union_Nat(branch(Y, Y1, Y2, Y3), branch(Y4, Y5, Y6, Y7)) = union_Nat_case1(Y, Y4, Y1, Y2, Y3, Y7, Y5, Y6, eqNat(Y1, Y5))).
fof(union_Nat_3, axiom, ![…]: union_Nat_case1(Y, Y1, Y2, Y3, Y4, Y5, Y6, Y7, true) = branch(union_Nat(Y, Y1), Y2, Y3, union_Nat(Y4, Y5))).
…
```

`--guards conditional` keeps guards as conditions.  Each guarded
right-hand side becomes one conditional equation (a Horn clause) whose
conditions are the earlier guards being `false` and its own guard being
`true`.  The same applies to `if` on a non-variable condition:

```
fof(union_Nat_3, axiom, ![…]: (eqNat(Y1, Y5) = true => union_Nat(branch(Y, Y1, Y2, Y3), branch(Y4, Y5, Y6, Y7)) = branch(union_Nat(Y, Y4), Y1, Y2, union_Nat(Y3, Y7)))).
fof(union_Nat_4, axiom, ![…]: ((eqNat(Y1, Y5) = false & ltNat(Y1, Y5) = true) => union_Nat(…) = branch(Y, Y1, Y2, branch(union_Nat(Y3, Y4), Y5, Y6, Y7)))).
fof(union_Nat_5, axiom, ![…]: ((eqNat(Y1, Y5) = false & ltNat(Y1, Y5) = false) => union_Nat(…) = union_Nat(branch(Y4, Y5, Y6, Y7), branch(Y, Y1, Y2, Y3)))).
```

The conditions of the equations for one function are mutually exclusive
(each guard is either `true` or `false`), so the equations still do not
overlap.  A guard that is not exhaustive falls through to the next clause
exactly as before; a missing case gives no equation.  `case` on
non-Boolean expressions still uses auxiliary functions.  The mapping back
(`hs2fol cex`) evaluates the conditions in order before it applies such an
equation.  `--poly-eq` and `--logical-eq` do not support conditional
equations.

## BST suite: the 92 pairs that have a counterexample

`results/hts_guards/`, `scripts/hts_guards.py`.  For each pair and prover the
two encodings ran at the same time on separate cores, 60 s, prover commands
as always, bottom-up order.  Every answer was mapped back and checked in
GHC.  All answers from both encodings verified; there were no
ill-typed or wrong answers.

| prover | `aux` | `conditional` | gained | lost | median time, pairs solved by both |
|---|---|---|---|---|---|
| Vampire | 63 | 62 | 0 | 1 | 0.75 s → 0.81 s |
| Twee | 50 | **55** | 7 | 2 | 0.44 s → 0.23 s |
| E | 56 | **20** | 0 | 36 | 0.01 s → 0.02 s |
| **any prover** | 63 | **67** | 5 | 1 | |

* **Twee** gains 7 pairs.  Five of them were found by no prover before:
  v7/v8 `prop_InsertUnion`, v7/v8 `prop_UnionInsert` (union bugs) and v5
  `prop_UnionDeleteInsert`, in 7–13 s, e.g.
  `prop_InsertUnion ((0, 0)) (Branch Leaf (Suc undefined) undefined Leaf) (Branch Leaf 0 0 Leaf)`
  (v7).  It loses 2 pairs and is faster on the rest (14 faster, 4 slower).
* **Vampire** is unchanged in coverage (it loses v5 `prop_DeleteModel`,
  30.7 s with `aux`) and slightly slower (17 faster, 29 slower).
* **E** collapses from 56 to 20.  In all 72 failed runs E stops with
  `ResourceOut`.  This is an interaction with answer extraction, not with
  the problems themselves.  On v1 `prop_InsertPost` with conditional
  guards, `eprover --auto` proves the conjecture in 0.02 s.  The command
  used here (`--auto --conjectures-are-questions --answers=1`) runs out of
  resources.  `--auto-schedule --conjectures-are-questions --answers=1`
  returns an answer after 4.2 s.
* Over all three provers: 67 of 92 instead of 63 of 92 (+5, −1).

**Verdict.** The conditional encoding is not consistently better: it helps
Twee, is neutral for Vampire and, with the current E command, is much
worse for E.  It therefore stays an option and `--guards aux` remains the
default.
