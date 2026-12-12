# E with LPO and a precedence that follows the Haskell program

## Set-up

`scripts/precedence.py PROBLEM.p` computes a symbol precedence from the
problem's own equations.  For each equation (or conditional equation) with
left-hand side `f(…)`, `f` calls every symbol in its right-hand side,
conditions and left-hand-side arguments.  The call graph is split into
strongly connected components (recursion, also through auxiliary case
functions and `app`), ordered so that callers come before callees.  Inside
a component, symbols are ordered by their first equation in the file.
Symbols without equations (constructors, closures, builders) come last, and
the property comes first.  Example, v7 `prop_UnionPost`:

```
prop_UnionPost > valid_Nat > union_Nat > union_Nat_case1 > union_Nat_case2 > keys > toList >
opOrElse > opAppend > all > opAnd > map > app > find_Nat > find_Nat_case1 > find_Nat_case2 >
ltNat > implies > fst > eqMaybe_Nat > eqNat > zero > true > suc > false > nothing > just >
pair > leaf > branch > nil > cons > fst_pa0 > lam1 > lam2
```

E commands, everything else unchanged (60 s, current `--guards aux`
encoding, bottom-up order):

| name | command |
|---|---|
| E `--auto` (baseline) | `eprover --auto --conjectures-are-questions --answers=1` (KBO, E's own precedence) |
| E LPO | … `--term-ordering=LPO4` (E's own precedence) |
| **E LPO + Haskell** | … `--term-ordering=LPO4 --precedence=<precedence.py>` |
| E `--auto-schedule` | `eprover --auto-schedule --conjectures-are-questions --answers=1` (for comparison) |

Results: `results/e_precedence/`, `scripts/e_precedence.py`.  All answers of
all configurations verified in GHC, and none of them answered a true
property.

## Results

Counterexamples found, of those that exist:

| suite | E `--auto` | E LPO | **E LPO + Haskell** | E `--auto-schedule` |
|---|---|---|---|---|
| Isabelle (40) | 37 | 37 | **40** | 39 |
| BST (92) | 56 | 60 | **38** | 69 |

**Isabelle.**  With the Haskell precedence, E finds all 40 counterexamples.
It is the only configuration of E to do so, and it matches Vampire.  It
gains `prop_append_cons`, `prop_pythagoras` and `prop_transpose_transpose`,
loses nothing, and is faster on 21 of the 37 properties found by both (slower
on 1).  E's own precedence with LPO gives no gain (37), so the improvement
comes from the precedence.

**BST.**  With the Haskell precedence, E finds 38, fewer than with any other
command.  It gains 3 pairs (v4 `prop_DeleteDelete`, v6 `prop_FindUnion`, v6
`prop_UnionPost`) and loses 21, mostly `insert`/`delete` properties of v2,
v3 and v5.

## Why BST gets worse: answer extraction

The answers come from `--conjectures-are-questions`, which turns the
conjecture's existential variables into an answer literal.  Without it, E
only proves that a counterexample exists and gives no witness.  Run that
way on the 92 BST pairs (`results/e_precedence/no_questions/`), E with LPO
and the Haskell precedence proves **66** of them, with a median of 0.02 s.
The proofs include all 38 pairs where it gave an answer.  For example,
v2 `prop_InsertModel` and v3 `prop_InsertDelete` are proved in 0.17 s and
0.22 s without questions, but run out of resources in 60 s with them.  Four
of the 66 have never been found by any prover configuration:
v1 `prop_InsertCompleteForDelete`, v6 `prop_InsertCompleteForUnion`,
v6 `prop_UnionModel`, v6 `prop_UnionUnionAssoc`.

So the precedence makes the computation easy for E, but with the answer
literal E's search goes elsewhere: in 61 of the 63 unsolved runs it stops
with `ResourceOut`.  The same happened with conditional guards
(`results/HTS_GUARDS.md`).  A proof without a witness is not a usable
counterexample, so this upper bound counts only as a diagnosis.
(The other E commands were not run without questions, so how much
answer extraction costs them is not known.)

## Assessment

* The Haskell-guided precedence is a clear win on the Isabelle suite and
  makes E's computations fast on the BST suite (66 proofs).
* Usable counterexamples on BST are limited by E's answer extraction, not
  by the precedence.  To exploit the precedence there we would need
  another way to get the witness, e.g. reading it from E's proof object.
  Alternatively, a prover whose answer extraction does not disturb the
  search could be given the same precedence, such as Vampire, which would
  need the feature added.
* A limitation of the precedence itself: recursion through an auxiliary
  case function (`union` → `union_case1` → … → `union`) puts them in one
  component, and no precedence can orient every equation of such a cycle.
  With `--guards conditional` those auxiliary functions disappear.
