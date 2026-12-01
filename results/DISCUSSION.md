## Findings

**Soundness and well-typedness.**  These results use the untyped encoding
(the default).  A prover answer may be ill typed: for example, for
`f :: Nat -> [Nat]` a prover may answer with the closure `(1 :)` and pass a
list as the `Nat` argument.  hs2fol therefore does not translate answers
literally.  It evaluates the property lazily on the answer and records which
parts are inspected.  Parts that are never inspected become `undefined`;
inspected parts keep their values; function arguments are rebuilt from
their observed calls (e.g. `f = \_ -> [1]`).  The rebuilt counterexample,
and a total version with `undefined` replaced by default values, are both
checked in GHC.  All 464 prover answers (507 runs: default order plus 3
shuffled orders for each falsifiable property) give a well-typed
counterexample that GHC verifies.  372 of them contain `undefined`, i.e.
parts of the input that do not matter.  None is ill typed, and the provers
gave no answer for any of the 9 true properties.  An earlier version used
typed function codes instead (`--typed-functions`, results in
`results/isabelle_typed`).  The untyped encoding finds every pair the typed
one found, plus `prop_lcm_upt` for E in the default order.

**Coverage.**  In the default (bottom-up) axiom order the provers find
all 40 falsifiable properties: Vampire 40, Twee 39, E 36.  Most answers
take well under a second.  The hard case is `prop_pythagoras`
(`x > 0 ==> y > 0 ==> z > 0 ==> x*x + y*y /= z*z`): the smallest
counterexample (3, 4, 5) needs 25 in unary, and only Vampire finds it (17 s).
Random testing does better here (QuickCheck with 10,000 tests always
finds it).  Other answers close to the 60 s limit: E on `prop_lcm_upt`
(54–59 s when it succeeds; 74 s in the default order with a longer limit)
and Twee on `prop_sorted_remdups` (59 s).

**Sensitivity to axiom order.**  The order of the axioms in the input is
logically irrelevant, but it changes the provers' search.  hs2fol emits the
definitions **bottom-up**: every function after the functions it calls,
the property's definition last, just before the conjecture.  This is the
layout of a hand-written version of `prop_pythagoras` that Vampire
solved while hs2fol's earlier order (reverse order of discovery, which put
`timesNat` before `plusNat`) did not.  For `prop_pythagoras` all 8
bottom-up orders tried were solved by Vampire in about 17 s; random orders
(which interleave equations of different functions) were solved in roughly
two thirds of the cases.  Over the whole suite, bottom-up compared with the
earlier order gains `prop_pythagoras` for Vampire and loses `prop_lcm_upt`
for E (which was already at 47–53 s), and changes nothing else.

Each falsifiable property was also run in 3 random orders.  For 36 of the
40 properties every prover succeeds in all four orders.  The exceptions are
`prop_pythagoras` (Vampire 2/4, E and Twee 0/4), `prop_lcm_upt` for E
(3/4), `prop_append_cons` for E (2/4) and `prop_transpose_transpose` for E
(0/4).  Results near the time limit therefore depend on arbitrary choices
in the output, and a single run per problem understates what the provers
can do.

**Benchmark fidelity.**  Isabelle assumptions written
`[| A; B |] ==> C` or `A ==> B ==> C` are now translated as nested
`A ==> B ==> C` (six properties had been written with `A && B ==> C`).
The two forms are equivalent, and QuickCheck's results are identical for
both.

**QuickCheck, basic generators.**  The Isabelle examples are designed for
Isabelle's testers, and most have small counterexamples whose antecedents
(`xs /= []`, `i < length xs`) random data satisfies often.  So plain
QuickCheck already finds 33 of the 40 in every run.  It fails on
exactly the properties whose antecedent is an *equation*:

| property | antecedent | QuickCheck basic (100 / 10,000 tests) | provers |
|---|---|---|---|
| `prop_append_cons` | `ys == x : xs1 ==> zs == xs1 ++ xs ==>` | gives up in every run (1,000 / 100,000 discards) | Vampire, Twee 0.3 s; E 11–15 s in 2 of 4 orders |
| `prop_eqopt4` | `f y == x : x' : xs` | 80% give up, 20% found | all three, ≤ 0.1 s |
| `prop_eqopt6` | `f y == x : x : xs` | 84% / 80% give up | all three, ≤ 0.1 s |
| `prop_eqopt3` | `f y == zz : zzs` | 12% / 5% give up | all three, 0.0 s |
| `prop_nth_sum` | `ns !! k < length ns` | never: the antecedent itself throws *index too large* for random `k` (QuickCheck reports this exception as the "failure") | all three, ≤ 0.1 s |

It also has trouble with `prop_splice` (found in 5% of runs with 100 tests),
which has no antecedent but needs `ys == zs` with `xs` non-empty.  For the
provers an equational antecedent is no obstacle: the counterexample comes
from unification (`ys := cons(X, Xs1)`) rather than from guessing.

**QuickCheck, custom generators.**  Generators that build inputs satisfying the antecedent
(e.g. choose `x, xs1, xs` and *construct* `ys = x : xs1`,
`zs = xs1 ++ xs`; choose `k < length ns`) close the gap.  With 10,000
tests they find all 40 in ≥ 90% of runs; with 100 tests all but
`prop_pythagoras` (24%) in ≥ 80% of runs.  That takes property-specific
engineering, though: about 190 lines in `QC.hs`, one generator per
property.  hs2fol needs none.

**Partial functions.**  For the three `xs == [] ==> ... head xs ...`
properties, which have no counterexample in Haskell (or in Isabelle), QuickCheck
reports a failure in every run, but the failure is the `head []` exception.
hs2fol has no equation for `head []`, so no prover answers.  Twee even
saturates on two of them (`CounterSatisfiable`), i.e. proves that no
counterexample is derivable.

**Next steps suggested by this run.**  The Isabelle set is easy for random
testing.  Properties with harder antecedents should separate the approaches
more: sorted/ordered inputs, BST invariants as in "How to Specify It!",
equalities between results of functions.  Unary arithmetic is the clear
weak spot of the encoding (cf. `prop_pythagoras`).
