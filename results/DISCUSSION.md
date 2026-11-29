## Findings

**Soundness.**  All 463 prover answers (507 runs: default order plus 3
shuffled orders for each falsifiable property) map back to Haskell values
on which GHC evaluates the property to `False`; the provers gave no answer
for any of the 9 true properties.  An earlier version of the translation used
untyped function builders (`fn_const`, `fn_id`, `fn_case_Nat` applied via
the generic `app`).  With those, E, Vampire and Twee answered
`prop_eqopt3/4/6` with a *wrongly typed* function, e.g. `f = (1 :)` and
`y = []` for `f :: Nat -> [Nat]`, `y :: Nat`, which GHC rejected.  The
untyped encoding lets a function-typed variable be instantiated with any
closure.  Function arguments are now passed as typed codes
(`fn_Nat_List_Nat(C)` with builders interpreted by `eval_Nat_List_Nat`;
see README), and these answers became correct (`f = const [1]`).  For
first-order arguments no such problem can arise: ill-typed parts of an
answer are never inspected by the (typed) pattern matching, and the
back-mapper replaces them.

**Coverage.**  In the default axiom order the provers find 39 of the 40
falsifiable properties: Vampire 39, Twee 39, E 37.  Most answers take well
under a second; the slowest are `prop_lcm_upt` (unary `lcm`) and
`prop_sorted_remdups`.  Across all four orders tried (see below) every one of the
40 is found by some prover.  The hard case is `prop_pythagoras`
(`x > 0 ==> y > 0 ==> z > 0 ==> x*x + y*y /= z*z`): the smallest
counterexample (3, 4, 5) needs 25 in unary, and only Vampire finds it, in
17 s, in just one of the four orders.  Random testing does better here
(QuickCheck with 10,000 tests always finds it).

**Sensitivity to axiom order.**  The order of the axioms in the input is
logically irrelevant, but it changes the provers' search.  Each falsifiable property was
run in the default order and in 3 random orders.  For 37 of the 40
properties every prover succeeds in all four orders.  The exceptions are
`prop_pythagoras` (Vampire 1/4, E and Twee 0/4), `prop_append_cons` for E
(2/4, 13–14 s when it succeeds) and `prop_transpose_transpose` for E (0/4).
On `prop_pythagoras` alone, Vampire solved 7 of 10 further random orders,
always in about 17 s.  Results near the time limit therefore depend on
arbitrary choices in the output, and a single run per problem understates
what the provers can do.  hs2fol now emits the function builders first, then
the definitions in reverse order of discovery (callees tend to come before
callers), and the property's definition last, just before the conjecture.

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
| `prop_append_cons` | `ys == x : xs1 ==> zs == xs1 ++ xs ==>` | gives up in every run (1,000 / 100,000 discards) | Vampire, Twee 0.2 s; E 13 s in 2 of 4 orders |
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
