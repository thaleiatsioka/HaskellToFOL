# hs2fol on the Isabelle Quickcheck examples

Benchmarks: `benchmarks/isabelle/Isabelle.hs` (Haskell versions of the lemmas of Isabelle2025 `HOL/Quickcheck_Examples/Quickcheck_Examples.thy`).  Provers: E 3.5.12, Vampire 5.1.2, Twee (git HEAD), 60 s wall-clock each.  A prover answer counts only if hs2fol maps it back to Haskell values and GHC confirms that the property evaluates to `False` (no exception, antecedent true).

QuickCheck 2.14.3: success rate = fraction of independent runs (different seeds) that report a genuine counterexample; 100 runs with the default budget of 100 tests, 20 runs with 10,000 tests (default `maxDiscardRatio` 10).  *basic* = type-directed generators, *custom* = property-aware generators (see `benchmarks/isabelle/QC.hs`).

## Summary

| | properties with a counterexample (40) | of which with `==>` (25) |
|---|---|---|
| E | 36 | 21 |
| vampire | 40 | 25 |
| twee | 39 | 24 |
| any prover | 40 | 25 |
| QuickCheck basic, 100 tests: found in >= 50% of runs (in all runs) | 34 (33) | 20 (19) |
| QuickCheck basic, 10000 tests: found in >= 50% of runs (in all runs) | 36 (34) | 21 (20) |
| QuickCheck custom, 100 tests: found in >= 50% of runs (in all runs) | 39 (37) | 24 (23) |
| QuickCheck custom, 10000 tests: found in >= 50% of runs (in all runs) | 40 (39) | 25 (24) |

Properties without a counterexample (9): number of prover answers = 0 (expected 0).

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

## Where the provers find a counterexample and QuickCheck does not (reliably)

| property | `==>` | provers | QC basic 100 | QC basic 10k | QC custom 100 | QC custom 10k |
|---|---|---|---|---|---|---|
| `prop_nth_sum` | yes | E, vampire, twee | 0% (exception 100%) | 0% (exception 100%) | 100% | 100% |
| `prop_append_cons` | yes | vampire, twee | 0% (gave up 100%) | 0% (gave up 100%) | 100% | 100% |
| `prop_sorted_transpose` | yes | E, vampire, twee | 100% | 100% | 88% (exception 12%) | 90% (exception 10%) |
| `prop_splice` |  | E, vampire, twee | 5% | 95% | 80% | 100% |
| `prop_pythagoras` | yes | vampire | 11% | 100% | 24% | 100% |
| `prop_eqopt3` | yes | E, vampire, twee | 88% (gave up 12%) | 95% (gave up 5%) | 100% | 100% |
| `prop_eqopt4` | yes | E, vampire, twee | 20% (gave up 80%) | 20% (gave up 80%) | 100% | 100% |
| `prop_eqopt6` | yes | E, vampire, twee | 16% (gave up 84%) | 20% (gave up 80%) | 100% | 100% |

## All properties

Prover columns: time to a verified counterexample, `–` = no answer within 60 s.

| property | expect | `==>` | E | Vampire | Twee | QC basic 100 | QC basic 10k | QC custom 100 | QC custom 10k |
|---|---|---|---|---|---|---|---|---|---|
| `prop_map_comp` | none |  | – | – | – | 0% | 0% | 0% | 0% |
| `prop_map_comp_wrong` | cex |  | **0.0s** | **0.1s** | **0.1s** | 100% | 100% | 100% | 100% |
| `prop_rev_app` | none |  | – | – | – | 0% | 0% | 0% | 0% |
| `prop_rev_app_wrong` | cex |  | **0.0s** | **0.1s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_rev_rev` | none |  | – | – | – | 0% | 0% | 0% | 0% |
| `prop_rev_id` | cex |  | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_app_append` | none |  | – | – | – | 0% | 0% | 0% | 0% |
| `prop_app_append_wrong` | cex |  | **0.0s** | **0.1s** | **0.1s** | 100% | 100% | 100% | 100% |
| `prop_occurs_del1` | cex |  | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_occurs_del1_nonempty` | cex | yes | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_occurs_del1_pos` | none | yes | – | – | – | 0% | 0% | 0% | 0% |
| `prop_occurs_replace` | cex |  | **0.0s** | **0.0s** | **0.1s** | 100% | 100% | 100% | 100% |
| `prop_occurs_replace_ok` | none | yes | – | – | – | 0% | 0% | 0% | 0% |
| `prop_plant_mirror` | cex |  | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_plant_branch` | cex |  | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_inorder_root` | cex |  | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_hd_last` | cex | yes | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_drop_takeWhile` | cex | yes | **0.0s** | **0.0s** | **0.1s** | 100% | 100% | 100% | 100% |
| `prop_transpose_transpose` | cex | yes | – | **0.3s** | **7.9s** | 100% | 100% | 100% | 100% |
| `prop_lcm_upt` | cex | yes | – | **0.1s** | **1.5s** | 100% | 100% | 100% | 100% |
| `prop_nth_sum` | cex | yes | **0.0s** | **0.1s** | **0.1s** | 0% (exception 100%) | 0% (exception 100%) | 100% | 100% |
| `prop_append_cons` | cex | yes | – | **0.3s** | **0.3s** | 0% (gave up 100%) | 0% (gave up 100%) | 100% | 100% |
| `prop_take_suc1` | cex | yes | **0.0s** | **0.2s** | **0.1s** | 100% | 100% | 100% | 100% |
| `prop_take_suc2` | cex | yes | **0.0s** | **0.0s** | **0.1s** | 100% | 100% | 100% | 100% |
| `prop_sorted_remdups` | cex | yes | **0.1s** | **0.5s** | **59.2s** | 100% | 100% | 100% | 100% |
| `prop_sorted_transpose` | cex | yes | **0.9s** | **0.6s** | **5.4s** | 100% | 100% | 88% (exception 12%) | 90% (exception 10%) |
| `prop_splice` | cex |  | **0.1s** | **0.3s** | **1.8s** | 5% | 95% | 80% | 100% |
| `prop_forall_nil` | cex | yes | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_forall_nil_cons` | cex | yes | **0.0s** | **0.0s** | **0.1s** | 100% | 100% | 100% | 100% |
| `prop_forall_exists` | cex |  | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_mset_plus` | cex |  | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_mset_minus` | cex |  | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_mset_plus_minus` | cex |  | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_pythagoras` | cex | yes | – | **17.5s** | – | 11% | 100% | 24% | 100% |
| `prop_dlist_remove` | cex | yes | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_dlist_insert` | cex | yes | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_record_point` | cex | yes | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_record_cpoint` | cex | yes | **0.0s** | **0.1s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_false` | cex |  | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_hd_nil_neq` | none | yes | – | – | – | 0% (exception 100%) | 0% (exception 100%) | 0% (exception 100%) | 0% (exception 100%) |
| `prop_hd_nil_eq` | none | yes | – | – | – | 0% (exception 100%) | 0% (exception 100%) | 0% (exception 100%) | 0% (exception 100%) |
| `prop_hd_nil_eq2` | none | yes | – | – | – | 0% (exception 100%) | 0% (exception 100%) | 0% (exception 100%) | 0% (exception 100%) |
| `prop_eqopt1` | cex | yes | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_eqopt2` | cex | yes | **0.0s** | **0.1s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_eqopt3` | cex | yes | **0.0s** | **0.0s** | **0.0s** | 88% (gave up 12%) | 95% (gave up 5%) | 100% | 100% |
| `prop_eqopt4` | cex | yes | **0.0s** | **0.1s** | **0.1s** | 20% (gave up 80%) | 20% (gave up 80%) | 100% | 100% |
| `prop_eqopt5` | cex | yes | **0.0s** | **0.0s** | **0.0s** | 100% | 100% | 100% | 100% |
| `prop_eqopt6` | cex | yes | **0.2s** | **0.1s** | **0.1s** | 16% (gave up 84%) | 20% (gave up 80%) | 100% | 100% |
| `prop_map_add` | cex | yes | **0.0s** | **0.0s** | **0.1s** | 100% | 100% | 100% | 100% |

## Sensitivity to the order of the axioms

Every falsifiable property was also run with its axioms in 3 random orders (conjecture last). Cells: number of the 4 orders (default + 3 shuffles) that gave a verified counterexample, and the range of solving times.  Only properties where some prover is not 4/4 are listed.

| property | E | Vampire | Twee |
|---|---|---|---|
| `prop_transpose_transpose` | 0/4 | 4/4 (0.2–0.3s) | 4/4 (6.6–7.9s) |
| `prop_lcm_upt` | 3/4 (54.0–58.6s) | 4/4 (0.1–0.2s) | 4/4 (1.1–1.5s) |
| `prop_append_cons` | 2/4 (11.4–14.9s) | 4/4 (0.2–0.3s) | 4/4 (0.2–0.3s) |
| `prop_pythagoras` | 0/4 | 2/4 (17.0–17.5s) | 0/4 |

Verified answers over all orders: E 149/160, vampire 158/160, twee 156/160; properties solved by some prover in at least one order: 40/40.

Answers that did not verify (any order): 0.

## Counterexamples found by the provers (as Haskell)

| property | Isabelle lemma | counterexample (first verified answer) |
|---|---|---|
| `prop_map_comp_wrong` | map g (map f xs) = map (f o g) xs | `prop_map_comp_wrong (Suc) (const 0) ([0])` |
| `prop_rev_app_wrong` | rev (xs @ ys) = rev xs @ rev ys | `prop_rev_app_wrong ([0]) ([1])` |
| `prop_rev_id` | rev xs = xs | `prop_rev_id ([0, 1])` |
| `prop_app_append_wrong` | app (fs @ gs) x = app fs (app gs x) | `prop_app_append_wrong ([Suc]) ([const 0]) (0)` |
| `prop_occurs_del1` | Suc (occurs a (del1 a xs)) = occurs a xs | `prop_occurs_del1 (0) ([])` |
| `prop_occurs_del1_nonempty` | xs ~= [] --> Suc (occurs a (del1 a xs)) = occurs a xs | `prop_occurs_del1_nonempty (1) ([0])` |
| `prop_occurs_replace` | occurs a xs = occurs b (replace a b xs) | `prop_occurs_replace (1) (0) ([0])` |
| `prop_plant_mirror` | plant (rev (leaves xt)) = mirror xt | `prop_plant_mirror (Leaf 0)` |
| `prop_plant_branch` | plant ((leaves xt) @ (leaves yt)) = Branch xt yt | `prop_plant_branch (Twig) (Twig)` |
| `prop_inorder_root` | hd (inOrder xt) = root xt | `prop_inorder_root (Node 1 (Tip 0) (Tip 0))` |
| `prop_hd_last` | [] ~= xs ==> hd xs = last (x # xs) | `prop_hd_last ([0, 1]) (0)` |
| `prop_drop_takeWhile` | assumes "!!i. [\| i < n; i < length xs \|] ==> P (xs ! i)" "n < length xs ==> ~ P (xs ! n)" shows "drop n xs = takeWhile P xs" | `prop_drop_takeWhile (const False) (0) ([0])` |
| `prop_transpose_transpose` | i < length (List.transpose (List.transpose xs)) ==> xs ! i = map (%xs. xs ! i) [ys<-xs. i < length ys] | `prop_transpose_transpose ([[], [0], []]) (0)` |
| `prop_lcm_upt` | i < n - m ==> f (lcm m i) = map f [m..<n] ! i | `prop_lcm_upt ((\hs2fol_x -> case hs2fol_x of { Zero -> 0; Suc v1 -> (\hs2fol_x -> case hs2fol_x of { Zero -> 1; Suc v1 -> (const 0) v1 }) v1 })) (0) (2) (1)` |
| `prop_nth_sum` | ns ! k < length ns ==> k <= sum_list ns | `prop_nth_sum ([0, 0]) (1)` |
| `prop_append_cons` | [\| ys = x # xs1; zs = xs1 @ xs \|] ==> ys @ zs = x # xs | `prop_append_cons ([0, 0]) (0) ([0]) ([0]) ([])` |
| `prop_take_suc1` | i < length xs ==> take (Suc i) xs = [] @ xs ! i # take i xs | `prop_take_suc1 (1) ([1, 0])` |
| `prop_take_suc2` | i < length xs ==> take (Suc i) xs = (xs ! i # xs) @ take i [] | `prop_take_suc2 (0) ([0])` |
| `prop_sorted_remdups` | [\| sorted (rev (map length xs)); i < length xs \|] ==> xs ! i = map (%ys. ys ! i) [ys<-remdups xs. i < length ys] | `prop_sorted_remdups ([[0, 0]]) (0)` |
| `prop_sorted_transpose` | [\| sorted (rev (map length xs)); i < length xs \|] ==> xs ! i = map (%ys. ys ! i) [ys<-List.transpose xs. length ys \<in> {..<i}] | `prop_sorted_transpose ([[0]]) (0)` |
| `prop_splice` | (ys = zs) = (xs @ ys = splice xs zs) | `prop_splice ([0, 1]) ([0]) ([0])` |
| `prop_forall_nil` | \<forall> xs ys. xs = [] --> xs = ys | `prop_forall_nil ([]) ([0])` |
| `prop_forall_nil_cons` | ys = [] --> (\<forall>xs. xs = [] --> xs = y # ys) | `prop_forall_nil_cons ([]) (0) ([])` |
| `prop_forall_exists` | \<forall>xs. (\<exists> ys. ys = []) --> xs = ys      (the inner \<exists> is True) | `prop_forall_exists ([]) ([0])` |
| `prop_mset_plus` | X + Y = Y + (Z :: 'a multiset) | `prop_mset_plus ([]) ([]) ([0])` |
| `prop_mset_minus` | X - Y = Y - (Z :: 'a multiset) | `prop_mset_minus ([0]) ([]) ([])` |
| `prop_mset_plus_minus` | N + M - N = (N::'a multiset) | `prop_mset_plus_minus ([]) ([0])` |
| `prop_pythagoras` | (x :: nat) > 0 ==> y > 0 ==> z > 0 ==> x * x + y * y \<noteq> z * z | `prop_pythagoras (3) (4) (5)` |
| `prop_dlist_remove` | Dlist.length (Dlist.remove x xs) = Dlist.length xs - 1 | `prop_dlist_remove (1) ([0])` |
| `prop_dlist_insert` | Dlist.length (Dlist.insert x xs) = Dlist.length xs + 1 | `prop_dlist_insert (0) ([0])` |
| `prop_record_point` | xpos r = xpos r' ==> r = r' | `prop_record_point (Point 0 0) (Point 0 1)` |
| `prop_record_cpoint` | xpos r = xpos r' ==> ypos r = ypos r' ==> (r :: cpoint) = r' | `prop_record_cpoint (CPoint 0 0 Red) (CPoint 0 0 Green)` |
| `prop_false` | lemma (in Truth) "False" | `prop_false` |
| `prop_eqopt1` | f x = y ==> y = (0 :: nat) | `prop_eqopt1 (Suc) (0) (1)` |
| `prop_eqopt2` | y = f x ==> y = (0 :: nat) | `prop_eqopt2 (Suc) (0) (1)` |
| `prop_eqopt3` | f y = zz # zzs ==> zz = (0 :: nat) \<and> zzs = [] | `prop_eqopt3 (const [1]) (0) (1) ([])` |
| `prop_eqopt4` | f y = x # x' # xs ==> x = (0 :: nat) \<and> x' = 0 \<and> xs = [] | `prop_eqopt4 (const [1, 0]) (0) (1) (0) ([])` |
| `prop_eqopt5` | x = f x \<Longrightarrow> x = (0 :: nat) | `prop_eqopt5 (id) (1)` |
| `prop_eqopt6` | f y = x # x # xs ==> x = (0 :: nat) \<and> xs = [] | `prop_eqopt6 (const [0, 0, 0]) (0) (0) ([0])` |
| `prop_map_add` | m1 k = Some v \<Longrightarrow> (m1 ++ m2) k = Some v | `prop_map_add ((\hs2fol_x -> case hs2fol_x of { Zero -> Nothing; Suc v1 -> Just v1 })) (Just) (1) (0)` |

