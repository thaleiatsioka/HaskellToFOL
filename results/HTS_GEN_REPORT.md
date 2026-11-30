# hs2fol on "How to Specify It!", generator style

John Hughes, *How to Specify It! A Guide to Writing Properties of Pure Functions* (TFP 2019): a binary search tree implementation with 8 bugs, and properties of five kinds (invariants, postconditions, metamorphic, preservation of equivalence, model-based).  Code and properties from [rjmh/how-to-specify-it](https://github.com/rjmh/how-to-specify-it) (commit 4cb45ea), adapted in `benchmarks/hts/` (see the header of `Spec.hs`): keys and values are `Nat`, every tree argument has the precondition `valid t ==>`, and the equivalence properties take two trees with the precondition `toList t == toList t'`.  44 properties × 9 versions (correct + 8 bugs) = 396 problems.

Provers: E 3.5.12, Vampire 5.1.2, Twee; every run first with a 10 s limit, then every prover that gave no answer on a pair known to be falsifiable again with 60 s.  Answers count only if GHC verifies them.  QuickCheck: *basic* = type-directed generators (random tree shapes and keys; mostly invalid trees, discarded by the preconditions), *custom* = the paper's generators (trees built by insertion, the `Equivs` generator for equivalent pairs); 100 runs × 100 tests and 20 runs × 10,000 tests.

## Summary

A pair (version, property) counts as *falsifiable* if some method found a genuine counterexample (a prover answer verified in GHC, or a QuickCheck failure): 92 of the 396 pairs (none for the correct version).  12 pairs fail in the paper's measurements but have no counterexample here (see the end of the report).

| method | falsifiable pairs found (of 92) |
|---|---|
| E | 53 |
| vampire | 62 |
| twee | 46 |
| any prover | 66 |
| QuickCheck basic, 100 tests: in some run / >= 50% of runs / all runs | 87 / 52 / 22 |
| QuickCheck basic, 10000 tests: in some run / >= 50% of runs / all runs | 90 / 87 / 81 |
| QuickCheck custom, 100 tests: in some run / >= 50% of runs / all runs | 92 / 91 / 75 |
| QuickCheck custom, 10000 tests: in some run / >= 50% of runs / all runs | 92 / 92 / 92 |
| the paper's measurements (QuickCheck, up to 10^6 tests, paper's generator) | 88 |

Prover answers on pairs not known to be falsifiable (incl. all 44 for the correct version): 0.  Answers that did not verify: 0.

## Findings: generator style

In the generator style (`benchmarks/hts/SpecGen.hs`) every tree argument is
a list of key/value insertions, and the property builds the tree itself
with `mk = foldr (uncurry genInsert) Leaf`.  `genInsert` is a copy of the
correct `insert`, so this is the paper's generator with the correct
`insert`, the same trees QuickCheck's custom generator produced.  The
`valid t ==>` preconditions are gone.  The equivalence properties keep the
precondition `mk kvs =~= mk kvs'`, which is now an equation on lists.
Everything else is unchanged: the same 44 properties × 9 versions, provers,
limits (10 s, then 60 s for every falsifiable pair) and GHC verification.

**Soundness.**  All 161 prover answers verify in GHC.  No prover answered
any problem for the correct version, or any pair without a known
counterexample.

**Overall.**  Any prover: 66 of 92 falsifiable pairs (precondition style:
63).  Per prover: Vampire 62 (63), E 53 (56), Twee 46 (49).  Counting both
styles together, the provers find 71 of the 92 pairs.

**The union bugs become reachable.**  The two subtle `union` bugs went from
1 pair (bug 7) and 0 pairs (bug 8) to 4 and 2, and bug 6 from 9 to 11.
The counterexamples are tiny, for example `prop_UnionPost` on bug 7:
`mk [(0,1),(1,0)]` and `mk [(0,0)]`, key 0.  E finds this in 2.5 s; in the
precondition style no prover found it within 300 s.  In the precondition
style the prover must invent two trees *and* evaluate `valid` on each
(`keys`, `toList`, `all`, unary comparisons) before `union` runs at all.  In
the generator style a short list is unified into place and `genInsert`
builds a tree that is valid by construction.  The remaining `union`
properties for bugs 7 and 8 involve three or four trees, or the model
(`prop_UnionModel` with `sortL` / `unionByFst`).  They are still out of
reach, while QuickCheck with the paper's generator finds them in 5–70 tests.

**What gets lost.**  Five pairs found in precondition style are lost:
`prop_InsertModel` on bugs 1–3, `prop_DeleteModel` on bug 5, and
`prop_UnionValid` on bug 7.  Those answers were already slow (4–43 s) and
only some provers found them.  In generator style every tree costs an extra
`mk` computation, which pushes them past the limit.  Where both styles
succeed (142 prover/pair combinations), solving times are about the same
(median 0.26 s vs 0.24 s).

**What this means.**  How the input domain is encoded matters for the
provers in the same way the generator matters for QuickCheck.  A recursive
invariant as a precondition (`valid t ==>`) makes the prover search for
inputs that satisfy it.  A construction (`mk kvs`) produces such inputs by
evaluation.  For properties over several trees the construction wins
clearly.  For properties over a single small tree the difference is small
in either direction.  hs2fol could offer both encodings, or try both, since
they find different pairs (8 found only in generator style, 5 only in
precondition style).

## Generator style vs precondition style

Precondition style: `benchmarks/hts/Spec.hs` (`valid t ==>` on every tree), results in `results/hts`.  Generator style: `benchmarks/hts/SpecGen.hs` (trees built from insertion lists), results here.  Same provers, limits and falsifiable pairs.

| version | falsifiable | E (prec → gen) | vampire (prec → gen) | twee (prec → gen) | any prover (prec → gen) |
|---|---|---|---|---|---|
| v1 | 14 | 12 → 10 | 13 → 12 | 12 → 9 | 13 → 12 |
| v2 | 12 | 12 → 10 | 12 → 9 | 11 → 11 | 12 → 11 |
| v3 | 9 | 9 → 7 | 9 → 6 | 8 → 7 | 9 → 8 |
| v4 | 13 | 11 → 10 | 11 → 11 | 9 → 7 | 11 → 11 |
| v5 | 10 | 7 → 4 | 8 → 7 | 4 → 5 | 8 → 7 |
| v6 | 12 | 5 → 6 | 9 → 11 | 5 → 6 | 9 → 11 |
| v7 | 12 | 0 → 4 | 1 → 4 | 0 → 1 | 1 → 4 |
| v8 | 10 | 0 → 2 | 0 → 2 | 0 → 0 | 0 → 2 |
| total | 92 | 56 → 53 | 63 → 62 | 49 → 46 | 63 → 66 |

Found only in generator style (8): v6 `prop_InsertCompleteForUnion`, v6 `prop_UnionUnionAssoc`, v7 `prop_DeleteUnion`, v7 `prop_FindUnion`, v7 `prop_UnionDeleteDelete`, v7 `prop_UnionPost`, v8 `prop_FindUnion`, v8 `prop_UnionPost`.

Found only in precondition style (5): v1 `prop_InsertModel`, v2 `prop_InsertModel`, v3 `prop_InsertModel`, v5 `prop_DeleteModel`, v7 `prop_UnionValid`.

## Per bug

| version | bug | falsifiable | E | Vampire | Twee | any prover | QC basic 100 (≥50%) | QC custom 100 (≥50%) | paper |
|---|---|---|---|---|---|---|---|---|---|
| v0 | correct implementation | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| v1 | insert discards the existing tree | 14 | 10 | 12 | 9 | 12 | 13 | 14 | 10 |
| v2 | insert duplicates a key instead of replacing it | 12 | 10 | 9 | 11 | 11 | 8 | 12 | 12 |
| v3 | insert does not update the value of an existing key | 9 | 7 | 6 | 7 | 8 | 6 | 9 | 9 |
| v4 | delete drops the part of the tree above the deleted key | 13 | 10 | 11 | 7 | 11 | 9 | 13 | 13 |
| v5 | delete searches the wrong subtree (comparisons reversed) | 10 | 4 | 7 | 5 | 7 | 1 | 9 | 10 |
| v6 | union (also used by delete) joins trees ignoring the key order | 12 | 6 | 11 | 6 | 11 | 8 | 12 | 12 |
| v7 | union combines overlapping trees incorrectly | 12 | 4 | 4 | 1 | 4 | 7 | 12 | 12 |
| v8 | union swaps its arguments in one case (second tree's value can win) | 10 | 2 | 2 | 0 | 2 | 0 | 10 | 10 |

## Falsifiable pairs QuickCheck does not find reliably (custom generator, 100 tests, < 100% of runs)

| version | property | provers | QC basic 100 | QC custom 100 | QC basic 10k | QC custom 10k | paper MTTF |
|---|---|---|---|---|---|---|---|
| v2 | `prop_InsertPost` | E 0.0s, vampire 4.0s, twee 0.2s | 20% | 67% | 100% | 100% | 200 |
| v2 | `prop_InsertDelete` | E 1.1s, vampire 28.1s, twee 3.0s | 36% | 79% | 100% | 100% | 193 |
| v2 | `prop_DeleteInsert` | E 0.1s, vampire 0.1s, twee 0.7s | 33% | 88% | 100% | 100% | 189 |
| v2 | `prop_FindInsert` | E 0.0s, vampire 3.7s, twee 0.2s | 15% | 80% | 100% | 100% | 217 |
| v3 | `prop_InsertPost` | E 0.0s, vampire 1.7s, twee 0.2s | 20% | 67% | 100% | 100% | 199 |
| v3 | `prop_InsertInsert` | E 0.0s, vampire 0.1s, twee 0.1s | 95% | 87% | 100% | 100% | 35 |
| v3 | `prop_InsertDelete` | E 5.4s, vampire 28.3s | 21% | 74% | 100% | 100% | 215 |
| v3 | `prop_FindInsert` | E 0.0s, vampire 3.7s, twee 0.2s | 15% | 80% | 100% | 100% | 210 |
| v4 | `prop_DeleteDelete` | – | 1% | 95% | 60% | 100% | 93 |
| v5 | `prop_DeletePost` | E 0.1s, vampire 4.0s, twee 0.9s | 3% | 60% | 95% | 100% | 306 |
| v5 | `prop_DeleteInsert` | E 6.2s, vampire 28.1s, twee 1.0s | 54% | 97% | 100% | 100% | 37 |
| v5 | `prop_DeleteDelete` | vampire 3.6s, twee 34.3s | 9% | 41% | 100% | 100% | 696 |
| v5 | `prop_DeleteUnion` | vampire 20.1s | 30% | 93% | 100% | 100% | 44 |
| v5 | `prop_UnionDeleteDelete` | vampire 20.1s | 29% | 92% | 100% | 100% | 45 |
| v5 | `prop_FindDelete` | E 0.1s, vampire 4.0s, twee 0.8s | 4% | 62% | 100% | 100% | 300 |
| v5 | `prop_DeletePreservesEquiv` | – | 0% | 99% | 10% | 100% | 28 |
| v8 | `prop_UnionDeleteInsert` | – | 0% | 99% | 35% | 100% | 73 |

## Falsifiable pairs the provers miss

| version | property | QC basic 100 | QC custom 100 | paper MTTF |
|---|---|---|---|---|
| v1 | `prop_InsertCompleteForDelete` | 100% | 100% | never |
| v1 | `prop_InsertModel` | 100% | 100% | 3 |
| v2 | `prop_InsertModel` | 79% | 100% | 6 |
| v3 | `prop_InsertModel` | 68% | 100% | 7 |
| v4 | `prop_DeleteDelete` | 1% | 95% | 93 |
| v4 | `prop_DeletePreservesEquiv` | 0% | 100% | 10 |
| v5 | `prop_UnionDeleteInsert` | 22% | 100% | 11 |
| v5 | `prop_DeletePreservesEquiv` | 0% | 99% | 28 |
| v5 | `prop_DeleteModel` | 18% | 100% | 10 |
| v6 | `prop_UnionModel` | 98% | 100% | 4 |
| v7 | `prop_UnionValid` | 65% | 100% | 5 |
| v7 | `prop_InsertUnion` | 98% | 100% | 5 |
| v7 | `prop_UnionInsert` | 100% | 100% | 5 |
| v7 | `prop_UnionDeleteInsert` | 97% | 100% | 6 |
| v7 | `prop_UnionUnionAssoc` | 71% | 100% | 5 |
| v7 | `prop_UnionPreservesEquiv` | 0% (gave up 100%) | 100% | 6 |
| v7 | `prop_InsertCompleteForUnion` | 65% | 100% | 5 |
| v7 | `prop_UnionModel` | 65% | 100% | 5 |
| v8 | `prop_InsertUnion` | 23% | 100% | 13 |
| v8 | `prop_DeleteUnion` | 1% | 100% | 42 |
| v8 | `prop_UnionInsert` | 17% | 100% | 13 |
| v8 | `prop_UnionDeleteInsert` | 0% | 99% | 73 |
| v8 | `prop_UnionDeleteDelete` | 1% | 100% | 43 |
| v8 | `prop_UnionUnionAssoc` | 6% | 100% | 9 |
| v8 | `prop_UnionPreservesEquiv` | 0% (gave up 100%) | 100% | 9 |
| v8 | `prop_UnionModel` | 7% | 100% | 8 |

## Pairs that fail in the paper but not here

The paper's generators build trees with the variant's own `insert`.  Under bug 2 (duplicate keys) these trees are not valid BSTs, and properties of `delete`, `find` or `union` then fail on them; under bug 1 (insert discards the tree) the `Equivs` generator produces pairs of trees that are *not* equivalent.  Here every tree argument must be valid and the equivalence is a precondition, so these failures disappear (they are failures of the generator, not of the operation under test).

| version | property | paper MTTF | QC custom 10k |
|---|---|---|---|
| v1 | `prop_DeletePreservesEquiv` | 6 | 0% |
| v1 | `prop_UnionPreservesEquiv` | 4 | 0% |
| v1 | `prop_FindPreservesEquiv` | 29 | 0% |
| v2 | `prop_DeleteValid` | 7 | 0% |
| v2 | `prop_UnionValid` | 6 | 0% |
| v2 | `prop_DeletePost` | 1836 | 0% |
| v2 | `prop_FindPostAbsent` | 38 | 0% |
| v2 | `prop_DeleteUnion` | 183 | 0% |
| v2 | `prop_UnionDeleteDelete` | 197 | 0% |
| v2 | `prop_FindDelete` | 1904 | 0% |
| v2 | `prop_DeleteModel` | 37 | 0% |
| v2 | `prop_UnionModel` | 6 | 0% |

## All pairs

Cell: provers that found a verified counterexample (E, V, T), `/`, QuickCheck at 100 tests with basic (b) / custom (c) generators in ≥ 50% of runs; `p` = fails in the paper's measurements; `·` = no counterexample found by anything.

| property | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 |
|---|---|---|---|---|---|---|---|---|
| `prop_NilValid` | · | · | · | · | · | · | · | · |
| `prop_InsertValid` | · | EVT/bc p | · | · | · | · | · | · |
| `prop_DeleteValid` | · | · | · | · | · | · | · | · |
| `prop_UnionValid` | · | · | · | · | · | EVT/bc p | –/bc p | · |
| `prop_InsertPost` | EVT/bc p | EVT/c p | EVT/c p | · | · | · | · | · |
| `prop_DeletePost` | · | · | · | EVT/bc p | EVT/c p | · | · | · |
| `prop_FindPostPresent` | · | EVT/bc p | EVT/bc p | · | · | · | · | · |
| `prop_FindPostAbsent` | · | · | · | · | EVT/c p | · | · | · |
| `prop_InsertDeleteComplete` | EV/c | EVT/bc p | · | EVT/bc p | · | · | · | · |
| `prop_UnionPost` | · | · | · | · | · | V/c p | EV/c p | EV/c p |
| `prop_SizeInsert` | EVT/bc | · | · | · | · | · | · | · |
| `prop_InsertInsertWeak` | EVT/bc p | · | · | · | · | · | · | · |
| `prop_InsertInsert` | EVT/bc p | EVT/bc p | EVT/bc p | · | · | · | · | · |
| `prop_InsertDeleteWeak` | · | · | · | EVT/bc p | · | · | · | · |
| `prop_InsertDelete` | · | EVT/c p | EV/c p | EVT/bc p | · | · | · | · |
| `prop_InsertUnion` | EVT/bc p | ET/bc p | ET/bc p | · | · | EVT/bc p | –/bc p | –/c p |
| `prop_DeleteNil` | · | · | · | · | · | · | · | · |
| `prop_DeleteInsertWeak` | · | · | · | EVT/bc p | · | · | · | · |
| `prop_DeleteInsert` | EVT/bc p | EVT/c p | · | EVT/bc p | EVT/bc p | · | · | · |
| `prop_DeleteDelete` | · | · | · | –/c p | VT/– p | · | · | · |
| `prop_DeleteUnion` | · | · | · | EV/c p | V/c p | VT/c p | EVT/c p | –/c p |
| `prop_UnionInsert` | EVT/bc p | ET/bc p | ET/bc p | · | · | EVT/bc p | –/bc p | –/c p |
| `prop_UnionNil1` | · | · | · | · | · | · | · | · |
| `prop_UnionNil2` | · | · | · | · | · | · | · | · |
| `prop_UnionDeleteInsert` | EVT/bc p | VT/bc p | VT/bc p | V/bc p | –/c p | EV/bc p | –/bc p | –/c p |
| `prop_UnionDeleteDelete` | · | · | · | EV/c p | V/c p | VT/c p | EV/c p | –/c p |
| `prop_UnionUnionIdem` | · | · | · | · | · | EVT/bc p | · | · |
| `prop_UnionUnionAssoc` | · | · | · | · | · | V/bc p | –/bc p | –/c p |
| `prop_FindNil` | · | · | · | · | · | · | · | · |
| `prop_FindInsert` | EVT/bc p | EVT/c p | EVT/c p | · | · | · | · | · |
| `prop_FindDelete` | · | · | · | EVT/bc p | EVT/c p | · | · | · |
| `prop_FindUnion` | · | · | · | · | · | V/c p | EV/c p | EV/c p |
| `prop_InsertPreservesEquiv` | · | · | · | · | · | · | · | · |
| `prop_DeletePreservesEquiv` | · | · | · | –/c p | –/c p | · | · | · |
| `prop_UnionPreservesEquiv` | · | · | · | · | · | · | –/c p | –/c p |
| `prop_FindPreservesEquiv` | · | · | · | · | · | · | · | · |
| `prop_InsertComplete` | V/bc | · | · | · | · | · | · | · |
| `prop_InsertCompleteForDelete` | –/bc | · | · | · | · | · | · | · |
| `prop_InsertCompleteForUnion` | V/bc p | · | · | · | · | EV/bc p | –/bc p | · |
| `prop_NilModel` | · | · | · | · | · | · | · | · |
| `prop_InsertModel` | –/bc p | –/bc p | –/bc p | · | · | · | · | · |
| `prop_DeleteModel` | · | · | · | EV/bc p | –/c p | · | · | · |
| `prop_UnionModel` | · | · | · | · | · | –/bc p | –/bc p | –/c p |
| `prop_FindModel` | · | · | · | · | · | · | · | · |

## Example counterexamples (first verified prover answer per pair)

| version | property | counterexample |
|---|---|---|
| v1 | `prop_InsertPost` | `prop_InsertPost (1) (0) ([(0, 0)]) (0)` |
| v1 | `prop_InsertDeleteComplete` | `prop_InsertDeleteComplete (0) ([(0, 0), (1, 0)])` |
| v1 | `prop_SizeInsert` | `prop_SizeInsert (0) (0) ([(0, 0), (1, 0)])` |
| v1 | `prop_InsertInsertWeak` | `prop_InsertInsertWeak ((0, 0)) ((1, 0)) ([])` |
| v1 | `prop_InsertInsert` | `prop_InsertInsert ((0, 0)) ((1, 0)) ([])` |
| v1 | `prop_InsertUnion` | `prop_InsertUnion ((1, 0)) ([]) ([(0, 0)])` |
| v1 | `prop_DeleteInsert` | `prop_DeleteInsert (0) ((0, 0)) ([(1, 0)])` |
| v1 | `prop_UnionInsert` | `prop_UnionInsert ([]) ([(0, 0)]) ((1, 0))` |
| v1 | `prop_UnionDeleteInsert` | `prop_UnionDeleteInsert ([(1, 0)]) ([]) ((0, 0))` |
| v1 | `prop_FindInsert` | `prop_FindInsert (0) ((1, 0)) ([(0, 0)])` |
| v1 | `prop_InsertComplete` | `prop_InsertComplete ([(0, 0), (1, 0)])` |
| v1 | `prop_InsertCompleteForUnion` | `prop_InsertCompleteForUnion ([]) ([(0, 0), (1, 0)])` |
| v2 | `prop_InsertValid` | `prop_InsertValid (0) (0) ([(0, 0)])` |
| v2 | `prop_InsertPost` | `prop_InsertPost (0) (1) ([(0, 0)]) (0)` |
| v2 | `prop_FindPostPresent` | `prop_FindPostPresent (0) (1) ([(0, 0)])` |
| v2 | `prop_InsertDeleteComplete` | `prop_InsertDeleteComplete (0) ([(0, 0)])` |
| v2 | `prop_InsertInsert` | `prop_InsertInsert ((0, 0)) ((0, 0)) ([])` |
| v2 | `prop_InsertDelete` | `prop_InsertDelete ((0, 0)) (0) ([(0, 0), (0, 0), (0, 0)])` |
| v2 | `prop_InsertUnion` | `prop_InsertUnion ((0, 0)) ([]) ([(0, 0)])` |
| v2 | `prop_DeleteInsert` | `prop_DeleteInsert (0) ((0, 0)) ([(0, 0), (0, 0)])` |
| v2 | `prop_UnionInsert` | `prop_UnionInsert ([]) ([(0, 0)]) ((0, 0))` |
| v2 | `prop_UnionDeleteInsert` | `prop_UnionDeleteInsert ([(0, 1)]) ([(1, 0)]) ((0, 0))` |
| v2 | `prop_FindInsert` | `prop_FindInsert (0) ((0, 1)) ([(0, 0)])` |
| v3 | `prop_InsertPost` | `prop_InsertPost (0) (1) ([(0, 0)]) (0)` |
| v3 | `prop_FindPostPresent` | `prop_FindPostPresent (0) (1) ([(0, 0)])` |
| v3 | `prop_InsertInsert` | `prop_InsertInsert ((0, 1)) ((0, 0)) ([])` |
| v3 | `prop_InsertDelete` | `prop_InsertDelete ((0, 0)) (0) ([(0, 1)])` |
| v3 | `prop_InsertUnion` | `prop_InsertUnion ((0, 1)) ([]) ([(0, 0)])` |
| v3 | `prop_UnionInsert` | `prop_UnionInsert ([]) ([(0, 1)]) ((0, 0))` |
| v3 | `prop_UnionDeleteInsert` | `prop_UnionDeleteInsert ([(0, 1)]) ([]) ((0, 0))` |
| v3 | `prop_FindInsert` | `prop_FindInsert (0) ((0, 1)) ([(0, 0)])` |
| v4 | `prop_DeletePost` | `prop_DeletePost (1) ([(0, 0)]) (0)` |
| v4 | `prop_InsertDeleteComplete` | `prop_InsertDeleteComplete (0) ([(1, 0)])` |
| v4 | `prop_InsertDeleteWeak` | `prop_InsertDeleteWeak ((1, 0)) (0) ([])` |
| v4 | `prop_InsertDelete` | `prop_InsertDelete ((0, 0)) (1) ([])` |
| v4 | `prop_DeleteInsertWeak` | `prop_DeleteInsertWeak (0) ((1, 0)) ([])` |
| v4 | `prop_DeleteInsert` | `prop_DeleteInsert (0) ((1, 0)) ([])` |
| v4 | `prop_DeleteUnion` | `prop_DeleteUnion (1) ([(1, 0)]) ([(0, 0)])` |
| v4 | `prop_UnionDeleteInsert` | `prop_UnionDeleteInsert ([(0, 0)]) ([]) ((1, 0))` |
| v4 | `prop_UnionDeleteDelete` | `prop_UnionDeleteDelete ([(1, 0)]) ([(0, 0)]) (1)` |
| v4 | `prop_FindDelete` | `prop_FindDelete (0) (1) ([(0, 0)])` |
| v4 | `prop_DeleteModel` | `prop_DeleteModel (1) ([(0, 0)])` |
| v5 | `prop_DeletePost` | `prop_DeletePost (0) ([(0, 0), (1, 0)]) (0)` |
| v5 | `prop_FindPostAbsent` | `prop_FindPostAbsent (0) ([(0, 0), (1, 0)])` |
| v5 | `prop_DeleteInsert` | `prop_DeleteInsert (0) ((0, 0)) ([(1, 0)])` |
| v5 | `prop_DeleteDelete` | `prop_DeleteDelete (0) (2) ([(2, 0), (0, 0)])` |
| v5 | `prop_DeleteUnion` | `prop_DeleteUnion (1) ([(0, 0)]) ([(1, 0)])` |
| v5 | `prop_UnionDeleteDelete` | `prop_UnionDeleteDelete ([(0, 0)]) ([(1, 0)]) (1)` |
| v5 | `prop_FindDelete` | `prop_FindDelete (0) (0) ([(0, 0), (1, 0)])` |
| v6 | `prop_UnionValid` | `prop_UnionValid ([(0, 0)]) ([(0, 0)])` |
| v6 | `prop_UnionPost` | `prop_UnionPost ([(1, 0)]) ([(0, 0)]) (0)` |
| v6 | `prop_InsertUnion` | `prop_InsertUnion ((1, 0)) ([]) ([(0, 0)])` |
| v6 | `prop_DeleteUnion` | `prop_DeleteUnion (0) ([(0, 0)]) ([(0, 0)])` |
| v6 | `prop_UnionInsert` | `prop_UnionInsert ([]) ([(0, 0)]) ((1, 0))` |
| v6 | `prop_UnionDeleteInsert` | `prop_UnionDeleteInsert ([(1, 0)]) ([]) ((0, 0))` |
| v6 | `prop_UnionDeleteDelete` | `prop_UnionDeleteDelete ([(0, 0)]) ([(0, 0)]) (0)` |
| v6 | `prop_UnionUnionIdem` | `prop_UnionUnionIdem ([(0, 0)])` |
| v6 | `prop_UnionUnionAssoc` | `prop_UnionUnionAssoc ([(0, 0)]) ([(0, 0)]) ([(0, 0)])` |
| v6 | `prop_FindUnion` | `prop_FindUnion (0) ([(1, 0)]) ([(0, 0)])` |
| v6 | `prop_InsertCompleteForUnion` | `prop_InsertCompleteForUnion ([(1, 0)]) ([(0, 0)])` |
| v7 | `prop_UnionPost` | `prop_UnionPost ([(0, 1), (1, 0)]) ([(0, 0)]) (0)` |
| v7 | `prop_DeleteUnion` | `prop_DeleteUnion (0) ([(0, 0), (1, 0)]) ([(0, 0)])` |
| v7 | `prop_UnionDeleteDelete` | `prop_UnionDeleteDelete ([(0, 0), (1, 0)]) ([(0, 0)]) (0)` |
| v7 | `prop_FindUnion` | `prop_FindUnion (0) ([(0, 1), (1, 0)]) ([(0, 0)])` |
| v8 | `prop_UnionPost` | `prop_UnionPost ([(0, 1), (1, 0)]) ([(0, 0)]) (0)` |
| v8 | `prop_FindUnion` | `prop_FindUnion (0) ([(0, 1), (1, 0)]) ([(0, 0)])` |

