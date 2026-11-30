# hs2fol on the "How to Specify It!" benchmarks

John Hughes, *How to Specify It! A Guide to Writing Properties of Pure Functions* (TFP 2019): a binary search tree implementation with 8 bugs, and properties of five kinds (invariants, postconditions, metamorphic, preservation of equivalence, model-based).  Code and properties from [rjmh/how-to-specify-it](https://github.com/rjmh/how-to-specify-it) (commit 4cb45ea), adapted in `benchmarks/hts/` (see the header of `Spec.hs`): keys and values are `Nat`, every tree argument has the precondition `valid t ==>`, and the equivalence properties take two trees with the precondition `toList t == toList t'`.  44 properties × 9 versions (correct + 8 bugs) = 396 problems.

Provers: E 3.5.12, Vampire 5.1.2, Twee; every run first with a 10 s limit, then every prover that gave no answer on a pair known to be falsifiable again with 60 s.  Answers count only if GHC verifies them.  QuickCheck: *basic* = type-directed generators (random tree shapes and keys; mostly invalid trees, discarded by the preconditions), *custom* = the paper's generators (trees built by insertion, the `Equivs` generator for equivalent pairs); 100 runs × 100 tests and 20 runs × 10,000 tests.

## Summary

A pair (version, property) counts as *falsifiable* if some method found a genuine counterexample (a prover answer verified in GHC, or a QuickCheck failure): 92 of the 396 pairs (none for the correct version).  12 pairs fail in the paper's measurements but have no counterexample here (see the end of the report).

| method | falsifiable pairs found (of 92) |
|---|---|
| E | 56 |
| vampire | 63 |
| twee | 49 |
| any prover | 63 |
| QuickCheck basic, 100 tests: in some run / >= 50% of runs / all runs | 87 / 52 / 22 |
| QuickCheck basic, 10000 tests: in some run / >= 50% of runs / all runs | 90 / 87 / 81 |
| QuickCheck custom, 100 tests: in some run / >= 50% of runs / all runs | 92 / 91 / 75 |
| QuickCheck custom, 10000 tests: in some run / >= 50% of runs / all runs | 92 / 92 / 92 |
| the paper's measurements (QuickCheck, up to 10^6 tests, paper's generator) | 88 |

Prover answers on pairs not known to be falsifiable (incl. all 44 for the correct version): 0.  Answers that did not verify: 0.

## Findings

**Soundness.**  All 168 prover answers (1,188 problem/prover runs) map back
to Haskell values on which GHC evaluates the property to `False`, with all
preconditions true.  No prover answered any of the 44 problems for the
correct implementation, or any other pair without a known counterexample.

**Coverage.**  92 of the 396 pairs have a counterexample.  The provers find
63 of them: Vampire 63, E 56, Twee 49.  Most answers are fast (median 0.5 s,
101 of 168 under a second).  QuickCheck with the paper's generators finds all
92, 91 of them in at least half of the runs with only 100 tests.  QuickCheck
with type-directed generators finds 52 in at least half of the runs at 100
tests, and 87 at 10,000 tests.

**Where the provers win.**  The provers are much faster than QuickCheck on
bugs that only show for a particular *coincidence of keys*: a key that is
already present (bugs 2 and 3: `insert` duplicates the key or keeps the
old value), or a key on a particular side of the root (bug 5: `delete`
searches the wrong subtree).  Examples: `prop_InsertPost`,
`prop_FindInsert`, `prop_InsertDelete` and `prop_DeletePost` on bugs 2, 3
and 5.  Every prover solves these in 0.0–5 s.  The paper measured a mean of
about 200–300 tests to failure for them.  Here, with 100 tests, QuickCheck
finds them in only 60–88% of runs with the paper's generator, and in 3–36%
with basic generators.  The prover gets the coincidence from unification:
it simply sets `k' := k`.

**Where the provers lose.**  The provers find nothing for the two subtle
`union` bugs (7 and 8: 1 of 22 pairs), only 9 of 12 for bug 6, and none of
the *preservation of equivalence* properties of the `delete` bugs.  The
counterexamples there need two (or four) **valid** BSTs with interleaved keys.
Each tree the prover proposes must pass `valid t ==>`, and `valid` is a
computation over the whole tree (`keys`, `toList`, `all`, unary
comparisons).  After that, `union`'s recursion through `below`/`above` has to run on
it.  More time does not help: Vampire still times out on `prop_UnionPost`
for bugs 7 and 8 after 300 s.  The paper's generator produces valid trees
for free, so for QuickCheck these bugs are easy (mean 5–70 tests).

This is the opposite of the Isabelle suite.  There, the hard preconditions
for QuickCheck were *equations* (`ys == x : xs1`), which the provers solve by
unification.  Here the precondition is a *recursive predicate* over the
input (`valid t`), which random construction satisfies cheaply once the
generator is right, but which the provers can only satisfy by search.

**A pilot: the generator as part of the property.**  If a property takes a
list of insertions instead of a tree (`t = foldr (uncurry insert) nil kvs`,
exactly the paper's generator), no `valid` precondition is needed.  On
`prop_FindUnion` for bug 7, which no prover solved in the precondition
style, Twee then finds `k = 0`, `kvs = [(0,1),(1,0)]`, `kvs' = [(0,0)]` in
19 s, and GHC verifies it.  Vampire and E still time out, and bug 8 is still
not found.  This is a single problem, but it suggests that encoding generators
instead of invariants may matter more for the provers than for QuickCheck.

**The paper's own measurements.**  12 pairs fail in the paper but have no
counterexample here.  The paper's generators insert with the variant's own
`insert`: under bug 2 they produce invalid trees, and under bug 1 their
`Equivs` pairs are not equivalent, so properties of correct operations fail
on them.  With explicit preconditions these are not failures.  Conversely,
4 pairs for bug 1 fail here but not in the paper (e.g. `prop_SizeInsert`):
under bug 1 the paper's generator only ever produced trees with at most one
node.

**A translation bug found by this suite.**  Haskell binders like `_k`
became TPTP variables `_k`.  E and Vampire accept these, but TPTP (and Twee)
require variables to start with an upper-case letter, so Twee rejected every
file.  hs2fol now strips leading underscores (`_k` becomes `K`), and Twee was
rerun on the whole suite.  The Isabelle problems contain no such names and are
unaffected.  The E and Vampire runs used the earlier files, which differ only
in these variable names.

## Per bug

| version | bug | falsifiable | E | Vampire | Twee | any prover | QC basic 100 (≥50%) | QC custom 100 (≥50%) | paper |
|---|---|---|---|---|---|---|---|---|---|
| v0 | correct implementation | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| v1 | insert discards the existing tree | 14 | 12 | 13 | 12 | 13 | 13 | 14 | 10 |
| v2 | insert duplicates a key instead of replacing it | 12 | 12 | 12 | 11 | 12 | 8 | 12 | 12 |
| v3 | insert does not update the value of an existing key | 9 | 9 | 9 | 8 | 9 | 6 | 9 | 9 |
| v4 | delete drops the part of the tree above the deleted key | 13 | 11 | 11 | 9 | 11 | 9 | 13 | 13 |
| v5 | delete searches the wrong subtree (comparisons reversed) | 10 | 7 | 8 | 4 | 8 | 1 | 9 | 10 |
| v6 | union (also used by delete) joins trees ignoring the key order | 12 | 5 | 9 | 5 | 9 | 8 | 12 | 12 |
| v7 | union combines overlapping trees incorrectly | 12 | 0 | 1 | 0 | 1 | 7 | 12 | 12 |
| v8 | union swaps its arguments in one case (second tree's value can win) | 10 | 0 | 0 | 0 | 0 | 0 | 10 | 10 |

## Falsifiable pairs QuickCheck does not find reliably (custom generator, 100 tests, < 100% of runs)

| version | property | provers | QC basic 100 | QC custom 100 | QC basic 10k | QC custom 10k | paper MTTF |
|---|---|---|---|---|---|---|---|
| v2 | `prop_InsertPost` | E 0.0s, vampire 0.0s, twee 0.0s | 20% | 67% | 100% | 100% | 200 |
| v2 | `prop_InsertDelete` | E 0.7s, vampire 2.0s, twee 20.1s | 36% | 79% | 100% | 100% | 193 |
| v2 | `prop_DeleteInsert` | E 0.0s, vampire 0.2s, twee 0.1s | 33% | 88% | 100% | 100% | 189 |
| v2 | `prop_FindInsert` | E 0.0s, vampire 1.2s, twee 0.1s | 15% | 80% | 100% | 100% | 217 |
| v3 | `prop_InsertPost` | E 0.0s, vampire 0.0s, twee 0.1s | 20% | 67% | 100% | 100% | 199 |
| v3 | `prop_InsertInsert` | E 0.0s, vampire 0.1s, twee 0.1s | 95% | 87% | 100% | 100% | 35 |
| v3 | `prop_InsertDelete` | E 0.9s, vampire 1.9s, twee 0.6s | 21% | 74% | 100% | 100% | 215 |
| v3 | `prop_FindInsert` | E 0.0s, vampire 0.1s, twee 0.1s | 15% | 80% | 100% | 100% | 210 |
| v4 | `prop_DeleteDelete` | – | 1% | 95% | 60% | 100% | 93 |
| v5 | `prop_DeletePost` | E 4.0s, vampire 10.5s, twee 0.9s | 3% | 60% | 95% | 100% | 306 |
| v5 | `prop_DeleteInsert` | E 0.4s, vampire 26.8s, twee 1.6s | 54% | 97% | 100% | 100% | 37 |
| v5 | `prop_DeleteDelete` | vampire 0.3s | 9% | 41% | 100% | 100% | 696 |
| v5 | `prop_DeleteUnion` | E 3.3s, vampire 44.5s | 30% | 93% | 100% | 100% | 44 |
| v5 | `prop_UnionDeleteDelete` | E 3.5s, vampire 44.4s | 29% | 92% | 100% | 100% | 45 |
| v5 | `prop_FindDelete` | E 4.9s, vampire 10.4s, twee 0.8s | 4% | 62% | 100% | 100% | 300 |
| v5 | `prop_DeletePreservesEquiv` | – | 0% | 99% | 10% | 100% | 28 |
| v8 | `prop_UnionDeleteInsert` | – | 0% | 99% | 35% | 100% | 73 |

## Falsifiable pairs the provers miss

| version | property | QC basic 100 | QC custom 100 | paper MTTF |
|---|---|---|---|---|
| v1 | `prop_InsertCompleteForDelete` | 100% | 100% | never |
| v4 | `prop_DeleteDelete` | 1% | 95% | 93 |
| v4 | `prop_DeletePreservesEquiv` | 0% | 100% | 10 |
| v5 | `prop_UnionDeleteInsert` | 22% | 100% | 11 |
| v5 | `prop_DeletePreservesEquiv` | 0% | 99% | 28 |
| v6 | `prop_UnionUnionAssoc` | 73% | 100% | 4 |
| v6 | `prop_InsertCompleteForUnion` | 98% | 100% | 4 |
| v6 | `prop_UnionModel` | 98% | 100% | 4 |
| v7 | `prop_UnionPost` | 3% | 100% | 13 |
| v7 | `prop_InsertUnion` | 98% | 100% | 5 |
| v7 | `prop_DeleteUnion` | 9% | 100% | 9 |
| v7 | `prop_UnionInsert` | 100% | 100% | 5 |
| v7 | `prop_UnionDeleteInsert` | 97% | 100% | 6 |
| v7 | `prop_UnionDeleteDelete` | 11% | 100% | 10 |
| v7 | `prop_UnionUnionAssoc` | 71% | 100% | 5 |
| v7 | `prop_FindUnion` | 2% | 100% | 13 |
| v7 | `prop_UnionPreservesEquiv` | 0% (gave up 100%) | 100% | 6 |
| v7 | `prop_InsertCompleteForUnion` | 65% | 100% | 5 |
| v7 | `prop_UnionModel` | 65% | 100% | 5 |
| v8 | `prop_UnionPost` | 1% | 100% | 52 |
| v8 | `prop_InsertUnion` | 23% | 100% | 13 |
| v8 | `prop_DeleteUnion` | 1% | 100% | 42 |
| v8 | `prop_UnionInsert` | 17% | 100% | 13 |
| v8 | `prop_UnionDeleteInsert` | 0% | 99% | 73 |
| v8 | `prop_UnionDeleteDelete` | 1% | 100% | 43 |
| v8 | `prop_UnionUnionAssoc` | 6% | 100% | 9 |
| v8 | `prop_FindUnion` | 3% | 100% | 50 |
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
| `prop_UnionValid` | · | · | · | · | · | EVT/bc p | V/bc p | · |
| `prop_InsertPost` | EVT/bc p | EVT/c p | EVT/c p | · | · | · | · | · |
| `prop_DeletePost` | · | · | · | EVT/bc p | EVT/c p | · | · | · |
| `prop_FindPostPresent` | · | EVT/bc p | EVT/bc p | · | · | · | · | · |
| `prop_FindPostAbsent` | · | · | · | · | EVT/c p | · | · | · |
| `prop_InsertDeleteComplete` | EVT/c | EVT/bc p | · | EVT/bc p | · | · | · | · |
| `prop_UnionPost` | · | · | · | · | · | V/c p | –/c p | –/c p |
| `prop_SizeInsert` | EVT/bc | · | · | · | · | · | · | · |
| `prop_InsertInsertWeak` | EVT/bc p | · | · | · | · | · | · | · |
| `prop_InsertInsert` | EVT/bc p | EVT/bc p | EVT/bc p | · | · | · | · | · |
| `prop_InsertDeleteWeak` | · | · | · | EVT/bc p | · | · | · | · |
| `prop_InsertDelete` | · | EVT/c p | EVT/c p | EVT/bc p | · | · | · | · |
| `prop_InsertUnion` | EVT/bc p | EVT/bc p | EVT/bc p | · | · | EVT/bc p | –/bc p | –/c p |
| `prop_DeleteNil` | · | · | · | · | · | · | · | · |
| `prop_DeleteInsertWeak` | · | · | · | EVT/bc p | · | · | · | · |
| `prop_DeleteInsert` | EVT/bc p | EVT/c p | · | EVT/bc p | EVT/bc p | · | · | · |
| `prop_DeleteDelete` | · | · | · | –/c p | V/– p | · | · | · |
| `prop_DeleteUnion` | · | · | · | EV/c p | EV/c p | V/c p | –/c p | –/c p |
| `prop_UnionInsert` | EVT/bc p | EVT/bc p | EVT/bc p | · | · | EVT/bc p | –/bc p | –/c p |
| `prop_UnionNil1` | · | · | · | · | · | · | · | · |
| `prop_UnionNil2` | · | · | · | · | · | · | · | · |
| `prop_UnionDeleteInsert` | EVT/bc p | EVT/bc p | EVT/bc p | EVT/bc p | –/c p | EVT/bc p | –/bc p | –/c p |
| `prop_UnionDeleteDelete` | · | · | · | EV/c p | EV/c p | V/c p | –/c p | –/c p |
| `prop_UnionUnionIdem` | · | · | · | · | · | EVT/bc p | · | · |
| `prop_UnionUnionAssoc` | · | · | · | · | · | –/bc p | –/bc p | –/c p |
| `prop_FindNil` | · | · | · | · | · | · | · | · |
| `prop_FindInsert` | EVT/bc p | EVT/c p | EVT/c p | · | · | · | · | · |
| `prop_FindDelete` | · | · | · | EVT/bc p | EVT/c p | · | · | · |
| `prop_FindUnion` | · | · | · | · | · | V/c p | –/c p | –/c p |
| `prop_InsertPreservesEquiv` | · | · | · | · | · | · | · | · |
| `prop_DeletePreservesEquiv` | · | · | · | –/c p | –/c p | · | · | · |
| `prop_UnionPreservesEquiv` | · | · | · | · | · | · | –/c p | –/c p |
| `prop_FindPreservesEquiv` | · | · | · | · | · | · | · | · |
| `prop_InsertComplete` | EV/bc | · | · | · | · | · | · | · |
| `prop_InsertCompleteForDelete` | –/bc | · | · | · | · | · | · | · |
| `prop_InsertCompleteForUnion` | VT/bc p | · | · | · | · | –/bc p | –/bc p | · |
| `prop_NilModel` | · | · | · | · | · | · | · | · |
| `prop_InsertModel` | EVT/bc p | EV/bc p | EV/bc p | · | · | · | · | · |
| `prop_DeleteModel` | · | · | · | EVT/bc p | EV/c p | · | · | · |
| `prop_UnionModel` | · | · | · | · | · | –/bc p | –/bc p | –/c p |
| `prop_FindModel` | · | · | · | · | · | · | · | · |

## Example counterexamples (first verified prover answer per pair)

| version | property | counterexample |
|---|---|---|
| v1 | `prop_InsertPost` | `prop_InsertPost (1) (0) (Branch Leaf 0 0 Leaf) (0)` |
| v1 | `prop_InsertDeleteComplete` | `prop_InsertDeleteComplete (0) (Branch Leaf 0 0 (Branch Leaf 1 0 Leaf))` |
| v1 | `prop_SizeInsert` | `prop_SizeInsert (0) (0) (Branch Leaf 0 0 (Branch Leaf 1 0 Leaf))` |
| v1 | `prop_InsertInsertWeak` | `prop_InsertInsertWeak ((0, 0)) ((1, 0)) (Leaf)` |
| v1 | `prop_InsertInsert` | `prop_InsertInsert ((0, 0)) ((1, 0)) (Leaf)` |
| v1 | `prop_InsertUnion` | `prop_InsertUnion ((1, 0)) (Leaf) (Branch Leaf 0 0 Leaf)` |
| v1 | `prop_DeleteInsert` | `prop_DeleteInsert (0) ((0, 0)) (Branch Leaf 1 0 Leaf)` |
| v1 | `prop_UnionInsert` | `prop_UnionInsert (Leaf) (Branch Leaf 0 0 Leaf) ((1, 0))` |
| v1 | `prop_UnionDeleteInsert` | `prop_UnionDeleteInsert (Branch Leaf 0 0 Leaf) (Leaf) ((1, 0))` |
| v1 | `prop_FindInsert` | `prop_FindInsert (0) ((1, 0)) (Branch Leaf 0 0 Leaf)` |
| v1 | `prop_InsertComplete` | `prop_InsertComplete (Branch Leaf 0 0 (Branch Leaf 1 0 Leaf))` |
| v1 | `prop_InsertCompleteForUnion` | `prop_InsertCompleteForUnion (Branch (Branch Leaf 0 0 Leaf) 1 0 Leaf) (Leaf)` |
| v1 | `prop_InsertModel` | `prop_InsertModel ((1, 0)) (Branch Leaf 0 0 Leaf)` |
| v2 | `prop_InsertValid` | `prop_InsertValid (0) (0) (Branch Leaf 0 0 Leaf)` |
| v2 | `prop_InsertPost` | `prop_InsertPost (0) (1) (Branch Leaf 0 0 Leaf) (0)` |
| v2 | `prop_FindPostPresent` | `prop_FindPostPresent (0) (1) (Branch Leaf 0 0 Leaf)` |
| v2 | `prop_InsertDeleteComplete` | `prop_InsertDeleteComplete (0) (Branch Leaf 0 0 Leaf)` |
| v2 | `prop_InsertInsert` | `prop_InsertInsert ((0, 0)) ((0, 0)) (Leaf)` |
| v2 | `prop_InsertDelete` | `prop_InsertDelete ((0, 0)) (0) (Branch Leaf 0 0 Leaf)` |
| v2 | `prop_InsertUnion` | `prop_InsertUnion ((0, 0)) (Leaf) (Branch Leaf 0 0 Leaf)` |
| v2 | `prop_DeleteInsert` | `prop_DeleteInsert (0) ((0, 0)) (Branch Leaf 0 0 Leaf)` |
| v2 | `prop_UnionInsert` | `prop_UnionInsert (Leaf) (Branch Leaf 0 0 Leaf) ((0, 0))` |
| v2 | `prop_UnionDeleteInsert` | `prop_UnionDeleteInsert (Branch Leaf 0 0 Leaf) (Leaf) ((0, 0))` |
| v2 | `prop_FindInsert` | `prop_FindInsert (0) ((0, 1)) (Branch Leaf 0 0 Leaf)` |
| v2 | `prop_InsertModel` | `prop_InsertModel ((0, 0)) (Branch Leaf 0 0 Leaf)` |
| v3 | `prop_InsertPost` | `prop_InsertPost (0) (1) (Branch Leaf 0 0 Leaf) (0)` |
| v3 | `prop_FindPostPresent` | `prop_FindPostPresent (0) (1) (Branch Leaf 0 0 Leaf)` |
| v3 | `prop_InsertInsert` | `prop_InsertInsert ((0, 1)) ((0, 0)) (Leaf)` |
| v3 | `prop_InsertDelete` | `prop_InsertDelete ((0, 0)) (0) (Branch Leaf 0 1 Leaf)` |
| v3 | `prop_InsertUnion` | `prop_InsertUnion ((0, 1)) (Leaf) (Branch Leaf 0 0 Leaf)` |
| v3 | `prop_UnionInsert` | `prop_UnionInsert (Leaf) (Branch Leaf 0 1 Leaf) ((0, 0))` |
| v3 | `prop_UnionDeleteInsert` | `prop_UnionDeleteInsert (Branch Leaf 0 1 Leaf) (Leaf) ((0, 0))` |
| v3 | `prop_FindInsert` | `prop_FindInsert (0) ((0, 1)) (Branch Leaf 0 0 Leaf)` |
| v3 | `prop_InsertModel` | `prop_InsertModel ((0, 1)) (Branch Leaf 0 0 Leaf)` |
| v4 | `prop_DeletePost` | `prop_DeletePost (1) (Branch Leaf 0 0 Leaf) (0)` |
| v4 | `prop_InsertDeleteComplete` | `prop_InsertDeleteComplete (0) (Branch Leaf 1 0 Leaf)` |
| v4 | `prop_InsertDeleteWeak` | `prop_InsertDeleteWeak ((1, 0)) (0) (Leaf)` |
| v4 | `prop_InsertDelete` | `prop_InsertDelete ((0, 0)) (1) (Leaf)` |
| v4 | `prop_DeleteInsertWeak` | `prop_DeleteInsertWeak (0) ((1, 0)) (Leaf)` |
| v4 | `prop_DeleteInsert` | `prop_DeleteInsert (0) ((1, 0)) (Leaf)` |
| v4 | `prop_DeleteUnion` | `prop_DeleteUnion (0) (Branch Leaf 0 0 Leaf) (Branch Leaf 1 0 Leaf)` |
| v4 | `prop_UnionDeleteInsert` | `prop_UnionDeleteInsert (Branch Leaf 0 0 Leaf) (Leaf) ((1, 0))` |
| v4 | `prop_UnionDeleteDelete` | `prop_UnionDeleteDelete (Branch Leaf 0 0 Leaf) (Branch Leaf 1 0 Leaf) (0)` |
| v4 | `prop_FindDelete` | `prop_FindDelete (0) (1) (Branch Leaf 0 0 Leaf)` |
| v4 | `prop_DeleteModel` | `prop_DeleteModel (1) (Branch Leaf 0 0 Leaf)` |
| v5 | `prop_DeletePost` | `prop_DeletePost (0) (Branch (Branch Leaf 0 0 Leaf) 1 0 Leaf) (0)` |
| v5 | `prop_FindPostAbsent` | `prop_FindPostAbsent (0) (Branch (Branch Leaf 0 0 Leaf) 1 0 Leaf)` |
| v5 | `prop_DeleteInsert` | `prop_DeleteInsert (0) ((0, 0)) (Branch Leaf 1 0 Leaf)` |
| v5 | `prop_DeleteDelete` | `prop_DeleteDelete (1) (0) (Branch Leaf 0 0 (Branch Leaf 1 0 Leaf))` |
| v5 | `prop_DeleteUnion` | `prop_DeleteUnion (0) (Branch Leaf 1 0 Leaf) (Branch Leaf 0 0 Leaf)` |
| v5 | `prop_UnionDeleteDelete` | `prop_UnionDeleteDelete (Branch Leaf 1 0 Leaf) (Branch Leaf 0 0 Leaf) (0)` |
| v5 | `prop_FindDelete` | `prop_FindDelete (0) (0) (Branch (Branch Leaf 0 0 Leaf) 1 0 Leaf)` |
| v5 | `prop_DeleteModel` | `prop_DeleteModel (0) (Branch (Branch Leaf 0 0 Leaf) 1 0 Leaf)` |
| v6 | `prop_UnionValid` | `prop_UnionValid (Branch Leaf 0 0 Leaf) (Branch Leaf 0 0 Leaf)` |
| v6 | `prop_UnionPost` | `prop_UnionPost (Branch Leaf 1 0 Leaf) (Branch Leaf 0 0 Leaf) (0)` |
| v6 | `prop_InsertUnion` | `prop_InsertUnion ((0, 0)) (Leaf) (Branch Leaf 0 0 Leaf)` |
| v6 | `prop_DeleteUnion` | `prop_DeleteUnion (0) (Branch Leaf 0 0 Leaf) (Branch Leaf 0 0 Leaf)` |
| v6 | `prop_UnionInsert` | `prop_UnionInsert (Leaf) (Branch Leaf 0 0 Leaf) ((0, 0))` |
| v6 | `prop_UnionDeleteInsert` | `prop_UnionDeleteInsert (Branch Leaf 1 0 Leaf) (Leaf) ((0, 0))` |
| v6 | `prop_UnionDeleteDelete` | `prop_UnionDeleteDelete (Branch Leaf 0 0 Leaf) (Branch Leaf 0 0 Leaf) (0)` |
| v6 | `prop_UnionUnionIdem` | `prop_UnionUnionIdem (Branch Leaf 0 0 Leaf)` |
| v6 | `prop_FindUnion` | `prop_FindUnion (0) (Branch Leaf 1 0 Leaf) (Branch Leaf 0 0 Leaf)` |
| v7 | `prop_UnionValid` | `prop_UnionValid (Branch (Branch Leaf 0 0 Leaf) 1 0 Leaf) (Branch Leaf 0 0 Leaf)` |

