# Why the provers miss BST counterexamples

Precondition-style "How to Specify It!" suite (`results/hts/`, Nat keys,
`eq` per type, bottom-up order).

## 0. The right denominator

396 = 44 properties × 9 versions, but most pairs have no counterexample.
Version v0 is correct, and most properties do not exercise a given bug.
**92 pairs are falsifiable**: a prover or QuickCheck found a GHC-checked
counterexample, and the exhaustive search below confirms all 92.  The
provers find **63 of the 92** (Vampire 63, E 56, Twee 49).  They give no
answer on any of the other 304 pairs.  The question is why they miss 29.

## 1. Smallest counterexamples

`benchmarks/hts/mincex/MinCex.hs` enumerates arguments in order of the size
of their first-order terms (SmallCheck style: `Nat n` has size n+1, `Leaf`
1, `Branch l k v r` 1 + the sizes, a pair 1 + the sizes).  This size is the
size of the answer term a prover has to find.  It finds the smallest
counterexample of every falsifiable pair within a second
(`results/hts_analysis/mincex.json`; size limit 40, none needed more than 32).

| size of the smallest counterexample | pairs | found by a prover |
|---|---|---|
| 5–9 | 30 | 30 |
| 10–12 | 33 | 31 |
| 13–15 | 11 | 2 |
| 16–20 | 14 | 0 |
| 21–32 | 4 | 0 |

| tree nodes in the smallest counterexample | pairs | found |
|---|---|---|
| 0–1 | 44 | 44 |
| 2 | 27 | 18 |
| 3 | 17 | 1 |
| 4–6 | 4 | 0 |

The cut-off is sharp.  Everything with at most one tree node is found;
almost nothing with three or more is.  The missed pairs are the union bugs
(v7, v8: 21 of 22 pairs missed), some union and model properties of v6, the
equivalence properties of the delete bugs (v4/v5 `prop_DeletePreservesEquiv`,
size 21), `prop_DeleteDelete` on v4 (a 3-node tree, size 19) and
`prop_InsertCompleteForDelete` on v1.  Typical smallest counterexamples:

```
v7 prop_UnionPost  (Branch (Branch Leaf 0 0 Leaf) 1 0 Leaf) (Branch Leaf 0 1 Leaf) 0      size 17
v4 prop_DeleteDelete  0 1 (Branch Leaf 0 0 (Branch Leaf 1 0 (Branch Leaf 2 0 Leaf)))      size 19
```

## 2. Search, not evaluation

Each smallest counterexample was given to the provers as a ground
conjecture, e.g. `prop_UnionPost(branch(branch(leaf,zero,zero,leaf),suc(zero),zero,leaf), …) = false`.
This leaves no input to find, only the computation to carry out
(`results/hts_analysis/ground/`, 60 s).

| | ground (counterexample given) | existential (normal run) |
|---|---|---|
| Vampire | 87 / 92 | 63 / 92 |
| Twee | 72 / 92 | 49 / 92 |
| E | 66 / 92 | 56 / 92 |

Vampire proves the ground version of **24 of the 29 missed pairs**, most of
them in under half a second.  Examples: v7 `prop_UnionPost` 0.30 s, v4
`prop_DeleteDelete` 0.03 s, v4/v5 `prop_DeletePreservesEquiv` 0.2 s, v7
`prop_UnionPreservesEquiv` (four trees, size 30) 0.34 s.  On the pairs
the provers do solve, the median ground time is 0.12 s.  So evaluating the
property on the counterexample is easy.  What fails is **finding the
input**.  Superposition searches for inputs by narrowing: it unifies the
open arguments with the left-hand sides of the program's equations, branch
by branch.  The number of partial derivations grows quickly with the size
of the answer term.  Two trees with interleaved keys, each valid
(`valid t ==>` is itself a recursive computation over the tree), are beyond
what the provers reach in 60 s.

The ground runs used the normal prover commands, with answer extraction.
Rerun without it (`results/hts_analysis/ground/no_questions/`), all 31
ground goals that Vampire (5) or E (26) failed to prove still fail
(Vampire `Timeout`, E `ResourceOut`).  So these failures are not caused by
answer extraction.

Only 5 pairs are hard even when the input is given: v7
`prop_InsertCompleteForUnion`, v7/v8 `prop_UnionModel`, and v8
`prop_InsertUnion` / `prop_UnionInsert` (see section 3).

## 3. Term ordering

About one sixth of the program's equations repeat a variable on the
right-hand side.  In the `prop_UnionPost` problem: `union`, `below`, `above`,
`valid`, `find`, `all`, `map` and the property itself, e.g.
`union(branch(L,K,V,R),T) = branch(union(L,below(K,T)),K,V,union(R,above(K,T)))`.
The Knuth–Bendix ordering (KBO), the default of all three provers, cannot
orient such an equation from left to right.  The union of bugs 7 and 8 also
has a "swap" equation (`otherwise = union (Branch l' k' v' r') (Branch l k v r)`),
which KBO orients right to left.  Then the provers cannot simply rewrite
with the program.

Rerunning Vampire with the lexicographic path ordering
(`--term_ordering lpo`, otherwise unchanged; `results/hts_analysis/lpo/`):

* **Speed**: on the 61 pairs solved with both orderings, the median time
  drops from 0.91 s to 0.09 s.
* **Coverage does not change**: 61 instead of 63 (it loses v1
  `prop_InsertCompleteForUnion` and v5 `prop_DeleteModel`) and gains none.
* Ground versions: also 87 / 92, but different ones.  LPO proves v8
  `prop_InsertUnion` / `prop_UnionInsert` (1.4–16 s), which time out with
  KBO, and fails on v8 `prop_DeleteUnion` / `prop_UnionDeleteDelete`.

So the ordering explains why some computations are slow, but not why
counterexamples are missed.

## 4. Why a given counterexample can still be slow to check

The computation itself is short.  Evaluating the property lazily on each
smallest counterexample with the problem's own equations (`hs2fol cex`,
counting rewrite steps with `HS2FOL_STEPS=1`) takes 52–561 steps for all 92
pairs.  The step count barely predicts prover time.  v4
`prop_DeleteDelete` needs 333 steps and Vampire proves it in 0.03 s, while
v8 `prop_InsertUnion` needs 241 steps and times out with KBO (1.4 s with LPO).

A superposition prover is not an evaluator.  It only *rewrites* with an
equation that its term ordering orients from left to right.  Every other
equation it uses in both directions, by search, together with all the
consequences it derives between the axioms.  Some program equations cannot
be oriented by any such ordering.  The `union` of bugs 7 and 8 is the
extreme case:

```
union(branch(Y,Y1,Y2,Y3), branch(Y4,Y5,Y6,Y7)) = union_case1(…, eqNat(Y1, Y5))
union_case1(…, false) = union_case2(…, ltNat(Y2, Y6))
union_case2(Y,…,Y7, false) = union(branch(Y4,Y5,Y6,Y7), branch(Y,Y1,Y2,Y3))
```

Read left to right, these go from `union(a, b)` to `union(b, a)`.  With
`a = b` that is a cycle, so no well-founded ordering that is closed under
substitution can orient all three.  In Haskell the cycle is harmless,
because the guards (`k == k'`, `k < k'`) are false only when `k > k'`, and
after the swap they are not.  The ordering does not see the guards.  All
5 pairs that stay hard even with the counterexample given are `union`
properties of bugs 7 and 8 (or the `union` model of bug 6).  Duplicating
equations such as `union(branch(L,K,V,R),T) = branch(union(L,below(K,T)),K,V,union(R,above(K,T)))`
cannot be oriented by KBO.  For a particular ground instance the ordering
may still point the wrong way, so which ground goals are fast depends on
the ordering: LPO proves v8 `prop_InsertUnion` in 1.4 s, where KBO times
out, but times out on v8 `prop_DeleteUnion`, which KBO proves in 0.4 s.

## Summary

* The provers find 63 of 92 counterexamples, not 63 of 396.
* Whether a counterexample is found depends almost entirely on the size of
  the smallest counterexample: everything up to about 12 term symbols (at
  most one or two tree nodes) is found, and almost nothing beyond 13.
* The difficulty is the search for the input, not the computation.  Given
  the counterexample, Vampire verifies 87 of 92, usually in under a second.
* Default term orderings cannot orient the duplicating equations of the
  program.  This slows the provers down (LPO is 10× faster on solved pairs)
  but does not change which pairs they solve.

Directions this suggests: make the answer terms smaller or the search more
guided, e.g. generator-style properties (trees built from insertion lists;
`results/HTS_GEN_REPORT.md` reaches a few more union bugs), or splitting
the search (first the tree shapes, then the keys).
