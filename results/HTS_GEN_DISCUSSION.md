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
