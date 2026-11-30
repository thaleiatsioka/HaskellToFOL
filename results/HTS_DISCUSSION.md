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
