# Int with Vampire's built-in arithmetic

Configuration: **Vampire only**, untyped encoding, bottom-up order
(default order only), built-in integer arithmetic (`--int-builtin`).
Section 0 uses **monomorphic `eq`** (the main configuration,
`results/hts_int_mono/`, `results/tip_int_mono/`); sections 1 and 2 are an
earlier run with polymorphic `eq` (`--poly-eq`).

## 0. Monomorphic `eq` (main results)

With monomorphic `eq`, the `Int` instance of `==` is `primEqInt`, defined
on `int(X)`, `int(Y)` by the arithmetic axiom.  All other types keep their
own `eqT` equations.  Vampire output may contain linear monomials such as
`int(-1(1))`, which is Vampire's notation for `-1·1`; the answer parser now
reads `c(t)` as `$product(c, t)`.

**Hughes' BST, Key = Val = Int** (396 pairs, pass 1 at 10 s, pass 2 at
60 s), Vampire only:

| | Nat, `eq` per type | Int built-in, polymorphic `eq` | **Int built-in, `eq` per type** |
|---|---|---|---|
| verified counterexamples | 63 | 27 | **42** |
| per bug v1…v8 | 13/12/9/11/8/9/1/0 | 6/3/0/7/3/8/0/0 | 9/10/1/8/4/10/0/0 |
| answers that cannot be mapped back | 0 | 23 | **0** |
| answers for v0 (correct version) | 0 | 0 | 0 |

* Compared with Nat: 40 pairs are solved by both, 23 only with Nat (all
  timeouts with Int), and 2 only with Int: `prop_UnionUnionAssoc` and
  `prop_InsertCompleteForUnion` (v6).
* Compared with Int and polymorphic `eq`: monomorphic `eq` solves 16 pairs
  more and loses 1.  All 23 unmappable answers disappear, because a
  non-`Int` value in a key or value position no longer satisfies `==`.
* **Speed**: on the 40 pairs solved by both, the median time is 0.23 s with
  Nat and 1.98 s with Int.  Int is slower on 29 pairs, faster on 5 and
  similar on 6.  For example, `prop_FindPostAbsent` (v5) goes from
  0.27 s to 53.1 s, and `prop_InsertModel` (v2) from 1.9 s to 49.2 s.
* Counterexamples use negative numbers where convenient, e.g.
  `prop_FindPostAbsent (-1) (Branch Leaf (-2) undefined (Branch Leaf (-1) undefined Leaf))`.

**TIP false properties with Int** (32, 60 s): **3 solved**:
`imperative_Apa` (0.0 s), `regexp_deluxe_FromToConj_difficult` (2.0 s)
and `mergesort_merge_comm` (1.8 s):

```
prop_merge_comm ([]) ([0]) ([0, -1])
```

`mergesort_merge_comm` was missed in the polymorphic run.  There Vampire
did not answer within 60 s.

## How Int is translated (`--int-builtin`)

* `Int` is a primitive type of the hs2fol Prelude.  Its operations are
  primitives without equations: `primPlusInt`, `primMinusInt`,
  `primTimesInt`, `primDivInt`, `primModInt`, `primNegateInt`, `primEqInt`,
  `primLtInt`, `primLeInt`.  The `Num`, `Eq` and `Ord` instances, `negate`,
  `abs`, `div`, `mod`, `even`, `odd`, `succ`, `pred`, `enumFromTo`, and
  `length`/`take`/`drop`/`(!!)`/`replicate`/`splitAt` at `Int` are defined
  with them.  `lib/Nat.hs` still overrides the list functions with its `Nat`
  versions.
* The problem is written in TFF.  Every Haskell value stays in the untyped
  universe `$i`.  An `Int` is `int(N)` with `int: $int > $i`, and the
  primitives get axioms on the arithmetic values:

  ```
  tff(int_type, type, int: $int > $i).
  tff(primPlusInt_def, axiom, ![X: $int, Y: $int]: primPlusInt(int(X), int(Y)) = int($sum(X, Y))).
  tff(primLtInt_def, axiom, ![X: $int, Y: $int]:
      (($less(X, Y) => primLtInt(int(X), int(Y)) = true) & (~($less(X, Y)) => primLtInt(int(X), int(Y)) = false))).
  tff(eq_def, axiom, ![X: $int, Y: $int]:
      ((X = Y => eq(int(X), int(Y)) = true) & (~(X = Y) => eq(int(X), int(Y)) = false))).
  ```

  `div`/`mod` are Haskell's floor division (`$quotient_f`, `$remainder_f`)
  and are only defined for a non-zero divisor.  The `Int` instance of `==`
  is the shared polymorphic `eq` (on `int(...)` arguments).
* Integer literals become `int(5)`, `int(-3)`.  Integer literal *patterns*
  (`f 0 = ...`) become guards (`f x | x == 0 = ...`).  A program that
  defines `Nat` keeps the old `Zero`/`Suc` patterns.
* Mapping answers back evaluates the primitives on integers.  Vampire may
  answer with arithmetic terms such as `int($sum(X0, $uminus(X0)))`, which
  are evaluated.  A free integer variable counts as `0`.
* Translator additions made along the way: local pattern bindings
  (`let (as, bs) = halve xs`), record construction and record update,
  defaulting of ambiguous types to `Int` when the program has no `Nat`, and
  a fix so that the polymorphic `eq` cannot clash with a constructor called
  `Eq`.

## 1. "How to Specify It!" with Int keys and values

`benchmarks/hts_int/`: the same 44 properties and 9 versions (v0 correct,
v1–v8 bugs) as `benchmarks/hts/`, with `Key = Val = Int` as in the paper
(`size` returns `Int`).  The run is as before: pass 1 at 10 s for all 396
pairs, then pass 2 at 60 s for the pairs known to be falsifiable.
Results: `results/hts_int/`.

| | Nat, `eq` per type (`results/hts`) | Nat, polymorphic `eq` (estimate, see below) | **Int built-in, polymorphic `eq`** |
|---|---|---|---|
| verified counterexamples (of 396 pairs) | 63 | ≈ 44 | **27** |
| answers that cannot be mapped back | 0 | | 23 |
| answers for v0 (correct implementation) | 0 | | 0 |

Per bug: Int 6/3/0/7/3/8/0/0 for v1…v8, Nat (`eq` per type)
13/12/9/11/8/9/1/0.

**Where the difference comes from.**  I reran Vampire with Nat and the
polymorphic `eq` (`results/hts_nat_polyeq/`) on the 39 pairs where the
two runs above differ:

| Nat, `eq` per type | Nat, polymorphic `eq` | Int built-in, polymorphic `eq` | pairs |
|---|---|---|---|
| solved | not solved (ill-typed answer or timeout) | not solved | 20 |
| solved | solved | timeout | 10 |
| solved | solved | ill-typed answer | 7 |
| not solved | solved | solved | 1 |
| not solved | ill-typed answer | ill-typed answer | 1 |

* **20 pairs are lost to the polymorphic `eq`**, independently of `Int`.
  This is the effect we saw on the Isabelle suite.  Here it hits the
  *values*: values of type `Val` are only ever compared with `==`, so with
  a shared `eq` Vampire fills them with lists, `Just`/`Nothing` or trees.
  Example: `prop_FindInsert` (v2), `k = 0`, `(k', v') = (0, Just X1)`,
  `t = Branch Leaf 0 Nothing Leaf`.
* **17 pairs are lost to the built-in arithmetic**: 10 time out, and 7 get
  an ill-typed answer where Nat with polymorphic `eq` gets a correct one.
* **The pairs solved by both are much slower with Int**: e.g.
  `prop_FindPostAbsent` (v5) 0.3 s → 51.7 s, `prop_DeleteUnion` (v6)
  0.3 s → 50.2 s, `prop_InsertPost` (v1) 0.1 s → 11.3 s.  Only
  `prop_InsertDeleteComplete` (v2) is faster (2.8 s → 1.9 s).
* The counterexamples themselves are what one expects from `Int`:
  negative keys appear (`Branch (Branch Leaf (-1) undefined Leaf) 0 undefined Leaf`).
  There are no wrong answers: every answer that could be mapped back
  was verified by GHC, and there are no answers for the correct version v0.

(The "≈ 44" assumes that the 357 pairs outside the rerun behave as in the
Nat run with `eq` per type, where both Nat and Int agreed.)

## 2. TIP false properties that use Int

`benchmarks/tip_int/`: the 32 properties of tip-org/benchmarks
`benchmarks/false/` whose SMT-LIB version uses `Int`, translated from
TIP's original Haskell sources (`original/false/*.hs`) with a small
`Tip.hs`.  Changes: `Mergesort.hs` is cut after `prop_merge_comm` (the
rest uses CPP macros).  All 32 are false.  The list is in
`benchmarks/tip_int/PROPS`; results are in `results/tip_int/`.

| benchmarks | solved (60 s) |
|---|---|
| graph colouring / Hamiltonian tours (`graph_*`, 15) | 0 |
| hotel key card system (`hotel_key_safe0..3`) | 0 |
| queues (`queue{1,2,3}_Queue{L,R}`, 6) | 0 |
| merge sort (`mergesort_merge_comm`) | 0 |
| binary numbers (`show_bin_lists_assoc`) | 0 |
| regular expressions (`regexp_deluxe_*`, 4) | 1: `prop_FromToConj_difficult` (1.4 s) |
| imperative language (`imperative_Apa`) | 1 (0.0 s) |
| **total** | **2 / 32** |

```
prop_Apa (If (V undefined) [] ((Print undefined) : undefined))
prop_FromToConj_difficult (Nil) (0) (-1) (0) (0) ([])
```

These benchmarks are much harder than the Isabelle and Hughes suites.  The
graph problems ask for a 3-colouring of a Petersen graph or a Hamiltonian
tour, and the queue and hotel problems need fairly long sequences of
operations.  At the moment Vampire's built-in arithmetic alone does not get
far with them.
