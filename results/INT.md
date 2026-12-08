# Int with Vampire's built-in arithmetic

Configuration: **Vampire only**, untyped encoding, monomorphic `eq`,
bottom-up order (default order only), built-in integer arithmetic
(`--int-builtin`).  Results: `results/hts_int/`, `results/tip_int/`.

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
  tff(primEqInt_def, axiom, ![X: $int, Y: $int]:
      ((X = Y => primEqInt(int(X), int(Y)) = true) & (~(X = Y) => primEqInt(int(X), int(Y)) = false))).
  ```

  `div`/`mod` are Haskell's floor division (`$quotient_f`, `$remainder_f`)
  and are only defined for a non-zero divisor.  The `Int` instance of `==`
  is `primEqInt`, defined on `int(X)`, `int(Y)` by the arithmetic axiom;
  all other types keep their own `eqT` equations, so a non-`Int` value in
  an `Int` position never satisfies `==`.
* Integer literals become `int(5)`, `int(-3)`.  Integer literal *patterns*
  (`f 0 = ...`) become guards (`f x | x == 0 = ...`).  A program that
  defines `Nat` keeps the old `Zero`/`Suc` patterns.
* Mapping answers back evaluates the primitives on integers.  Vampire may
  answer with arithmetic terms such as `int($sum(X0, $uminus(X0)))` or the
  monomial notation `int(-1(1))` (= -1·1), which are evaluated.  A free
  integer variable counts as `0`.
* Translator additions made along the way: local pattern bindings
  (`let (as, bs) = halve xs`), record construction and record update,
  and defaulting of ambiguous types to `Int` when the program has no `Nat`.

## 1. "How to Specify It!" with Int keys and values

`benchmarks/hts_int/`: the same 44 properties and 9 versions (v0 correct,
v1–v8 bugs) as `benchmarks/hts/`, with `Key = Val = Int` as in the paper
(`size` returns `Int`).  Pass 1 at 10 s for all 396 pairs, pass 2 at 60 s
for the pairs known to be falsifiable.  Vampire only.

| | Nat, `eq` per type (`results/hts`, Vampire) | **Int built-in** |
|---|---|---|
| counterexamples found, of the 92 falsifiable pairs | 63 | **42** |
| per bug v1…v8 | 13/12/9/11/8/9/1/0 | 9/10/1/8/4/10/0/0 |
| answers that cannot be mapped back | 0 | 0 |
| answers on pairs without a counterexample | 0 | 0 |

Of the 396 pairs, 92 have a counterexample (with `Nat` keys: found by a
prover or QuickCheck, and confirmed by exhaustive search,
`results/HTS_ANALYSIS.md`).  All 42 pairs solved with `Int` are among
them.  The `Int` version may have a few more falsifiable pairs, since keys
can now be negative; this has not been checked.

* 40 pairs are solved by both, 23 only with Nat (all timeouts with Int),
  and 2 only with Int: `prop_UnionUnionAssoc` and
  `prop_InsertCompleteForUnion` (v6).
* **Speed**: on the 40 pairs solved by both, the median time is 0.23 s with
  Nat and 1.98 s with Int.  Int is slower on 29 pairs, faster on 5 and
  similar on 6.  For example, `prop_FindPostAbsent` (v5) goes from 0.27 s
  to 53.1 s, and `prop_InsertModel` (v2) from 1.9 s to 49.2 s.
* Counterexamples use negative numbers where convenient, e.g.
  `prop_FindPostAbsent (-1) (Branch Leaf (-2) undefined (Branch Leaf (-1) undefined Leaf))`.
  Every answer was verified by GHC.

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
| merge sort (`mergesort_merge_comm`) | 1 (1.8 s) |
| binary numbers (`show_bin_lists_assoc`) | 0 |
| regular expressions (`regexp_deluxe_*`, 4) | 1: `prop_FromToConj_difficult` (2.0 s) |
| imperative language (`imperative_Apa`) | 1 (0.0 s) |
| **total** | **3 / 32** |

```
prop_Apa (If (V undefined) ((Print undefined) : undefined) [])
prop_FromToConj_difficult (Atom undefined) (-1) (0) (0) (0) ([])
prop_merge_comm ([]) ([0]) ([0, -1])
```

These benchmarks are much harder than the Isabelle and Hughes suites.  The
graph problems ask for a 3-colouring of a Petersen graph or a Hamiltonian
tour, and the queue and hotel problems need fairly long sequences of
operations.  At the moment Vampire's built-in arithmetic alone does not get
far with them.
