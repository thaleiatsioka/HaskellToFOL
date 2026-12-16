# Int as a datatype (`--int-axioms`): all provers, all configurations

Results: `results/int_axioms/` (`results.jsonl`, problems and prover
outputs per encoding).  Scripts: `scripts/int_axioms_run.py`,
`scripts/int_axioms_report.py`, `scripts/int_axioms_natcmp.py` (Nat
baseline).  Default (bottom-up) axiom order only.  Counted: verified
counterexamples on pairs that have one (proof-only configurations: a proof
of the conjecture, no witness).

## The encoding

Agda's representation of the integers, on private unary naturals:

```haskell
data INat = IZero | ISuc INat
data Int  = IPos INat | INegSuc INat      -- IPos n = n,  INegSuc n = -(n+1)
```

Every integer has exactly one representation, so the provers' (free)
equality on constructor terms is integer equality, and nothing needs
built-in arithmetic: every prover can take part.  `--int-axioms` replaces
the primitive `Int` section of the hs2fol Prelude by equational
definitions (`src/HS2FOL/IntAxioms.hs`), by pattern matching on the sign:

```haskell
primPlusInt (IPos m)    (IPos n)    = IPos (iNatPlus m n)
primPlusInt (IPos m)    (INegSuc n) = iNatMinus m (ISuc n)     -- m - n as an Int
primPlusInt (INegSuc m) (IPos n)    = iNatMinus n (ISuc m)
primPlusInt (INegSuc m) (INegSuc n) = INegSuc (ISuc (iNatPlus m n))
primLtInt   (INegSuc m) (INegSuc n) = iNatLt n m
primDivInt  (INegSuc m) (IPos (ISuc n)) = INegSuc (iNatDiv m (ISuc n))   -- floor division
...
```

`==`, `<`, `<=`, `+`, `-`, `*`, `negate`, `div`, `mod` (Haskell's
floor semantics; division by 0 undefined) are covered; `abs`, `even`,
`enumFromTo`, … are the unchanged Prelude definitions on top.  All
primitives were checked against GHC's `Int` on [-9, 9]².  Integer literals
become constructor terms (`-2` → `iNegSuc(iSuc(iZero))`); literal patterns
were already guards.  Answers are printed back as Int literals (an
uninspected part of a magnitude counts as 0, since `Int` is strict) and
verified with GHC as before.

Verifier fixes made along the way (they affected only the new TIP answers):
a module whose file name differs from its module name (`Queue1.hs` is
`module Queue`) is now found, and a polymorphic property whose type
variables only occur under `undefined` is retried with the arguments
annotated with their (defaulted) types.  17 queue answers were re-verified
after these fixes; all are genuine counterexamples.

## Configurations and time limits

| name | command | encoding |
|---|---|---|
| vampire | `vampire --mode casc --question_answering plain` | aux |
| vampire_lpo | … `--term_ordering lpo` | aux |
| vampire_noqa | `vampire --mode casc` (proof only) | aux |
| vampire_cond | as vampire | `--guards conditional` |
| E | `eprover --auto --conjectures-are-questions --answers=1` | aux |
| E_sched | `eprover --auto-schedule …` | aux |
| E_lpo | E + `--term-ordering=LPO4` (E's precedence) | aux |
| E_lpo_haskell | E + `--term-ordering=LPO4 --precedence=<Haskell call graph>` | aux |
| E_noq, E_lpo_haskell_noq | as E / E_lpo_haskell without questions (proof only) | aux |
| E_cond, E_sched_cond | as E / E_sched | conditional |
| twee, twee_cond | `twee` | aux / conditional |

Two CPU cores: all 14 configurations × 124 pairs at 60 s would take about a
day.  So every configuration ran at **10 s**; the pairs not solved then
were rerun at **60 s** for the six configurations marked † below: the three
defaults and the Vampire variants.  The 60 s pass made a large difference
for Vampire (default 40 → 59 BST pairs, LPO 53 → 61, conditional 39 → 60,
proof only 51 → 70) but almost none for E (49 → 49) and Twee (46 → 47).
Update (16 December): the full 60 s matrix (results/MATRIX.md) shows this
was wrong for some variants: with 60 s, E LPO finds 59 (not 49) and Twee
with conditional equations 34 (not 20).

## 1. BST ("How to Specify It!") with Int keys and values: 92 pairs with a counterexample

| configuration | Nat (60 s) | Int built-in (60 s, Vampire) | **Int axioms** | per bug v1…v8 |
|---|---|---|---|---|
| vampire † | 63 | 42 | **59** | 14/10/9/9/7/9/1/0 |
| vampire_lpo † | 61 | | **61** | 13/11/9/11/7/9/1/0 |
| vampire_cond † | 62 | | **60** | 14/12/9/9/4/9/3/0 |
| E † | 56 | | **49** | 11/11/9/11/2/5/0/0 |
| E_sched | 69 | | 52 (10 s) | 11/11/8/9/4/9/0/0 |
| E_lpo | 60 | | 49 (10 s) | 12/10/8/11/1/7/0/0 |
| E_lpo_haskell | 38 | | 24 (10 s) | 5/2/2/8/0/7/0/0 |
| E_cond | 20 | | 19 (10 s) | 6/3/1/7/0/2/0/0 |
| E_sched_cond | 44 | | 37 (10 s) | 9/6/5/9/3/5/0/0 |
| twee † | 50 | | **47** | 12/10/8/9/4/4/0/0 |
| twee_cond | 55 | | 20 (10 s) | 8/0/0/6/1/5/0/0 |
| *proof only:* vampire_noqa † | 73 | | **70** | 14/11/9/11/8/11/4/2 |
| *proof only:* E_noq | 66 | | 52 (10 s) | 10/12/7/9/5/5/4/0 |
| *proof only:* E_lpo_haskell_noq | 66 | | 55 (10 s) | 14/9/9/9/5/9/0/0 |
| **any configuration, verified counterexample** | 74 | | **66** | |
| any configuration incl. proof only | 78 | | 74 | |

(Nat numbers are from earlier runs on `benchmarks/hts` with `Nat` keys, all
at 60 s.  For the rows run at 10 s with Int, compare with Nat solved within
10 s, from the times of those 60 s runs: E_sched 55, E_lpo 54, E_lpo_haskell
35, E_cond 18, E_sched_cond 18, twee_cond 49, E_noq 55.  This is only
approximate: `--auto-schedule` and Vampire's `casc` mode plan their
schedule around the time limit.)

* **The gap to Nat is mostly closed.**  Vampire finds 59 counterexamples
  with the axioms against 42 with built-in arithmetic (63 with Nat); with
  LPO it matches Nat (61).  58 of the 59 are also found with Nat; the 5
  Nat-only pairs are v2 `prop_InsertUnion`/`prop_UnionInsert`, v4
  `prop_DeleteUnion`/`prop_UnionDeleteDelete` and v5 `prop_DeleteDelete`;
  v1 `prop_InsertCompleteForDelete` is found only with Int.
* **Speed**: on the 38 pairs that Vampire solves with both Int encodings,
  the median time is 0.29 s with the axioms against 1.98 s with built-in
  arithmetic.  On the 58 pairs that Vampire solves with both Nat and the
  axioms, the medians are 0.60 s (Nat) and 0.77 s (axioms).
* **E and Twee can now take part**: E 49, E `--auto-schedule` 52, Twee 47.
  They stay a few pairs below their Nat numbers.  Twee with conditional
  guards drops sharply (20 against 55 with Nat; it solves none of the v2
  and v3 pairs).  I have not looked into why yet.
* E with LPO and the Haskell-derived precedence (E_lpo_haskell) has the
  same answer-extraction problem as with Nat (24 with questions, 55
  without).
* Bug v8 (the swapped `union`, unorientable) still has no witness; only
  Vampire proof-only proves 2 of its pairs.

## 2. TIP false properties with Int: 32 pairs, all false

| configuration | Int built-in (60 s, Vampire) | **Int axioms** |
|---|---|---|
| vampire † | 3 | **8** |
| vampire_lpo † | | 8 |
| vampire_cond † | | **9** |
| E † | | 3 |
| E_sched, E_lpo | | 3 (10 s) |
| E_lpo_haskell | | 6 (10 s) |
| E_cond, E_sched_cond | | 1 (10 s) |
| twee † | | 2 |
| twee_cond | | 0 (10 s) |
| vampire_noqa † / E_noq / E_lpo_haskell_noq (proof only) | | 8 / 2 / 8 |
| **any configuration** | 3 | **9** |

Solved: `imperative_Apa`, `mergesort_merge_comm`,
`regexp_deluxe_FromToConj_difficult` (also solved with built-in arithmetic)
and **all six queue properties** (`queue{1,2,3}_Queue{L,R}`), for example

```
prop_QueueL (EnqR (EnqR (EnqR Empty 0) (-1)) undefined)          -- queue1, Vampire, 37.9 s
prop_QueueR (App Empty (EnqL (-1) (EnqL 0 Empty)))               -- queue2, Vampire, 37.9 s
prop_QueueL (App (DeqR Empty) (EnqL undefined (EnqL undefined Empty)))   -- queue3
```

The graph colouring/tour problems (15), hotel key card (4), binary
numbers and three of the regular-expression properties are still not
solved by any configuration.

## 3. Soundness check on pairs without a counterexample

The 304 BST pairs without a counterexample were run with Vampire, E and
Twee (aux encoding) at 5 s: **no answers** (912 runs).  On the pairs with a
counterexample, every answer from every configuration was mapped back and
verified by GHC (after the two verifier fixes above).

## Summary

The datatype encoding is clearly better than Vampire's built-in arithmetic
on these benchmarks: BST 59 against 42, TIP 8 against 3 (Vampire,
default).  It brings the Int BST results close to the Nat ones (Vampire 59
against 63; LPO 61 against 61), and E and Twee can now be used (49, 52, 47).
Over all configurations, 66 of the 92 BST counterexamples and 9 of the 32
TIP counterexamples are found.  The remaining gap to Nat is mostly in the
E and Twee variants, especially Twee with conditional guards.

(Only the outputs of runs that ended with a proof are kept in
`results/int_axioms/*/outputs`; large ones are gzipped.  Every run,
including timeouts, is recorded in `results.jsonl`.)
