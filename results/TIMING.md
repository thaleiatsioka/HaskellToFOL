# Typed vs untyped encoding: prover time on the Isabelle suite

Same properties, same prover commands, same 60 s limit, same (bottom-up) axiom order; only the encoding of function arguments differs (`hs2fol translate` with and without `--typed-functions`).  The typed and untyped problem of each (property, prover, repetition) ran simultaneously, each pinned to its own core of a 2-core machine, with the cores swapped between repetitions.  Up to 5 repetitions (only 1 if both encodings hit the limit in the first).  A run counts as solved only if `hs2fol cex` maps the answer back and GHC verifies it.  Times are wall-clock seconds of the prover process, median over the repetitions (an unsolved repetition counts as ∞).  Raw data: `results/timing/timing.json` (prover outputs kept for the first repetition only); script: `scripts/timing.py`.

13 of the 49 properties have function-typed arguments, so their typed and untyped problems differ.  For the other 36 the two problems are byte-for-byte identical: their timings measure only noise and serve as a control.

## Summary

| prover | problems | solved untyped | solved typed | total median time untyped | typed | geometric mean ratio typed/untyped (both solved) | faster: untyped / typed / tie |
|---|---|---|---|---|---|---|---|
| vampire (with function arguments) | 13 | 11 | 11 | 0.65 | 0.58 | 1.07 | 1 / 2 / 8 |
| twee (with function arguments) | 13 | 11 | 11 | 0.60 | 1.18 | 1.17 | 1 / 0 / 10 |
| E (with function arguments) | 13 | 11 | 11 | 5.51 | 47.6 | 0.88 | 1 / 2 / 8 |
| vampire (identical (control)) | 36 | 29 | 29 | 18.9 | 18.9 | 0.98 | 0 / 0 / 29 |
| twee (identical (control)) | 36 | 28 | 28 | 45.0 | 45.7 | 0.98 | 1 / 0 / 27 |
| E (identical (control)) | 36 | 26 | 26 | 0.69 | 0.73 | 0.98 | 1 / 0 / 25 |

Total median time: sum over the properties solved by both encodings.  Ratio > 1 means the typed encoding is slower.  Tie: difference ≤ max(0.05 s, 10%).

## Properties with function arguments

| property | expect | vampire untyped | vampire typed | twee untyped | twee typed | E untyped | E typed |
|---|---|---|---|---|---|---|---|
| `prop_map_comp` | none | – | – | – | – | – | – |
| `prop_map_comp_wrong` | counterexample | 0.11 | 0.11 | 0.06 | 0.03 | 0.01 | 0.01 |
| `prop_app_append` | none | – | – | – | – | – | – |
| `prop_app_append_wrong` | counterexample | 0.04 | 0.13 | 0.03 | 0.03 | 0.01 | 0.01 |
| `prop_drop_takeWhile` | counterexample | 0.02 | 0.01 | 0.05 | 0.06 | 0.01 | 0.01 |
| `prop_lcm_upt` | counterexample | 0.22 | 0.12 | 0.32 | 0.88 | 5.18 | 47.4 |
| `prop_eqopt1` | counterexample | 0.01 | 0.01 | 0.02 | 0.02 | 0.00 | 0.00 |
| `prop_eqopt2` | counterexample | 0.01 | 0.03 | 0.02 | 0.02 | 0.00 | 0.00 |
| `prop_eqopt3` | counterexample | 0.06 | 0.03 | 0.02 | 0.02 | 0.01 | 0.01 |
| `prop_eqopt4` | counterexample | 0.04 | 0.06 | 0.02 | 0.02 | 0.07 | 0.02 |
| `prop_eqopt5` | counterexample | 0.02 | 0.03 | 0.02 | 0.02 | 0.00 | 0.00 |
| `prop_eqopt6` | counterexample | 0.11 | 0.04 | 0.02 | 0.03 | 0.17 | 0.10 |
| `prop_map_add` | counterexample | 0.01 | 0.01 | 0.02 | 0.02 | 0.02 | 0.02 |

– = not solved within 60 s (in more than half of the repetitions); (k/n) = solved in k of n repetitions.

## Properties without function arguments (identical problems, control)

| property | expect | vampire untyped | vampire typed | twee untyped | twee typed | E untyped | E typed |
|---|---|---|---|---|---|---|---|
| `prop_rev_app` | none | – | – | – | – | – | – |
| `prop_rev_app_wrong` | counterexample | 0.05 | 0.05 | 0.03 | 0.02 | 0.01 | 0.01 |
| `prop_rev_rev` | none | – | – | – | – | – | – |
| `prop_rev_id` | counterexample | 0.01 | 0.01 | 0.02 | 0.02 | 0.00 | 0.01 |
| `prop_occurs_del1` | counterexample | 0.01 | 0.01 | 0.01 | 0.02 | 0.01 | 0.01 |
| `prop_occurs_del1_nonempty` | counterexample | 0.01 | 0.01 | 0.04 | 0.04 | 0.01 | 0.01 |
| `prop_occurs_del1_pos` | none | – | – | – | – | – | – |
| `prop_occurs_replace` | counterexample | 0.01 | 0.01 | 0.04 | 0.04 | 0.02 | 0.02 |
| `prop_occurs_replace_ok` | none | – | – | – | – | – | – |
| `prop_plant_mirror` | counterexample | 0.01 | 0.01 | 0.02 | 0.02 | 0.01 | 0.01 |
| `prop_plant_branch` | counterexample | 0.01 | 0.01 | 0.03 | 0.02 | 0.01 | 0.01 |
| `prop_inorder_root` | counterexample | 0.02 | 0.01 | 0.02 | 0.01 | 0.00 | 0.00 |
| `prop_hd_last` | counterexample | 0.01 | 0.01 | 0.02 | 0.03 | 0.01 | 0.00 |
| `prop_transpose_transpose` | counterexample | 0.24 | 0.25 | 5.72 | 5.88 | – | – |
| `prop_nth_sum` | counterexample | 0.11 | 0.09 | 0.06 | 0.05 | 0.02 | 0.02 |
| `prop_append_cons` | counterexample | 0.23 | 0.23 | 0.17 | 0.18 | – | – |
| `prop_take_suc1` | counterexample | 0.21 | 0.21 | 0.03 | 0.03 | 0.01 | 0.01 |
| `prop_take_suc2` | counterexample | 0.02 | 0.01 | 0.02 | 0.02 | 0.01 | 0.01 |
| `prop_sorted_remdups` | counterexample | 0.44 | 0.44 | 34.1 | 34.5 | 0.07 | 0.06 |
| `prop_sorted_transpose` | counterexample | 0.30 | 0.31 | 3.23 | 3.06 | 0.42 | 0.48 |
| `prop_splice` | counterexample | 0.24 | 0.24 | 1.18 | 1.53 | 0.04 | 0.04 |
| `prop_forall_nil` | counterexample | 0.01 | 0.01 | 0.01 | 0.01 | 0.00 | 0.00 |
| `prop_forall_nil_cons` | counterexample | 0.01 | 0.01 | 0.01 | 0.01 | 0.00 | 0.00 |
| `prop_forall_exists` | counterexample | 0.01 | 0.01 | 0.01 | 0.01 | 0.00 | 0.01 |
| `prop_mset_plus` | counterexample | 0.01 | 0.01 | 0.03 | 0.03 | 0.01 | 0.00 |
| `prop_mset_minus` | counterexample | 0.01 | 0.01 | 0.03 | 0.02 | 0.01 | 0.00 |
| `prop_mset_plus_minus` | counterexample | 0.01 | 0.01 | 0.03 | 0.02 | 0.01 | 0.00 |
| `prop_pythagoras` | counterexample | 16.9 | 16.9 | – | – | – | – |
| `prop_dlist_remove` | counterexample | 0.01 | 0.01 | 0.02 | 0.02 | 0.01 | 0.01 |
| `prop_dlist_insert` | counterexample | 0.01 | 0.01 | 0.02 | 0.02 | 0.01 | 0.01 |
| `prop_record_point` | counterexample | 0.01 | 0.01 | 0.01 | 0.01 | 0.00 | 0.00 |
| `prop_record_cpoint` | counterexample | 0.07 | 0.06 | 0.03 | 0.02 | 0.01 | 0.01 |
| `prop_false` | counterexample | 0.01 | 0.01 | 0.01 | 0.01 | 0.00 | 0.00 |
| `prop_hd_nil_neq` | none | – | – | – | – | – | – |
| `prop_hd_nil_eq` | none | – | – | – | – | – | – |
| `prop_hd_nil_eq2` | none | – | – | – | – | – | – |

– = not solved within 60 s (in more than half of the repetitions); (k/n) = solved in k of n repetitions.

## Observations

* **Coverage is the same.**  Each prover solves the same 11 of the 13
  properties with function arguments in both encodings (the other 2 are true).
  In the earlier benchmark run E missed `prop_lcm_upt` with the typed encoding
  in the default order (60.8 s, timeout); here, with a core to itself, it
  solves it in every repetition, but only after 45–50 s.
* **One large difference: `prop_lcm_upt`.**  E needs a median of 5.2 s
  untyped and 47.4 s typed (about 9× slower), Twee 0.32 s vs 0.88 s (2.8×).
  Vampire goes the other way: 0.22 s untyped vs 0.12 s typed.  The differences
  are consistent across all 5 repetitions.
* **Everything else is solved in well under a second with both encodings.**
  Some differences of a few tens of milliseconds are consistent across the
  repetitions (e.g. Vampire on `prop_app_append_wrong`: 0.04 s untyped vs
  0.13 s typed; on `prop_eqopt6`: 0.11 s vs 0.04 s), in both directions.
  At this scale they are not relevant in practice.
* **The control behaves as expected.**  On the 36 identical problems the
  medians agree to within a few percent (geometric-mean ratio 0.98 for every
  prover), so differences much larger than that on the 13 differing problems
  are due to the encoding.
* **Overall:** neither encoding is uniformly faster.  The only difference that
  matters in practice is `prop_lcm_upt` with E, where the untyped encoding is
  much faster.
