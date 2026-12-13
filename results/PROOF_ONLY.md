# Proving that a counterexample exists vs. finding it

Counterexamples found (witness mapped back and verified in GHC), or, in
the "no answers" rows, conjectures proved without a witness.  Denominators
are the properties that have a counterexample.  All runs use 60 s, the
current encoding (`--guards aux`) and the bottom-up order.  Isabelle numbers
are for the default order.

| configuration | Isabelle (40) | BST (92) |
|---|---|---|
| Vampire | 40 | 63 |
| Vampire, LPO | 40 | 61 |
| Twee | 39 | 50 |
| E `--auto` | 37 | 56 |
| E, LPO, E's own ranking | 37 | 60 |
| E, LPO, Haskell ranking | 40 | 38 |
| *Vampire, no answers (proof only)* | *40* | *73* |
| *E `--auto`, no answers* | *39* | *66* |
| *E, LPO, Haskell ranking, no answers* | *40* | *66* |

"No answers" means without `--question_answering plain` (Vampire) or without
`--conjectures-are-questions --answers=1` (E).  A proof then shows only that
a counterexample exists, not what it is.  None of the proof-only runs
proved a conjecture for which no counterexample exists.

* **Vampire**: without question answering it proves 10 more BST pairs
  than it answers (73 vs 63) and loses none.  It is also faster on the
  pairs found both ways (median 1.06 s → 0.26 s).  The extra pairs are the
  union bugs (v7/v8 `prop_UnionPost`, `prop_FindUnion`, v7 `prop_InsertUnion`,
  `prop_UnionInsert`, `prop_UnionDeleteInsert`, in 30–39 s), v1
  `prop_InsertCompleteForDelete` (0.39 s), v6 `prop_InsertCompleteForUnion`
  (1.14 s) and v6 `prop_UnionUnionAssoc` (33 s).  On Isabelle there is no
  difference.
* **E `--auto`**: 66 proofs vs 56 answers on BST (10 more, 1 lost), 39 vs 37
  on Isabelle.
* **Twee** has no separate answer-extraction mode.  It proves an existential
  goal by finding the instance, so every proof comes with its witness.  In
  all our runs Twee never reported a proof without a witness.
* Over all configurations tried so far (including E `--auto-schedule` and
  conditional guards), 74 BST pairs have been answered with a verified
  counterexample and 78 have been proved.  Four have been proved but
  never answered: v1 `prop_InsertCompleteForDelete`, v6
  `prop_InsertCompleteForUnion`, v6 `prop_UnionModel` and v6
  `prop_UnionUnionAssoc`.

Results: `results/proof_only/` (`scripts/proof_only.py`), together with the
earlier runs in `results/hts_guards/`, `results/hts_analysis/lpo/` and
`results/e_precedence/`.
