# Polymorphic `eq` on the Isabelle suite

`hs2fol translate --poly-eq` replaces the monomorphised instances of `==`
(`eqNat`, `eqList_Nat`, `eqBool`, `eqPoint`, ...) and of `/=` by one symbol
`eq` (`neq`) shared by all types.  The equations of the instances are merged
(duplicates removed):

```
eq(zero, zero) = true                 eq(nil, nil) = true
eq(zero, suc(Y)) = false              eq(nil, cons(Y, Ys)) = false
eq(suc(X), zero) = false              eq(cons(X, Xs), nil) = false
eq(suc(X), suc(Y)) = eq(X, Y)         eq(cons(X, Xs), cons(Y, Ys)) = opAnd(eq(X, Y), eq(Xs, Ys))
```

The equations stay left-linear and non-overlapping.  `eq` on constructors of
two different types (e.g. `eq(zero, nil)`) has no equation.  Everything else
is as in the main results: untyped function encoding, the default
(bottom-up) axiom order, 60 s.  The run also contains 3 shuffled orders per
property; the figures below use the default order only.  Results:
`results/isabelle_polyeq/` (`provers.json`, `literal.json`).  Baseline: the
main untyped run with monomorphic `eq` (`results/isabelle/`).

`literal.json` (both directories, `scripts/literal_check.py`, command
`hs2fol check`) type-checks every answer *as the prover gave it*, before any
repair.  The check uses Hindley–Milner inference over constructors, closures,
builders and `app`.  Every occurrence of an answer variable gets its own type,
so that a variable shared between positions of different types
(`a = suc(X1)`, `b = cons(zero, X1)`) is reported separately.

## Summary (default order, 49 properties × 3 provers = 147 runs)

| | monomorphic `eq` | polymorphic `eq` |
|---|---|---|
| prover answers | 116 | 116 |
| … verified counterexamples | 116 | 89 |
| … **not repairable** (ill-typed where the property inspects) | 0 | **27** |
| literally ill-typed answers | 9 | 28 |
| … of which repaired and verified | 9 | 1 |
| answers with a variable occurring more than once | 0 | 0 |
| answers with a variable shared at different types | 0 | 0 |
| answers to the 9 true properties | 0 | 0 |

Verified counterexamples per prover, of the 40 falsifiable properties:

| prover | monomorphic | polymorphic | polymorphic: unrepairable answer instead |
|---|---|---|---|
| Vampire | 40 | 27 | 13 |
| Twee | 39 | 31 | 7 |
| E | 37 | 31 | 7 |

**Falsifiable properties solved by at least one prover: 40 of 40 with
monomorphic `eq`, 34 of 40 with polymorphic `eq`.**  For the 6 unsolved
ones (`prop_eqopt3`, `prop_eqopt4`, `prop_eqopt6`, `prop_forall_exists`,
`prop_record_cpoint`, `prop_splice`), all three provers give an answer that
uses values of the wrong type where the property inspects them.

## Observation 1: ill-typed witnesses

These occur with both encodings, but they are of different kinds.

* **Monomorphic `eq`.**  All 9 literally ill-typed answers are ill-typed
  only in positions the property does not inspect, or only through a
  function argument (`prop_eqopt3/4/6`, `prop_transpose_transpose`).  The
  repair turns all of them into verified counterexamples.
* **Polymorphic `eq`.**  The provers now use `eq`'s equations for one type
  on values of another type.  The computation then *inspects* the wrong
  constructor, so no well-typed counterexample corresponds to the answer.
  Examples (default order):

| property | prover | answer | why it works in FOL |
|---|---|---|---|
| `prop_forall_exists xs ys = xs === ys` (`[Nat]`) | all three | `xs = zero`, `ys = suc(X)` | `eq(zero, suc(X)) = false` is a *Nat* equation |
| `prop_take_suc2 i xs` | Vampire, Twee | `i = zero`, `xs = cons(nil, X)` | the list element `nil` (at type `Nat`) is compared with `eq` |
| `prop_splice xs ys zs` (`[Nat]`) | all three | e.g. Twee `xs = [zero, true]`, `ys = zs = [false]` | Booleans in `Nat` lists, compared by the `Bool` equations |
| `prop_record_cpoint r r'` | all three | e.g. E `r = cPoint(red,red,red)`, `r' = cPoint(red,red,green)` | colours in the `Nat` fields |
| `prop_eqopt3` | Vampire, Twee | `f = (suc(nil) :)`, `y = nil`, `zz = suc(nil)`, `zzs = nil` | the antecedent compares `suc(nil)` with `suc(nil)`, which reduces to `eq(nil, nil) = true`: a list equation decides a `Nat` |
| `prop_map_add m1 m2 k v` | Vampire | `k = v = nothing` (both `Nat`) | `Maybe` values where `Nat`s are expected, compared by the `Maybe` equations |

The repair reports these as `ILL-TYPED`, e.g. "a value Zero(...) of type Nat
is used where a value of type [Nat] is expected".  Since a prover stops at
its first answer, a property for which the first answer is of this kind
counts as unsolved, even though a genuine counterexample exists.  This
accounts for the drop in the table above.  In addition, Twee loses
`prop_sorted_remdups` (39 s → timeout), and E now gives an ill-typed answer
for `prop_append_cons`, where it previously timed out.

## Observation 2: variables shared between positions of different types

Not observed: in neither run does any answer contain a variable more than
once, let alone at two different types (0 of 116 answers in each run; the
same holds for the shuffled orders).

This is what the encoding predicts.  An answer variable stands for a part of
the input that the derivation left open.  The same variable appears in two
positions only if the derivation had to make those two parts *identical*,
which requires an equation whose left-hand side uses a variable twice
(non-left-linear), such as `eq(X, X) = true`.  All equations generated by
hs2fol, including the merged polymorphic `eq`, are left-linear: they match
constructors and never compare two subterms for syntactic identity.  A
shared variable such as `a = suc(X1)`, `b = cons(zero, X1)` therefore points
to an encoding with a non-linear equation, e.g. a reflexivity axiom for a
polymorphic `eq`.
