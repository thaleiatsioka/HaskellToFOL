# Logical equality (`=`) instead of an `eq` function

`hs2fol translate --logical-eq` removes the equality functions:

* **In the property**, `==` / `===` become TPTP's `=` (`<=>` between Boolean
  formulas), `/=` becomes `!=`, and `==>`, `&&`, `||`, `not` become
  connectives.  Any other Boolean term `b` becomes `b = true`.  The
  conjecture is `?[X..]: ~(formula)`, e.g.

  ```
  fof(prop_eqopt3, conjecture, ?[F, Y, Zz, Zzs]:
      ~((app(F, Y) = cons(Zz, Zzs)) => ((Zz = zero) & (Zzs = nil)))).
  ```

* **Where `==` is a value inside other functions** (`elem`, `filter (== x)`,
  …), it is a function `eq` defined by logical equality:
  `eq(X, X) = true` and `X = Y | eq(X, Y) = false`.  This is needed in 15
  of the 49 problems.

* **Free-constructor axioms** are added: constructors are pairwise distinct
  (`suc(X) != zero`, `false != true`, …) and injective
  (`suc(X) = suc(Y) => X = Y`).  Without them no disequality is provable,
  since every axiom holds in a one-element model.

Everything else is as in the main results: untyped function encoding, the
default (bottom-up) axiom order, 60 s.  The run also contains 3 shuffled
orders per property; the figures below use the default order only.  To map an
answer back, `hs2fol cex --rules P` evaluates the property with the
equations of the ordinary translation `P`, i.e. with Haskell's `==`.  Before
that, every free variable of the answer is replaced by a default value of
its type, the same value at every occurrence.  Variables whose occurrences
have incompatible types stay free.  Disjunctive answers are tried
alternative by alternative.

Results: `results/isabelle_logicaleq/` (`provers.json`, `literal.json`;
`problems_rules/` holds the equation problems used for mapping back).

## Summary (default order, 147 runs)

| | `eq` per type (main results) | polymorphic `eq` | logical `=` |
|---|---|---|---|
| answers with a witness | 116 | 116 | 88 |
| … verified counterexamples | 116 | 89 | 47 |
| … rejected (no well-typed counterexample) | 0 | 27 | 41 |
| answers for the 9 **true** properties | 0 | 0 | **6** (all rejected) |
| literally ill-typed answers | 9 | 28 | 40 |
| answers with a shared variable | 0 | 0 | 20 |
| … shared between arguments of different types | 0 | 0 | 11 |
| … shared at incompatible types | 0 | 0 | 0 |
| disjunctive answers (`[(A|B)|_]`) | 0 | 0 | 16 |
| proofs without a witness (Twee) | 0 | 0 | 22 |

Verified counterexamples of the 40 falsifiable properties:

| prover | `eq` per type | polymorphic `eq` | logical `=` |
|---|---|---|---|
| Vampire | 40 | 27 | 21 |
| E | 37 | 31 | 24 |
| Twee | 39 | 31 | 2 |
| at least one prover | 40 | 34 | 30 |

Twee handles unit equalities.  With the clausified conjecture and the
injectivity axioms it often only *proves* the conjecture (it reports
"Theorem" without a witness, in 22 runs), and it gives up on the 16 problems that have a non-Horn clause
(the axiom `X = Y | eq(X, Y) = false`, or a disjunction from the
property).

## Observation 1: ill-typed and unsound witnesses

With logical equality, any two terms can be compared, so there is no
barrier against values of the wrong type.  All 150 rejected answers fail for
the same reason: evaluated with Haskell's `==`, the property gets stuck
(on a value of the wrong type, or on an undefined expression such as
`head []`).

* **Wrong types compared by `=`**:
  * `prop_forall_exists xs ys = xs === ys` (`[Nat]`): E answers
    `xs = false`, `ys = true`, and Vampire answers `xs = true`,
    `ys = false`.  `false != true` is an axiom.
  * `prop_eqopt3`: Vampire answers `zzs = false` (a `Bool` for a `[Nat]`).
* **Witnesses that are not values.**  `prop_hd_nil_neq xs x = xs == [] ==>
  head xs /= x` is **true** in Haskell (`head []` is undefined).  Vampire
  and E answer `xs = nil`, `x = head(nil)`.  With logical equality,
  `head(nil) = head(nil)` holds by reflexivity, so the conclusion is false.
  The witness is an undefined expression, not a value.  The `eq` encodings
  cannot do this, because `eqNat(head(nil), X)` has no equation.
* **Non-constructive (disjunctive) witnesses.**  `prop_hd_nil_eq xs x = xs ==
  [] ==> head xs === x` is also true in Haskell.  Vampire answers
  `x = false` *or* `x = true`, and E answers `x = cons(X1,X2)` *or*
  `x = nil`.  Since the two constants are distinct, `head(nil)` must differ
  from at least one of them, but the proof does not say which.  16 answers
  are disjunctive.  Two of them yield a verified counterexample through one
  of their alternatives.

All six answers for true properties (`prop_hd_nil_neq/eq/eq2`, Vampire and
E) are of the last two kinds, and all are rejected by the mapping back.
None of the 88 answers produced a wrong verified counterexample.

## Observation 2: a variable shared between positions of different types

Shared variables now occur.  An equation in the antecedent can be satisfied
by *unification*: the prover makes two parts of the input syntactically
equal by giving them the same variable.  20 answers share a variable.  In 11
of them the variable occurs in arguments of different declared types.

* **Harmless sharing**, e.g. `prop_append_cons` (Vampire):
  `ys = cons(X0, …)`, `x = X0` shares `X0` between an element of `ys` and
  `x`, both `Nat`.  7 of the 11 are verified after instantiating `X0 := 0`.
* **Sharing between an ill-typed argument and another argument**,
  `prop_eqopt3` (E):

  ```
  prop_eqopt3 f y zz zzs = f y == zz : zzs ==> zz == 0 && zzs == []

  f   = app(cons_pa0, X3)              -- (X3 :)
  y   = app(app(cons_pa0, X1), X2)     -- X1 : X2, a list where a Nat is expected
  zz  = X3
  zzs = app(app(cons_pa0, X1), X2)     -- X1 : X2
  ```

  `f y = X3 : (X1 : X2)` equals `zz : zzs` because `y` and `zzs` are the
  same term.  `X1` and `X2` thus occur in `y :: Nat` and in `zzs :: [Nat]`.
  Inside `y` they have no meaningful type, since `y` itself is a list.  The
  repair rebuilds `f` from its call (`f = \_ -> [0, 0]`), so `y` is not
  inspected, and the answer is verified.

**A variable used at incompatible types** (your example: `a = suc(X1)`,
`b = cons(zero, X1)`) does not occur in the default order.  It did occur in
the shuffled orders of the same run, in E's answer to `prop_eqopt3` (orders
s0 and s2): `y = X2`, `zzs = X2` with `y :: Nat`, `zzs :: [Nat]`, and
`f = (suc(X1) :)`, `zz = suc(X1)`.  `f y = suc(X1) : X2` equals `zz : zzs`
by sharing `X2`.  No value of `X2` has both types, and both occurrences are
inspected, so that answer was rejected.

## Why the `eq` encodings do not produce these

With `eq` given by left-linear constructor equations, a proof is a
computation.  A comparison only succeeds by matching constructors, and an
undefined expression such as `head(nil)` has no equation.  Logical equality
adds reflexivity (`t = t` for *any* `t`), unification of arbitrary terms
(shared variables) and classical reasoning by cases (disjunctive answers).
None of these corresponds to evaluation in Haskell.
