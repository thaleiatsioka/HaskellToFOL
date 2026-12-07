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

Everything else is as in the main results: untyped function encoding,
bottom-up order, default order plus 3 shuffled orders, 60 s.  To map an
answer back, `hs2fol cex --rules P` evaluates the property with the
equations of the ordinary translation `P`, i.e. with Haskell's `==`.  Before
that, every free variable of the answer is replaced by a default value of
its type, the same value at every occurrence.  Variables whose occurrences
have incompatible types stay free.  Disjunctive answers are tried
alternative by alternative.

Results: `results/isabelle_logicaleq/` (`provers.json`, `literal.json`;
`problems_rules/` holds the equation problems used for mapping back).

## Summary (507 runs)

| | `eq` per type (main results) | polymorphic `eq` | logical `=` |
|---|---|---|---|
| answers with a witness | 464 | 459 | 333 |
| … verified counterexamples | 464 | 366 | 183 |
| … rejected (no well-typed counterexample) | 0 | 93 | 150 |
| answers for the 9 **true** properties | 0 | 0 | **6** (all rejected) |
| literally ill-typed answers | 36 | 101 | 149 |
| answers with a shared variable | 0 | 0 | 81 |
| … variable shared at incompatible types | 0 | 0 | **2** |
| disjunctive answers (`[(A|B)|_]`) | 0 | 0 | 51 |
| proofs without a witness (Twee) | 0 | 0 | 80 |

Verified counterexamples, default order, of the 40 falsifiable properties:

| prover | `eq` per type | polymorphic `eq` | logical `=` |
|---|---|---|---|
| Vampire | 40 | 27 | 21 |
| E | 37 | 31 | 24 |
| Twee | 39 | 31 | 2 |

Twee handles unit equalities.  With the clausified conjecture and the
injectivity axioms it only *proves* the conjecture (it reports "Theorem"
without a witness, in 80 runs), and it gives up on the 16 problems that have a non-Horn clause
(the axiom `X = Y | eq(X, Y) = false`, or a disjunction from the
property).

## Observation 1: ill-typed and unsound witnesses

With logical equality, any two terms can be compared, so there is no
barrier against values of the wrong type.  All 150 rejected answers fail for
the same reason: under Haskell's `==` the comparison gets stuck on a
value of the wrong type.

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
  from at least one of them, but the proof does not say which.  51 answers
  are disjunctive.  Seven of them yield a verified counterexample through
  one of their alternatives.

All six answers for true properties (`prop_hd_nil_neq/eq/eq2`, Vampire and
E) are of the last two kinds, and all are rejected by the mapping back.
None of the 333 answers produced a wrong verified counterexample.

## Observation 2: a variable shared between positions of different types

This now occurs.  An equation in the antecedent can be satisfied by
*unification*: the prover makes two parts of the input syntactically equal
by giving them the same variable.  81 answers share a variable.  In 45 of
them the variable occurs in arguments of different declared types.  Most of
these are harmless, e.g. `prop_append_cons` (Vampire):
`ys = cons(X0, …)`, `x = X0` shares `X0` between an element of `ys` and `x`,
both `Nat`.  These are verified after instantiating `X0 := 0` (26 of the
45).

Twice the shared variable is used at **incompatible** types, exactly as in
your example.  `prop_eqopt3`, E, shuffled orders s0 and s2:

```
prop_eqopt3 f y zz zzs = f y == zz : zzs ==> zz == 0 && zzs == []

f   = app(cons_pa0, suc(X1))     -- (suc(X1) :)
y   = X2                         -- y :: Nat
zz  = suc(X1)
zzs = X2                         -- zzs :: [Nat]
```

`f y = suc(X1) : X2` equals `zz : zzs` by making `y` and `zzs` the same
variable `X2`, although `y :: Nat` and `zzs :: [Nat]`.  The conclusion
`zz = zero` is false by distinctness.  No single value of `X2` has both
types, and the property inspects both occurrences.  So the answer is
rejected.

In E's default-order answer the variables `X1, X2` are shared between
`y = cons(X1, X2)` (itself a list at type `Nat`) and `zzs = cons(X1, X2)`.
This one is repaired: `y` is not inspected after `f` is rebuilt.

## Why the `eq` encodings do not produce these

With `eq` given by left-linear constructor equations, a proof is a
computation.  A comparison only succeeds by matching constructors, and an
undefined expression such as `head(nil)` has no equation.  Logical equality
adds reflexivity (`t = t` for *any* `t`), unification of arbitrary terms
(shared variables) and classical reasoning by cases (disjunctive answers).
None of these corresponds to evaluation in Haskell.
