# Function arguments: from prover answers back to Haskell values

This document specifies how `hs2fol cex` turns a prover's answer into Haskell
values when the property has function-typed arguments, for well-typed and
ill-typed answers alike.  The implementation is `src/HS2FOL/Repair.hs`.

## 1. Background: how function arguments are encoded

A property `prop :: (Nat -> [Nat]) -> Nat -> ... -> Bool` is translated to
first-order equations and the conjecture

```
?[F, Y, ...]: prop(F, Y, ...) = false
```

Functions are defunctionalised: a function value is a first-order term
(a *closure*) and application is the binary symbol `app`.  In the default
(untyped) encoding the closures available to a prover are

| closure | meaning | equation |
|---|---|---|
| `f_paK(X1..XK)` | a program function `f` applied to `K` arguments so far | `app(f_paK(..), Y) = f_paK+1(.., Y)` or the call `f(.., Y)` |
| `C_paK(...)` (e.g. `cons_pa0`, `suc_pa0`) | a constructor applied to `K` arguments | `app(cons_pa1(X), Y) = cons(X, Y)` |
| `lamN(...)` | a lambda of the program | its body |
| `fn_const(V)` | `\_ -> V` | `app(fn_const(V), X) = V` |
| `fn_id` | `\x -> x` | `app(fn_id, X) = X` |
| `fn_case_T(B1, .., Bn)` | `\x -> case x of { C1 .. -> B1 ..; ... }` | one equation per constructor of `T` |

The encoding has no types.  A prover may therefore instantiate a variable `F`
that stands for a `Nat -> [Nat]` function with a closure of another type, and
pass `app` an argument of the wrong type.  Every such answer still describes a
genuine computation of the rewrite system: the equations are an orthogonal
constructor system, so a derivation of `prop(...) = false` is an evaluation.
It is only the *answer*, read literally, that may not be a Haskell value.

(`--typed-functions` selects an alternative encoding with typed function
codes `fn_T(C)` and per-type `eval_T`; its answers are mapped back by the same
procedure.)

## 2. The problem

Example, `prop_eqopt3` from `benchmarks/isabelle/Isabelle.hs`:

```haskell
prop_eqopt3 :: (Nat -> [Nat]) -> Nat -> Nat -> [Nat] -> Property
prop_eqopt3 f y zz zzs = f y == zz : zzs ==> (zz == 0 && zzs == [])
```

E answers `[[app(cons_pa0,suc(zero)), nil, suc(zero), nil]|_]`, i.e.

```
f = (1 :)     -- puts its Nat argument in the tail (a list position)
y = []        -- a list where a Nat is expected
zz = 1, zzs = []
```

The computation `f y = 1 : [] = [1]`, `[1] == [1]`, `1 == 0 = False` is
correct, but GHC rejects the values.

Replacing the ill-typed parts with `⊥` (`f = \_ -> 1 : undefined`) is not
enough: the antecedent compares the tail of `f y` with `[]`, the
comparison forces `undefined`, and the property crashes instead of returning
`False`.  The fact "the tail is `[]`" was supplied only by the ill-typed `y`.
So the back-mapping must keep what the computation *inspected*, and must not
depend on how an ill-typed function body produced it.

## 3. Specification

Input: the problem file (equations and metadata: the property's parameters
and their Haskell types) and the prover output.  Vampire's definitions
(`sF1 = ...`) are expanded first.  Free variables in the answer (Twee/E
`X1`, Vampire `∀X0.`) stay free.

### 3.1 Evaluate the property on the answer

The term `prop(a1, ..., an)` is evaluated **lazily** with the problem's own
equations, as a graph (shared nodes), to weak head normal form.

* A function chooses its equation by matching constructor patterns; an
  argument position is evaluated (to its outer constructor) exactly when
  some equation has a constructor pattern there.  Positions with variable
  patterns are not evaluated.  This is GHC's lazy pattern matching; e.g.
  `implies(false,P)=true, implies(true,P)=P` evaluates its antecedent but not
  `P` until needed, `opAnd(false, Q) = false` never evaluates `Q`.
* Every node that is evaluated in order to choose an equation is **marked
  demanded**.
* The result must be the constructor `false`.  Otherwise the answer is
  rejected (`ILL-TYPED: the answer does not evaluate the property to False`).
  An evaluation budget (2,000,000 steps) guards against non-termination.

### 3.2 Function arguments are observed, not trusted

Every argument `ai` whose type is a function type is wrapped as an
**observed function**: it keeps the prover's term (to compute results) but
gets an identity `k`.  Function-typed positions inside data (e.g. a list of
functions) are wrapped lazily when that data is evaluated.

When the evaluation (in marked mode) reaches `app(F_k, a)`:

1. the call is **recorded** as a pair (input node `a`, output node `o`) for
   function `k`;
2. `o` is a **copy** of `app(prover-term, a)`.  The copy evaluates to the
   same value, but the work of computing it is done **unmarked**, and each
   part of the result is again a copy.  Inspecting `o` marks `o`, never the
   nodes that the prover's body used to build it;
3. if the result type is again a function type (curried functions), `o` is a
   new observed function, and its calls are recorded in turn.

Calls made *inside* the unmarked computation of a copy (e.g. a call of `f`
inside the body that the prover chose for `g`) are not recorded: they belong
to the prover's function body, which the reconstruction discards.

**Why a copy.**  The marks decide what survives (3.4).  After
reconstruction, the value of `f y` is supplied by `f`'s rebuilt result, not
by `y` and not by `f`'s old body.  Inspections of `f y` must therefore be
charged to `f`'s result.  Without the copy:

* in `prop_eqopt3`, the tail of `f y` *is* the node `y`; inspecting it would
  mark `y`, which is then read back at type `Nat`, finds `[]`, and the answer
  would be rejected as ill-typed;
* in `prop_map_comp_wrong` (section 5.3) a well-typed answer would be
  rejected because the inspections inside `g`'s old body make `f` look as if
  it returned two different results, which forces `g` on an input where the
  prover left its value undetermined.

The copy never changes the computation; only the attribution of marks.

### 3.3 Dispatch: when the inputs of a function matter

After evaluation, for each observed function with two or more recorded
calls, the results are read back (3.4).  If they are all equal, the inputs
are irrelevant.  If they differ, the rebuilt function must distinguish its
inputs, so the inputs of all its calls are **forced completely, in marked
mode** (they are now inspected by the reconstructed program).  This may
record new calls; the step is repeated until no new calls appear.

An input that is forced here is subject to the same type check as any other
inspected value.  An ill-typed input that a dispatching function needs makes
the answer `ILL-TYPED`.

### 3.4 Read back at Haskell types

Each argument is read back at its declared type:

| node | result |
|---|---|
| not demanded | `⊥` (printed `undefined`) |
| demanded constructor `C(x1..xn)`, `C` a constructor of the expected type `T` | `C v1 .. vn`, each field read back at its field type (instantiated for `T`'s parameters) |
| demanded constructor of another type | **ill-typed**: `a value C(...) of type D is used where a value of type T is expected` |
| demanded free answer variable or stuck term | **ill-typed**: `the property inspects a value that the answer does not determine: the unconstrained answer variable X1 at type T` |
| observed function, no recorded calls | `⊥` |
| observed function with calls `(a1,o1) .. (am,om)` | each `oi` read back at the result type; each `ai` at the argument type; then: |
| – all results equal to `r` | `\_ -> r` |
| – results differ | `\x -> case x of { p1 -> r1; ...; _ -> undefined }` |
| non-function closure where a function is expected, or a function value demanded at a non-function type | ill-typed |

In a `case` table the patterns are the read-back inputs, with `⊥` parts
printed as `_`; the first entry for each input is kept.

Consequences:

* **Uninspected parts are never type-checked.**  They become `⊥`, so their
  values do not matter.  This is the case for `y = []` in `prop_eqopt3`.
* **Inspected parts are always type-checked.**  The reconstruction succeeds
  only if every value the computation looked at has the right type.
* **A function's old body is never used.**  Its ill-typed use of an argument
  (`(1 :)` on a `Nat`) disappears; what remains is a table of the results the
  property saw, checked at the result type.

### 3.5 Output and verification

`hs2fol cex` prints the partial counterexample (`HS2FOL-CEX`, with
`undefined`) and a total one (`HS2FOL-CEX-TOTAL`, every `⊥` replaced by a
default value of its type: `0`, `[]`, `False`, the first constructor, ...;
a table's `_ -> undefined` becomes `_ -> default`).  Both are compiled with
GHC together with the property's module and checked with QuickCheck's `once`
(so `Bool` and `Property` properties both work): the property must evaluate
to `False` without an exception and, for `==>`, with a true antecedent.
`HS2FOL-VERIFY: VERIFIED` means both checks passed.  If reconstruction fails
the tool prints `HS2FOL-RESULT: ILL-TYPED <reason>` and exits with code 4.

### 3.6 Why the result is a counterexample

1. The reconstructed values agree with the prover's answer on every
   inspected position, and the rebuilt functions return, on every recorded
   call, a value that agrees with the recorded result on every inspected
   position.  Hence evaluating the property in Haskell makes the same
   pattern-matching choices as the evaluation in 3.1 and reaches `False`.
2. Positions that were never inspected are `⊥`; by laziness the Haskell
   evaluation never forces them.
3. By monotonicity, replacing any `⊥` by a total value cannot change a
   defined result, so the total version is also a counterexample.

This argument explains why verification should succeed; the GHC check is
what the tool relies on.

## 4. Results on the Isabelle suite

`results/isabelle`, untyped encoding, E / Vampire / Twee, default order plus
3 shuffled axiom orders (507 runs):

* 464 prover answers; **464 reconstructed and verified, 0 ill-typed**; no
  answers for the 9 true properties.
* 372 answers contain `undefined` (parts of the input that do not matter).
* Without the copy of 3.2 (experiment: an observed call returns the
  prover's result node itself), 33 answers fail: all 12 of `prop_eqopt3`,
  all 12 of `prop_eqopt6`, 8 of `prop_eqopt4` (ill-typed via the argument
  passed through `f`) and E's answer to `prop_map_comp_wrong` in shuffled
  order s0 (undetermined variable).  In `prop_eqopt1/2`, `prop_map_add`,
  `prop_lcm_upt` the copy is not needed for success but gives more general
  counterexamples (e.g. `k = undefined` instead of `k = 0`).

## 5. Worked examples

### 5.1 Ill-typed answer: `prop_eqopt3` (E)

Evaluation of `prop_eqopt3(F, Y, Zz, Zzs)` with
`F = app(cons_pa0, suc(zero))`, `Y = nil`, `Zz = suc(zero)`, `Zzs = nil`:

1. `implies(eqList_Nat(app(F,Y), cons(Zz,Zzs)), C)`: `implies` matches its
   first argument, so the `eqList_Nat` call is evaluated; it matches both
   arguments.
2. `app(F,Y)` is recorded as call #1 of `f` (input `Y`); the output is the
   copy `R = cons(1, Y′)` (`Y′`: a copy of `Y`).  `R`'s `cons` is marked.
3. `eqList_Nat(cons(1,Y′), cons(Zz,Zzs)) = opAnd(eqNat(1,Zz), eqList_Nat(Y′,Zzs))`.
   `eqNat` marks `R`'s head `suc(zero)` and `Zz = suc(zero)`: `true`.
4. `eqList_Nat(Y′, Zzs)` marks `Y′ = nil` (part of `R`, **not** `Y`) and
   `Zzs = nil`: `true`.
5. `implies(true, C) = C = opAnd(eqNat(Zz, zero), ...) = false`.

Read back: `zz = 1`, `zzs = []` (inspected, types correct); `y` not demanded,
so `undefined`; `f` has one call with result `cons(suc(zero), nil)` checked at
`[Nat]`, so `f = \_ -> [1]`.

```
HS2FOL-CEX: prop_eqopt3 (\_ -> [1]) (undefined) (1) ([])
HS2FOL-CEX-TOTAL: prop_eqopt3 (\_ -> [1]) (0) (1) ([])
HS2FOL-VERIFY: VERIFIED (the property evaluates to False)
```

### 5.2 Different results: `prop_lcm_upt` (Vampire)

```haskell
prop_lcm_upt f i n m = i < n - m ==> f (lcmN m i) === map f (upt m n) !! i
```

`f` is called on two different inputs and the property sees two different
results, so the rebuilt function dispatches on its argument:

```
prop_lcm_upt (\hs2fol_x -> case hs2fol_x of { (Suc Zero) -> Suc undefined; Zero -> 0; _ -> undefined })
             (0) (Suc (Suc undefined)) (1)
```

### 5.3 Well-typed answer that needs the copy: `prop_map_comp_wrong` (E, order s0)

```haskell
prop_map_comp_wrong f g xs = map g (map f xs) === map (f . g) xs
```

E answers `[[suc_pa0, fn_case_Nat(X1,fn_id), cons(zero,nil)]|_]`, i.e.
`f = Suc`, `g = \n -> case n of { 0 -> X1; Suc m -> m }` with `X1` left
free, `xs = [0]`.  The answer is well-typed.

* `map` matches `xs`: its `cons` is marked.
* The heads compared are `g (f x0)` and `(f . g) x0`.  `g (f x0)` is recorded
  as call #1 of `g`; its copy is computed unmarked from E's body:
  `f x0 = suc(x0)` (not recorded: it is inside `g`'s old body), the `suc`
  branch returns `x0 = 0`.  `eqNat` marks the copy's `zero`.
* `(f . g) x0 = f (g x0)` is recorded as call #1 of `f`; its copy
  `suc(g x0)` is inspected only at `suc`; `g x0` is never evaluated.
* `eqNat(zero, suc(_)) = false`.

Read back: `xs = undefined : undefined`, `g = \_ -> 0`,
`f = \_ -> Suc undefined`.  In Haskell, `[g (f ⊥)] == [f (g ⊥)]` is
`[0] == [Suc ⊥]`, i.e. `False`.  Verified.

Without the copy, `f x0` inside `g`'s body would be recorded as a call of `f`
with result `Suc 0` (and `xs`'s head marked), the other call gives `Suc ⊥`,
the differing results trigger dispatch (3.3), forcing `g x0` with `x0 = 0`,
which returns the free `X1`: "the property inspects a value that the answer
does not determine".

## 6. Limitations

* An answer is reported as ill-typed when the property itself inspects a
  value of the wrong type at a non-function position (e.g. if `y :: Nat`
  were compared with a number but holds `[]`), or when a dispatching
  function needs such an input.  No well-typed counterexample is derived from
  such an answer.  This did not occur in the Isabelle suite.
* Dispatch forces the inputs completely, not only as far as needed to tell
  them apart; this can mark more than necessary and make a table less
  general than possible (and, in principle, hit an undetermined part of an
  input).
* Results are compared as read-back partial values; two results that differ
  only in parts the property did not inspect are already equal (both `⊥`).
