# hs2fol — counterexamples for Haskell properties from first-order provers

`hs2fol` translates a well-behaved subset of Haskell into first-order logic
(TPTP FOF), so that saturation provers (E, Vampire, Twee) can search for
counterexamples to QuickCheck-style properties.  A second command maps the
prover's answer back to concrete Haskell values and checks with GHC that the
property really evaluates to `False` on them.

```
hs2fol translate File.hs -o out/          # one out/prop_x.p per property
vampire out/prop_x.p --mode casc --question_answering plain --proof tptp > v.out
hs2fol cex out/prop_x.p v.out             # map back + verify in GHC
```

```
Counterexample for prop_hd_last (from vampire):
  xs = [1, 0]
  x = 0
HS2FOL-CEX: prop_hd_last ([1, 0]) (0)
HS2FOL-VERIFY: VERIFIED (the property evaluates to False)
```

Benchmark results, compared with QuickCheck:

* the Isabelle Quickcheck examples: [`results/REPORT.md`](results/REPORT.md)
* the binary search trees of Hughes, "How to Specify It!" (44 properties ×
  correct implementation + 8 bugs): [`results/HTS_REPORT.md`](results/HTS_REPORT.md),
  and the same suite with trees built from insertion lists instead of
  `valid t ==>` preconditions: [`results/HTS_GEN_REPORT.md`](results/HTS_GEN_REPORT.md)

## Building

Only GHC and a few Debian/Ubuntu packages are needed (no Hackage access):

```
apt-get install ghc libghc-src-exts-dev libghc-quickcheck2-dev
make                      # produces bin/hs2fol
```

The provers: E ≥ 3.0 (`eprover`), Vampire ≥ 4.9 (`vampire`) and Twee
(`twee`) must be on the `PATH` for the benchmark scripts.  Note that the E
package in Ubuntu 24.04 is a debug build that crashes; build E from source.
Twee is built from its git repository (it needs `jukebox`, `minisat`
bindings and `symbol`); see `scripts/INSTALL-provers.md`.

## The translated language

Supported: pure top-level functions defined by pattern matching (with
guards, `where`, `let`, `if`, `case`), recursive and parameterised
datatypes (including records), lambdas, sections, partial application,
higher-order functions, list literals and list comprehensions, type
classes with instances (also `deriving (Eq, Ord)`), local modules
(`import M` loads `M.hs` from the same directory; other imports such as
`Test.QuickCheck` are ignored), numeric literals at type `Nat`.

`Int` is kept abstract (it has no definitions); use `Nat`
(`lib/Nat.hs`: `data Nat = Zero | Suc Nat` with `Num`/`Ord` instances and
`Nat` versions of `length`, `!!`, `take`, `drop`, `replicate`).

Properties are top-level functions whose name starts with `prop`, of type
`... -> Bool` or `... -> Property`.  QuickCheck's `==>` and `===` are
understood (`==>` becomes the function `implies`).

## The translation

* `=` is logical equality.  Every function becomes one equation per case;
  there are **no axioms for datatypes** (no distinctness, injectivity or
  domain closure).
* `==` becomes an ordinary function, **monomorphised** per type:
  `eqNat`, `eqList_Nat`, `eqTree`, ...; likewise `<` (`ltNat`), `+`
  (`plusNat`), and functions with class constraints (`elem_Nat`).
  Functions without constraints stay polymorphic (`map`, `opAppend`).
* Operators get readable names: `++` → `opAppend`, `.` → `opCompose`,
  `!!` → `opIndex`, `&&` → `opAnd`, `||` → `opOr`, `==>` → `implies`;
  constructors are lower-cased (`Suc` → `suc`, `:` → `cons`, `[]` → `nil`).
  Name clashes are resolved by numbering.
* **Pattern matching is compiled** (Wadler's match algorithm) into
  *non-overlapping* equations: catch-all clauses are expanded into the
  remaining constructors and guards fall through as in Haskell.  Missing
  cases give no equation.  Example (`last [x] = x; last (_:xs) = last xs`):
  ```
  fof(last_1, axiom, ![X]: last(cons(X, nil)) = X).
  fof(last_2, axiom, ![X, Y, Y1]: last(cons(X, cons(Y, Y1))) = last(cons(Y, Y1))).
  ```
* A `case`/`if` whose scrutinee is not a pattern variable becomes an
  auxiliary function that matches on an extra argument (`lcmN_case1(M, N, B)`);
  a case on a pattern variable is merged into the function's own equations.
  With `--guards conditional`, guards and `if`s become conditions of the
  equations instead (`(eqNat(K, K2) = false & ltNat(K, K2) = true) => union(…) = …`);
  see `results/HTS_GUARDS.md`.
* **Higher order** is defunctionalised: applying an unknown function is
  `app(F, X)`; partial applications and lambdas become closure symbols with
  `app` rules: `(++ ys)` → `lam1(Ys)` with
  `app(lam1(Ys), X) = opAppend(X, Ys)`, `f . g` → `opCompose_pa2(F, G)`.
  Eta-redexes and trivial wrappers (e.g. `===`) are inlined.
* Each property `prop_x a1 .. an` gets its defining equation and the
  conjecture `?[A1,..,An]: prop_x(A1,..,An) = false`.
* Output order (default `--order bottomup`, typed and untyped alike):
  function builders first, then the definitions bottom-up, so that every
  function comes after the functions it calls (mutually recursive
  functions together, independent ones by name), and the property's own
  definition last, just before the conjecture.  `--order discovery` gives
  the earlier order (reverse order of discovery).  The order is logically
  irrelevant but affects the provers' search (see `results/REPORT.md`,
  "Sensitivity to the order of the axioms").

### Why the answers are sound

All equations are left-linear, constructor-based and non-overlapping
(an orthogonal rewrite system), so equational consequences coincide with
computation: if `prop_x(t) = false` is provable then `prop_x t` reduces to
`False`, and by orthogonality lazy evaluation does too.  No datatype
axioms are needed for this; proving a property *true* would need induction
and is out of scope (for true properties the provers simply time out).

### Ill-typed answers and the ⊥ trick

The encoding is untyped: the provers' variables range over all terms, and
`app` applies any closure to any argument.  So a prover may answer with
values that are not well-typed Haskell.  The minimal example is
`examples/Null.hs`:

```haskell
prop_null :: (Nat -> [Nat]) -> Nat -> Bool
prop_null f y = null (f y)
```

```
fof(cons_pa0_1, axiom, ![Y]: app(cons_pa0, Y) = cons_pa1(Y)).          % (:)
fof(cons_pa1_1, axiom, ![X1, Y]: app(cons_pa1(X1), Y) = cons(X1, Y)).   % (X1 :)
fof(null_1, axiom, null(nil) = true).
fof(null_2, axiom, ![Y, Y1]: null(cons(Y, Y1)) = false).
fof(prop_null_1, axiom, ![F, Y]: prop_null(F, Y) = null(app(F, Y))).
fof(prop_null, conjecture, ?[F, Y]: prop_null(F, Y) = false).
```

E answers `[[app(cons_pa0,X1), X2]|_]`, i.e. `f = (X1 :)`: `f` puts its
argument `y`, a `Nat`, into the tail of a list, where a `[Nat]` belongs.  So
`f :: [Nat] -> [Nat]` would be needed, and `y` would have to be a list.
Read literally the answer is ill typed (`f = (x1 :)` does not have type
`Nat -> [Nat]`).  Vampire (`fn_const(app(app(cons_pa0,X0),X1))`, i.e.
`\_ -> X0 : X1`) and Twee (`cons_pa1(X)` for `f`) give answers of the same kind.

The computation, however, is fine: `null (f y) = null (X1 : y) = False`.
`null` only looks at the *outer* constructor of `f y`.  The head `X1` and the
tail `y`, the parts that cause the type error, are never inspected.  This is
the **⊥ trick**:

> A part of the answer that the computation never inspects may be replaced
> by `⊥` (`undefined`).  By laziness the property still evaluates to
> `False`, and by monotonicity so does every total value obtained by
> replacing `⊥` with anything.

For `prop_null` the trick turns `\x -> X1 : x` into `\x -> ⊥ : ⊥`, and `y`,
whose wrong type no longer matters, into `⊥`:

```
Counterexample for prop_null (from E; undefined = any value):
  f = \_ -> undefined : undefined
  y = undefined
HS2FOL-CEX: prop_null (\_ -> undefined : undefined) (undefined)
HS2FOL-CEX-TOTAL: prop_null (\_ -> [0]) (0)
HS2FOL-VERIFY: VERIFIED (the property evaluates to False)
```

The answer is well typed because every ill-typed part was uninspected:
the only inspected part, the `cons` of `f y`, has the right type.  The same
holds for answers whose first-order arguments contain a term of the wrong
type or a stuck call such as `head([])`: if that term were inspected, the
computation would be stuck, so it is not, and it becomes `⊥`.

**When ⊥ alone is not enough.**  The trick fails when an ill-typed part *is*
inspected.  In `prop_eqopt3`

```haskell
prop_eqopt3 f y zz zzs = f y == zz : zzs ==> (zz == 0 && zzs == [])
```

all three provers answer `f = (1 :)` and `y = []`, so `f y = 1 : [] = [1]`.
The antecedent `f y == [1]` compares the whole list, including the tail `[]`,
and that tail is `y`, the ill-typed part.  Erasing it gives
`f = \_ -> 1 : ⊥`, and the comparison `⊥ == []` crashes.

hs2fol therefore uses a refinement of the trick (details below and in
[`docs/FUNCTION_ARGUMENTS.md`](docs/FUNCTION_ARGUMENTS.md)).  A function
argument is not kept as the prover's body but **rebuilt from the calls the
property makes**: each result is copied, with its inspected parts, and
checked at the function's result type.  The tail `[]` is then supplied by
`f`'s result, where a list is well typed, and `y` becomes uninspected:
`f = \_ -> [1]`, `y = undefined`.  When no inspected part of a result comes
from an ill-typed part of the answer, as in `prop_null`, the rebuilt
function is exactly what the ⊥ trick gives.

An alternative typed encoding, where function arguments are passed as typed
codes (`fn_Nat_List_Nat(C)` with builders interpreted by a per-type `eval`),
is available with `--typed-functions`; there `f` cannot be instantiated with
a closure of the wrong type.  It is not the default, since the untyped
encoding together with the repair finds at least as many counterexamples
(see `results/DISCUSSION.md`).

All equations are unit equalities, so the problems are also accepted by
Twee (which only takes Horn clauses).

## Mapping answers back (`hs2fol cex`)

`hs2fol cex PROBLEM.p OUTPUT` understands E/Vampire
(`% SZS answers Tuple [[...]|_]`, also Vampire's `[∀X0.[...]|_]`) and Twee
(`The goal is true when: ...`).  It does not translate the answer terms
literally (they may be ill typed, contain auxiliary functions, or Vampire's
own definitions `sF1 = ...`, which are expanded first).  Instead it

1. **evaluates the property lazily on the answer** with the problem's own
   equations (an orthogonal rewrite system: this is the computation the
   prover found), recording which parts of each argument are inspected;
2. **reads every argument back at its Haskell type**: a part that is never
   inspected becomes `undefined`; an inspected part keeps its constructor,
   which must belong to the expected type (otherwise the answer is reported
   as ill typed: `HS2FOL-RESULT: ILL-TYPED ...`);
3. **rebuilds every function argument from its observed calls**, copying
   the inspected part of each result as a value:
   `\_ -> r` if all calls give the same result, otherwise
   `\x -> case x of { p1 -> r1; ...; _ -> undefined }`;
4. checks with GHC, via QuickCheck's `once` (so `Bool` and `Property` both
   work), that the property evaluates to `False` on this partial
   counterexample (`HS2FOL-CEX`) and on a total version where `undefined`
   is replaced by default values (`HS2FOL-CEX-TOTAL`).  By laziness the
   computation never reaches the `undefined` parts; by monotonicity every
   total refinement is also a counterexample.  `VERIFIED` means both checks
   passed.

Example (`prop_eqopt3 f y zz zzs = f y == zz : zzs ==> zz == 0 && zzs == []`,
E's ill-typed answer `f = (1 :)`, `y = []`):

```
Counterexample for prop_eqopt3 (from E; undefined = any value):
  f = \_ -> [1]
  y = undefined
  zz = 1
  zzs = []
HS2FOL-CEX: prop_eqopt3 (\_ -> [1]) (undefined) (1) ([])
HS2FOL-CEX-TOTAL: prop_eqopt3 (\_ -> [1]) (0) (1) ([])
HS2FOL-VERIFY: VERIFIED (the property evaluates to False)
```

`hs2fol check PROBLEM.p OUTPUT` type-checks the prover's answer literally (before any repair) and reports type errors and variables shared between positions of different types (diagnostics only).  `hs2fol translate --poly-eq` uses one polymorphic `eq` for all types instead of `eqNat`, `eqList_Nat`, ... (experimental, see `results/POLYEQ.md`).  `--logical-eq` uses TPTP's `=` instead (with free-constructor axioms; map answers back with `hs2fol cex ... --rules` and the ordinary translation, see `results/LOGICALEQ.md`).  `--int-builtin` interprets `Int` with Vampire's integer arithmetic (TFF output; Vampire only; see `results/INT.md`).

The full specification, including function arguments and ill-typed answers, with worked examples, is in [`docs/FUNCTION_ARGUMENTS.md`](docs/FUNCTION_ARGUMENTS.md).

The problem file carries the metadata needed for this in a
`% HS2FOL-META` comment.

## Layout

| path | |
|---|---|
| `src/HS2FOL/Frontend.hs` | parsing (haskell-src-exts), local imports, desugaring, lambda lifting of local definitions, derived instances |
| `src/HS2FOL/Types.hs` | Hindley–Milner type inference with type classes, recording instantiations |
| `src/HS2FOL/Specialise.hs` | monomorphisation of overloading, reachability from the property |
| `src/HS2FOL/Match.hs` | pattern-match compilation into non-overlapping case trees |
| `src/HS2FOL/FOL.hs` | equations, auxiliary functions, defunctionalisation, typed function codes, TPTP output |
| `src/HS2FOL/Back.hs` | answer parsing, Vampire definitions, GHC verification |
| `src/HS2FOL/Repair.hs` | lazy evaluation of the property on an answer, demand tracking, reconstruction of (function) arguments |
| `prelude/Prelude.hs` | the hs2fol Prelude (embedded in the binary; mirrors GHC's semantics) |
| `lib/Nat.hs` | Peano naturals used instead of `Int` |
| `examples/Null.hs` | `prop_null`, the minimal example of an ill-typed prover answer |
| `benchmarks/isabelle/` | Isabelle examples in Haskell (`Isabelle.hs`) and the QuickCheck baselines (`QC.hs`) |
| `benchmarks/hts/` | "How to Specify It!": `v0`–`v8/BST.hs` (correct + 8 bugs), `Spec.hs` (properties with `valid` preconditions), `SpecGen.hs` + `Gen.hs` (generator style), `QC.hs`, `paper_mttf.json` (the paper's measurements) |
| `scripts/run_provers.py` | run all provers on all properties, map back and verify |
| `scripts/report.py` | build `results/REPORT.md` |
| `scripts/reverify.py` | map all stored prover outputs back again (without rerunning provers) |
| `scripts/hts_run.py`, `scripts/hts_report.py` | run / report the "How to Specify It!" suite |
| `results/isabelle/` | generated problems, raw prover outputs, JSON results |

## Reproducing the benchmark results

```
make
python3 scripts/run_provers.py benchmarks/isabelle/Isabelle.hs results/isabelle --timeout 60 --jobs 2 --shuffles 3
cd benchmarks/isabelle && ghc -O1 -outputdir /tmp/qc -o /tmp/qc/QC QC.hs && cd -
/tmp/qc/QC 100 100   > results/isabelle/quickcheck_100.jsonl
/tmp/qc/QC 20 10000  > results/isabelle/quickcheck_10000.jsonl
python3 scripts/report.py benchmarks/isabelle/Isabelle.hs results/isabelle > results/REPORT.md

# "How to Specify It!" (QuickCheck binaries per variant, then the provers)
for i in 0 1 2 3 4 5 6 7 8; do (cd benchmarks/hts/v$i && ghc -O1 -i. -outputdir /tmp/hq$i -o /tmp/hq/QC$i QC.hs); done
for i in 0 1 2 3 4 5 6 7 8; do /tmp/hq/QC$i v$i 100 100 >> results/hts/quickcheck_100.jsonl; done
python3 scripts/hts_run.py results/hts --short 10 --long 60 --qc results/hts/quickcheck_100.jsonl
# (10,000-test QuickCheck runs: QC$i v$i 20 10000 PROP ... for the pairs of interest)
python3 scripts/hts_report.py results/hts > results/HTS_REPORT.md
# generator style
python3 scripts/hts_run.py results/hts_gen --spec SpecGen.hs --no-paper --short 10 --long 60 \
    --qc results/hts/quickcheck_100.jsonl,results/hts/quickcheck_10000.jsonl
python3 scripts/hts_report.py results/hts_gen --baseline results/hts --qcdir results/hts \
    --title 'hs2fol on "How to Specify It!", generator style' > results/HTS_GEN_REPORT.md
```

## Limitations

* No `Int`, `Char`, `String`, `Integer` (abstract / unsupported); no type
  classes with superclass-dependent dispatch beyond what monomorphisation
  resolves; no higher-kinded types, records updates, `do`-notation, `where`
  bound pattern bindings with lazy semantics, mutual local recursion across
  binding groups with different free variables is supported only via
  lambda lifting.
* Function-valued counterexamples are limited to what the builders can
  express (constants, identity, unary constructors, case analysis up to two
  levels deep).
* Properties that are true produce no answer (the provers do not
  saturate); `hs2fol` never claims a property holds.

Raw prover outputs are in `results/isabelle/outputs/`; outputs of runs
that timed out are large and stored gzip-compressed (`*.out.gz`).
