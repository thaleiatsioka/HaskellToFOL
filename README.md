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

Two subtleties of the untyped encoding are handled explicitly:

1. **Ill-typed witnesses.**  The provers' variables range over all terms,
   so an answer may contain a term of the wrong type or a stuck function
   call (e.g. `head([])`).  Such a subterm was never inspected by pattern
   matching (otherwise the computation would be stuck), so the back-mapper
   replaces it by an arbitrary value of the right type.
2. **Function-valued arguments.**  For a parameter `f :: Nat -> [Nat]`
   an untyped variable `F` could be instantiated with a closure of a
   *different* type, which `app` would happily evaluate (we observed E
   answering `f = (1 :)` with `y = []`).  Therefore function-valued
   parameters are passed as **typed codes**:
   ```
   fof(prop_eqopt3, conjecture, ?[F, Y, Zz, Zzs]: prop_eqopt3(fn_Nat_List_Nat(F), Y, Zz, Zzs) = false).
   fof(fn_Nat_Nat_1, axiom, ![C, X]: app(fn_Nat_Nat(C), X) = eval_Nat_Nat(C, X)).
   fof(fn_const_Nat_Nat_1, axiom, ![V, X]: eval_Nat_Nat(fn_const_Nat_Nat(V), X) = V).
   fof(fn_id_Nat_Nat_1, axiom, ![X]: eval_Nat_Nat(fn_id_Nat_Nat, X) = X).
   fof(fn_suc_Nat_Nat_1, axiom, ![X]: eval_Nat_Nat(fn_suc_Nat_Nat, X) = suc(X)).
   fof(fn_case_Nat_Nat_1, axiom, ![B1, B2]: eval_Nat_Nat(fn_case_Nat_Nat(B1, B2), zero) = B1).
   fof(fn_case_Nat_Nat_2, axiom, ![B1, B2, X1]: eval_Nat_Nat(fn_case_Nat_Nat(B1, B2), suc(X1)) = app(fn_Nat_Nat(B2), X1)).
   ```
   The original untyped builders are still available with
   `hs2fol translate --untyped-functions` (for experiments only).
   The builders `fn_const_T`, `fn_id_T`, `fn_case_T` and unary
   constructors are interpreted by a per-type `eval_T`, so a code can only
   denote a function of type `T`.  Data containing functions (e.g.
   `[Nat -> Nat]`) is passed through a typed `decode_T`.  The back-mapper
   prints codes as Haskell (`const [1]`, `Suc`,
   `\x -> case x of { Zero -> 1; Suc v1 -> 0 }`).

All equations are unit equalities, so the problems are also accepted by
Twee (which only takes Horn clauses).

## Mapping answers back (`hs2fol cex`)

`hs2fol cex PROBLEM.p OUTPUT` understands E/Vampire
(`% SZS answers Tuple [[...]|_]`, also Vampire's `[∀X0.[...]|_]`) and Twee
(`The goal is true when: ...`).  The answer terms are

1. expanded with definitions Vampire introduced itself (`sF1 = ...`, read
   from its proof),
2. **evaluated with the problem's own equations** (answers often contain
   function calls such as `dlInsert_case1(zero, nil, false)` or
   `app(suc_pa0, zero)`),
3. type-checked against the property's argument types; unconstrained
   variables get a default value of the right type, stuck or ill-typed
   parts are replaced (see above),
4. printed as Haskell expressions, and
5. checked by compiling a small program with GHC that runs the property on
   them via QuickCheck's `once` (so `Bool` and `Property` both work).
   `VERIFIED` means it evaluated to `False` with the antecedents true.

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
| `src/HS2FOL/Back.hs` | answer parsing, evaluation, Haskell printing, GHC verification |
| `prelude/Prelude.hs` | the hs2fol Prelude (embedded in the binary; mirrors GHC's semantics) |
| `lib/Nat.hs` | Peano naturals used instead of `Int` |
| `benchmarks/isabelle/` | Isabelle examples in Haskell (`Isabelle.hs`) and the QuickCheck baselines (`QC.hs`) |
| `benchmarks/hts/` | "How to Specify It!": `v0`–`v8/BST.hs` (correct + 8 bugs), `Spec.hs` (properties with `valid` preconditions), `SpecGen.hs` + `Gen.hs` (generator style), `QC.hs`, `paper_mttf.json` (the paper's measurements) |
| `scripts/run_provers.py` | run all provers on all properties, map back and verify |
| `scripts/report.py` | build `results/REPORT.md` |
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
