# Installing the provers (as done for the benchmark results)

Versions used for `results/`:

| prover | version | source commit |
|---|---|---|
| E | 3.5.12 "Countess Grey" | eprover/eprover `42f7660` |
| Vampire | 5.1.2 | vprover/vampire `ace333a` |
| Twee | git HEAD (2.6.2) | nick8325/twee `9f56b26`, nick8325/jukebox `047ecf4` |

Command lines (wall-clock limit 60 s):

```
vampire f.p --mode casc --question_answering plain --proof tptp -t 60
twee f.p
eprover --auto --conjectures-are-questions --answers=1 --cpu-limit=60 f.p
```

## E

The Ubuntu 24.04 `eprover` package (3.0.03) is a debug build that aborts
with `sat_solver_init: Assertion 'status' failed`.  Build from source:

```
git clone --depth 1 https://github.com/eprover/eprover && cd eprover
./configure && make -j && cp PROVER/eprover /usr/local/bin/
```

## Vampire

```
git clone --depth 1 https://github.com/vprover/vampire && cd vampire
mkdir build && cd build && cmake .. -DCMAKE_BUILD_TYPE=Release && make -j vampire
cp vampire /usr/local/bin/
```

## Twee (without Hackage)

Twee needs `jukebox`, the Haskell `minisat` bindings and `symbol`.  With
Ubuntu's GHC 9.4 packages:

```
apt-get install alex zlib1g-dev libghc-split-dev libghc-ansi-terminal-dev libghc-hashable-dev \
  libghc-primitive-dev libghc-dlist-dev libghc-uglymemo-dev libghc-random-dev \
  libghc-unordered-containers-dev libghc-utf8-string-dev libghc-async-dev

# symbol: a minimal stand-in is in scripts/provers/symbol
(cd scripts/provers/symbol && runghc Setup.hs configure --user && runghc Setup.hs build && runghc Setup.hs install)

# MiniSat (needs -fpermissive with modern g++) and its C and Haskell bindings
git clone https://github.com/niklasso/minisat && (cd minisat && make lr MINISAT_REL="-O3 -D NDEBUG -fpermissive -w -fPIC")
git clone https://github.com/niklasso/minisat-c-bindings && (cd minisat-c-bindings && \
  make lr MINISAT_INCLUDE="-I$PWD/../minisat" MBINDC_REL="-O3 -D NDEBUG -fpermissive -w -fPIC")
cp minisat/build/release/lib/libminisat.a minisat-c-bindings/build/release/lib/libminisat-c.a /usr/local/lib/
cp minisat-c-bindings/minisat.h /usr/local/include/
git clone https://github.com/niklasso/minisat-haskell-bindings && cd minisat-haskell-bindings && \
  sed -i 's/extra-libraries: minisat-c minisat z/extra-libraries: minisat-c minisat z stdc++/' minisat.cabal && \
  runghc Setup.lhs configure --user --extra-lib-dirs=/usr/local/lib && runghc Setup.lhs build && runghc Setup.lhs install && cd ..

git clone https://github.com/nick8325/jukebox && (cd jukebox && runghc Setup.lhs configure --user && \
  runghc Setup.lhs build && runghc Setup.lhs install)

# twee: jukebox HEAD has one more field in two constructors, and Ubuntu's
# random is 1.2; scripts/provers/twee.patch fixes both
git clone https://github.com/nick8325/twee && cd twee && git apply ../scripts/provers/twee.patch
(cd src && cp ../Setup.hs . && runghc Setup.hs configure --user && runghc Setup.hs build && runghc Setup.hs install)
runghc Setup.hs configure --user && runghc Setup.hs build twee && cp dist/build/twee/twee /usr/local/bin/
```
