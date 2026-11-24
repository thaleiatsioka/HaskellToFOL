# Build hs2fol with plain GHC (no Hackage access needed).
# Requires: ghc, haskell-src-exts, containers, mtl, filepath, directory, process.

GHC ?= ghc
BIN = bin/hs2fol

SRCS = $(wildcard src/HS2FOL/*.hs) app/Main.hs src/HS2FOL/PreludeText.hs

all: $(BIN)

src/HS2FOL/PreludeText.hs: prelude/Prelude.hs
	$(GHC) -e 'readFile "prelude/Prelude.hs" >>= \s -> writeFile "src/HS2FOL/PreludeText.hs" ("-- generated from prelude/Prelude.hs by the Makefile; do not edit\nmodule HS2FOL.PreludeText (preludeText) where\n\npreludeText :: String\npreludeText = " ++ show s ++ "\n")'

$(BIN): $(SRCS)
	mkdir -p bin build
	$(GHC) -O1 -isrc -outputdir build -o $(BIN) app/Main.hs

clean:
	rm -rf build bin src/HS2FOL/PreludeText.hs

.PHONY: all clean
