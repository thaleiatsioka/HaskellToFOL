#!/bin/sh
# build.sh VARIANT -> /tmp/mincex-VARIANT/MinCex
set -e
H=$(cd "$(dirname "$0")/../../.." && pwd)
V=$1; D=/tmp/mincex-$V
rm -rf $D; mkdir -p $D
cp $H/benchmarks/hts/mincex/MinCex.hs $H/benchmarks/hts/mincex/QCBool.hs $H/benchmarks/hts/ListModel.hs $H/lib/Nat.hs $D/
cp $H/benchmarks/hts/$V/BST.hs $D/
sed 's/^import Test.QuickCheck ((==>), (===), Property)/import QCBool ((==>), (===), Property)/' $H/benchmarks/hts/Spec.hs > $D/Spec.hs
cd $D && ghc -O1 -v0 -o MinCex MinCex.hs
