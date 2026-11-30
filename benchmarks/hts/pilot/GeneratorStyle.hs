-- Pilot (see results/HTS_DISCUSSION.md): properties over insertion lists instead of trees.
-- Translate inside a variant directory, e.g.  cp GeneratorStyle.hs ../v7/ && hs2fol translate ../v7/GeneratorStyle.hs
module GeneratorStyle where
import Prelude hiding (length, take, drop, (!!), replicate, splitAt)
import Control.Applicative ((<|>))
import Test.QuickCheck ((===), Property)
import Nat
import BST

mk :: [(Nat, Nat)] -> BST Nat Nat
mk kvs = foldr (uncurry insert) nil kvs

prop_FindUnionGen :: Nat -> [(Nat, Nat)] -> [(Nat, Nat)] -> Property
prop_FindUnionGen k kvs kvs' = find k (union (mk kvs) (mk kvs')) === (find k (mk kvs) <|> find k (mk kvs'))

prop_UnionModelGen :: [(Nat, Nat)] -> [(Nat, Nat)] -> Property
prop_UnionModelGen kvs kvs' = keys (union (mk kvs) (mk kvs')) === keys (union (mk kvs') (mk kvs))
