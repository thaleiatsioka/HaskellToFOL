{-# LANGUAGE FlexibleInstances #-}
{-# OPTIONS_GHC -Wno-orphans #-}
-- | QuickCheck baselines for the "How to Specify It!" benchmarks.
-- Compiled once per variant directory (vN/), against that variant's BST.
--
--   basic   type-directed generators: Nat from a random Int, and a random
--           tree shape with random keys (so most trees are not valid BSTs
--           and are discarded by the  valid t ==>  preconditions).
--
--   custom  the generators of the paper: a tree is built by inserting a
--           random list of key/value pairs (with the *correct* insert, from
--           RefBST, so that the generator does not depend on the bug under
--           test); equivalent pairs of trees for the *PreservesEquiv
--           properties come from the paper's Equivs generator (distinct
--           keys, inserted in two random orders).
--
-- usage:  QC <variant> <runs> <maxSuccess> [prop ...]
module Main (main) where

import Prelude hiding (length, take, drop, (!!), replicate, splitAt)
import qualified Prelude as P
import Control.Exception (evaluate)
import Control.Monad
import Data.Function (on)
import Data.List (nubBy, intercalate)
import System.Environment (getArgs)
import System.IO
import System.Timeout (timeout)
import Test.QuickCheck
import Test.QuickCheck.Random (mkQCGen)

import Nat
import BST
import qualified RefBST as R
import Spec

------------------------------------------------------------------------
-- basic generators

instance Arbitrary Nat where
  arbitrary = toNat . toInteger . abs <$> (arbitrary :: Gen Int)

instance (Arbitrary k, Arbitrary v) => Arbitrary (BST k v) where
  arbitrary = sized gen
    where gen 0 = pure Leaf
          gen n = oneof [pure Leaf, Branch <$> gen (n `div` 2) <*> arbitrary <*> arbitrary <*> gen (n `div` 2)]

------------------------------------------------------------------------
-- custom generators (the paper's)

class Custom a where
  gen :: Gen a

instance Custom Nat where
  gen = arbitrary

instance (Custom a, Custom b) => Custom (a, b) where
  gen = (,) <$> gen <*> gen

fromRef :: R.BST k v -> BST k v
fromRef R.Leaf = Leaf
fromRef (R.Branch l k v r) = Branch (fromRef l) k v (fromRef r)

-- arbitrary = foldr (uncurry insert) nil <$> arbitrary
instance Custom (BST Nat Nat) where
  gen = do
    kvs <- listOf ((,) <$> arbitrary <*> arbitrary)
    return (fromRef (foldr (uncurry R.insert) R.nil kvs))

-- the Equivs generator
genEquivs :: Gen (Tree, Tree)
genEquivs = do
  kvs <- nubBy ((==) `on` fst) <$> listOf ((,) <$> arbitrary <*> arbitrary)
  kvs' <- shuffle kvs
  let tree = fromRef . foldr (uncurry R.insert) R.nil
  return (tree kvs, tree kvs')

-- test a property, generating each argument with its Custom generator
class CT p where
  ct :: p -> Property
instance CT Property where
  ct = id
instance CT Bool where
  ct = property
instance (Custom a, Show a, CT b) => CT (a -> b) where
  ct f = forAll gen (ct . f)

------------------------------------------------------------------------
-- the tests

data Test = Test String Property Property   -- name, basic, custom

t :: (Testable p, CT p) => String -> p -> Test
t name p = Test name (property p) (ct p)

tests :: [Test]
tests =
  [ t "prop_NilValid" prop_NilValid
  , t "prop_InsertValid" prop_InsertValid
  , t "prop_DeleteValid" prop_DeleteValid
  , t "prop_UnionValid" prop_UnionValid
  , t "prop_InsertPost" prop_InsertPost
  , t "prop_DeletePost" prop_DeletePost
  , t "prop_FindPostPresent" prop_FindPostPresent
  , t "prop_FindPostAbsent" prop_FindPostAbsent
  , t "prop_InsertDeleteComplete" prop_InsertDeleteComplete
  , t "prop_UnionPost" prop_UnionPost
  , t "prop_SizeInsert" prop_SizeInsert
  , t "prop_InsertInsertWeak" prop_InsertInsertWeak
  , t "prop_InsertInsert" prop_InsertInsert
  , t "prop_InsertDeleteWeak" prop_InsertDeleteWeak
  , t "prop_InsertDelete" prop_InsertDelete
  , t "prop_InsertUnion" prop_InsertUnion
  , t "prop_DeleteNil" prop_DeleteNil
  , t "prop_DeleteInsertWeak" prop_DeleteInsertWeak
  , t "prop_DeleteInsert" prop_DeleteInsert
  , t "prop_DeleteDelete" prop_DeleteDelete
  , t "prop_DeleteUnion" prop_DeleteUnion
  , t "prop_UnionInsert" prop_UnionInsert
  , t "prop_UnionNil1" prop_UnionNil1
  , t "prop_UnionNil2" prop_UnionNil2
  , t "prop_UnionDeleteInsert" prop_UnionDeleteInsert
  , t "prop_UnionDeleteDelete" prop_UnionDeleteDelete
  , t "prop_UnionUnionIdem" prop_UnionUnionIdem
  , t "prop_UnionUnionAssoc" prop_UnionUnionAssoc
  , t "prop_FindNil" prop_FindNil
  , t "prop_FindInsert" prop_FindInsert
  , t "prop_FindDelete" prop_FindDelete
  , t "prop_FindUnion" prop_FindUnion
  , Test "prop_InsertPreservesEquiv" (property prop_InsertPreservesEquiv)
      (forAll gen $ \k -> forAll gen $ \v -> forAll genEquivs $ \(a, b) -> prop_InsertPreservesEquiv k v a b)
  , Test "prop_DeletePreservesEquiv" (property prop_DeletePreservesEquiv)
      (forAll gen $ \k -> forAll genEquivs $ \(a, b) -> prop_DeletePreservesEquiv k a b)
  , Test "prop_UnionPreservesEquiv" (property prop_UnionPreservesEquiv)
      (forAll genEquivs $ \(a, a') -> forAll genEquivs $ \(b, b') -> prop_UnionPreservesEquiv a a' b b')
  , Test "prop_FindPreservesEquiv" (property prop_FindPreservesEquiv)
      (forAll gen $ \k -> forAll genEquivs $ \(a, b) -> prop_FindPreservesEquiv k a b)
  , t "prop_InsertComplete" prop_InsertComplete
  , t "prop_InsertCompleteForDelete" prop_InsertCompleteForDelete
  , t "prop_InsertCompleteForUnion" prop_InsertCompleteForUnion
  , t "prop_NilModel" prop_NilModel
  , t "prop_InsertModel" prop_InsertModel
  , t "prop_DeleteModel" prop_DeleteModel
  , t "prop_UnionModel" prop_UnionModel
  , t "prop_FindModel" prop_FindModel
  ]

------------------------------------------------------------------------
-- running (as in benchmarks/isabelle/QC.hs)

data Outcome = Outcome { oKind :: String, oTests :: Int, oDiscarded :: Int, oInput :: [String] }

runOnce :: Int -> Int -> Property -> IO Outcome
runOnce seed n prop = do
  let args = stdArgs { replay = Just (mkQCGen seed, 0), maxSuccess = n, chatty = False }
  r <- timeout (30 * 1000000) (quickCheckWithResult args prop >>= evaluate)
  return $ case r of
    Nothing -> Outcome "timeout" 0 0 []
    Just res@Failure{} -> Outcome (maybe "cex" (const "exception") (theException res))
                                  (numTests res) (numDiscarded res) (failingTestCase res)
    Just res@GaveUp{} -> Outcome "gaveup" (numTests res) (numDiscarded res) []
    Just res@Success{} -> Outcome "pass" (numTests res) (numDiscarded res) []
    Just res -> Outcome "other" (numTests res) (numDiscarded res) []

jstr :: String -> String
jstr s = "\"" ++ concatMap esc s ++ "\""
  where esc '"' = "\\\""
        esc '\\' = "\\\\"
        esc '\n' = "\\n"
        esc c = [c]

main :: IO ()
main = do
  hSetBuffering stdout LineBuffering
  (variant : runsS : nS : only) <- getArgs
  let runs = read runsS :: Int
      n = read nS :: Int
  forM_ [ x | x@(Test name _ _) <- tests, null only || name `elem` only ] $ \(Test name basic custom) ->
    forM_ [("basic", basic), ("custom", custom)] $ \(gname, prop) -> do
      os <- mapM (\s -> runOnce s n prop) [1 .. runs]
      let count k = P.length [ () | o <- os, oKind o == k ]
          firstCex = [ oInput o | o <- os, oKind o == "cex" ]
      putStrLn $ "{" ++ intercalate ", "
        [ "\"variant\": " ++ jstr variant
        , "\"prop\": " ++ jstr name, "\"generator\": " ++ jstr gname
        , "\"maxSuccess\": " ++ show n, "\"runs\": " ++ show runs
        , "\"cex\": " ++ show (count "cex"), "\"exception\": " ++ show (count "exception")
        , "\"gaveup\": " ++ show (count "gaveup"), "\"pass\": " ++ show (count "pass")
        , "\"timeout\": " ++ show (count "timeout")
        , "\"tests_to_cex\": " ++ show [ oTests o | o <- os, oKind o == "cex" ]
        , "\"discarded\": " ++ show (map oDiscarded os)
        , "\"example\": " ++ jstr (case firstCex of (i : _) -> unwords i; [] -> "") ] ++ "}"
