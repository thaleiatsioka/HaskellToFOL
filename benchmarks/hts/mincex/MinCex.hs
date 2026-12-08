{-# LANGUAGE ExistentialQuantification, FlexibleInstances #-}
-- | Smallest counterexamples of the "How to Specify It!" properties, by
-- exhaustive enumeration in order of size (SmallCheck style).  The size of a
-- value is the size of its first-order term (Nat n: n+1, Leaf: 1,
-- Branch l k v r: 1 + sizes, (a,b): 1 + sizes), so it measures exactly the
-- answer term a prover has to find.
--
-- usage: MinCex MAXSIZE SECONDS [prop ...]
--   prints one JSON line per property: smallest size, the counterexample
--   (Haskell) and its first-order terms.
module Main (main) where

import Prelude hiding (length, take, drop, (!!), replicate, splitAt)
import Control.Exception (evaluate)
import Data.List (intercalate)
import System.Environment (getArgs)
import System.IO
import System.Timeout (timeout)
import Nat
import BST
import Spec

class Enum' a where
  vals :: Int -> [a]          -- values of exactly this size
  fol :: a -> String

instance Enum' Nat where
  vals n = if n >= 1 then [toNat (toInteger (n - 1))] else []
  fol Zero = "zero"
  fol (Suc m) = "suc(" ++ fol m ++ ")"

instance (Enum' a, Enum' b) => Enum' (a, b) where
  vals n = [ (a, b) | i <- [1 .. n - 2], a <- vals i, b <- vals (n - 1 - i) ]
  fol (a, b) = "pair(" ++ fol a ++ "," ++ fol b ++ ")"

instance (Enum' k, Enum' v) => Enum' (BST k v) where
  vals n
    | n == 1 = [Leaf]
    | otherwise = [ Branch l k v r | i <- [1 .. n - 4], l <- vals i
                                   , j <- [1 .. n - 3 - i], k <- vals j
                                   , m <- [1 .. n - 2 - i - j], v <- vals m
                                   , let o = n - 1 - i - j - m, o >= 1, r <- vals o ]
  fol Leaf = "leaf"
  fol (Branch l k v r) = "branch(" ++ intercalate "," [fol l, fol k, fol v, fol r] ++ ")"

class Prop p where
  cases :: Int -> p -> [(Bool, [String], [String])]

instance Prop Bool where
  cases n b = [ (b, [], []) | n == 0 ]

instance (Enum' a, Show a, Prop b) => Prop (a -> b) where
  cases n f = [ (r, showsPrec 11 a "" : hs, fol a : fs) | k <- [1 .. n], a <- vals k, (r, hs, fs) <- cases (n - k) (f a) ]

data P = forall p. Prop p => P p

props :: [(String, P)]
props =
  [ ("prop_NilValid", P prop_NilValid)
  , ("prop_InsertValid", P prop_InsertValid)
  , ("prop_DeleteValid", P prop_DeleteValid)
  , ("prop_UnionValid", P prop_UnionValid)
  , ("prop_InsertPost", P prop_InsertPost)
  , ("prop_DeletePost", P prop_DeletePost)
  , ("prop_FindPostPresent", P prop_FindPostPresent)
  , ("prop_FindPostAbsent", P prop_FindPostAbsent)
  , ("prop_InsertDeleteComplete", P prop_InsertDeleteComplete)
  , ("prop_UnionPost", P prop_UnionPost)
  , ("prop_SizeInsert", P prop_SizeInsert)
  , ("prop_InsertInsertWeak", P prop_InsertInsertWeak)
  , ("prop_InsertInsert", P prop_InsertInsert)
  , ("prop_InsertDeleteWeak", P prop_InsertDeleteWeak)
  , ("prop_InsertDelete", P prop_InsertDelete)
  , ("prop_InsertUnion", P prop_InsertUnion)
  , ("prop_DeleteNil", P prop_DeleteNil)
  , ("prop_DeleteInsertWeak", P prop_DeleteInsertWeak)
  , ("prop_DeleteInsert", P prop_DeleteInsert)
  , ("prop_DeleteDelete", P prop_DeleteDelete)
  , ("prop_DeleteUnion", P prop_DeleteUnion)
  , ("prop_UnionInsert", P prop_UnionInsert)
  , ("prop_UnionNil1", P prop_UnionNil1)
  , ("prop_UnionNil2", P prop_UnionNil2)
  , ("prop_UnionDeleteInsert", P prop_UnionDeleteInsert)
  , ("prop_UnionDeleteDelete", P prop_UnionDeleteDelete)
  , ("prop_UnionUnionIdem", P prop_UnionUnionIdem)
  , ("prop_UnionUnionAssoc", P prop_UnionUnionAssoc)
  , ("prop_FindNil", P prop_FindNil)
  , ("prop_FindInsert", P prop_FindInsert)
  , ("prop_FindDelete", P prop_FindDelete)
  , ("prop_FindUnion", P prop_FindUnion)
  , ("prop_InsertPreservesEquiv", P prop_InsertPreservesEquiv)
  , ("prop_DeletePreservesEquiv", P prop_DeletePreservesEquiv)
  , ("prop_UnionPreservesEquiv", P prop_UnionPreservesEquiv)
  , ("prop_FindPreservesEquiv", P prop_FindPreservesEquiv)
  , ("prop_InsertComplete", P prop_InsertComplete)
  , ("prop_InsertCompleteForDelete", P prop_InsertCompleteForDelete)
  , ("prop_InsertCompleteForUnion", P prop_InsertCompleteForUnion)
  , ("prop_NilModel", P prop_NilModel)
  , ("prop_InsertModel", P prop_InsertModel)
  , ("prop_DeleteModel", P prop_DeleteModel)
  , ("prop_UnionModel", P prop_UnionModel)
  , ("prop_FindModel", P prop_FindModel)
  ]

search :: Int -> P -> IO (Maybe (Int, [String], [String]))
search maxN (P p) = go 0
  where
    go n | n > maxN = return Nothing
         | otherwise = do
             r <- evaluate (firstFalse (cases n p))
             case r of
               Just (hs, fs) -> return (Just (n, hs, fs))
               Nothing -> go (n + 1)
    firstFalse cs = case [ (hs, fs) | (False, hs, fs) <- cs ] of
      (x : _) -> Just x
      [] -> Nothing

main :: IO ()
main = do
  (maxS : secs : only) <- getArgs
  hSetBuffering stdout LineBuffering
  let sel = [ x | x@(n, _) <- props, null only || n `elem` only ]
  mapM_ (\(name, p) -> do
          r <- timeout (read secs * 1000000) (search (read maxS) p)
          putStrLn $ case r of
            Nothing -> "{\"prop\": \"" ++ name ++ "\", \"result\": \"timeout\"}"
            Just Nothing -> "{\"prop\": \"" ++ name ++ "\", \"result\": \"none\", \"maxsize\": " ++ maxS ++ "}"
            Just (Just (n, hs, fs)) -> "{\"prop\": \"" ++ name ++ "\", \"result\": \"cex\", \"size\": " ++ show n
                                      ++ ", \"haskell\": " ++ show (unwords hs) ++ ", \"fol\": " ++ show fs ++ "}") sel
