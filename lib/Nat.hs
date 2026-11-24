-- | Peano natural numbers, used instead of Int (which hs2fol keeps
-- abstract).  This module is compiled by GHC *and* read by hs2fol, so it
-- only uses the supported subset; GHC-only methods (fromInteger, abs,
-- signum, show) are ignored by hs2fol.
module Nat
  ( Nat(..)
  , toNat, fromNat
  , length, (!!), take, drop, replicate, splitAt
  ) where

import Prelude hiding (length, (!!), take, drop, replicate, splitAt)

data Nat = Zero | Suc Nat
  deriving (Eq)

instance Show Nat where
  show n = show (fromNat n)

instance Ord Nat where
  Zero <= _ = True
  Suc _ <= Zero = False
  Suc m <= Suc n = m <= n
  Zero < Zero = False
  Zero < Suc _ = True
  Suc _ < Zero = False
  Suc m < Suc n = m < n

instance Num Nat where
  Zero + n = n
  Suc m + n = Suc (m + n)
  Zero * _ = Zero
  Suc m * n = n + (m * n)
  m - Zero = m
  Zero - Suc _ = Zero
  Suc m - Suc n = m - n
  fromInteger k = toNat k
  abs n = n
  signum Zero = Zero
  signum _ = Suc Zero

toNat :: Integer -> Nat
toNat k = if k <= 0 then Zero else Suc (toNat (k - 1))

fromNat :: Nat -> Integer
fromNat Zero = 0
fromNat (Suc n) = 1 + fromNat n

length :: [a] -> Nat
length [] = Zero
length (_:xs) = Suc (length xs)

(!!) :: [a] -> Nat -> a
(x:_) !! Zero = x
(_:xs) !! Suc n = xs !! n
[] !! _ = error "index too large"

infixl 9 !!

take :: Nat -> [a] -> [a]
take Zero _ = []
take (Suc _) [] = []
take (Suc n) (x:xs) = x : take n xs

drop :: Nat -> [a] -> [a]
drop Zero xs = xs
drop (Suc _) [] = []
drop (Suc n) (_:xs) = drop n xs

replicate :: Nat -> a -> [a]
replicate Zero _ = []
replicate (Suc n) x = x : replicate n x

splitAt :: Nat -> [a] -> ([a], [a])
splitAt n xs = (take n xs, drop n xs)
