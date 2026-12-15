-- | Stand-in for TIP's Tip module (the tip-org/benchmarks Haskell sources),
-- for GHC and hs2fol: properties are Bool-valued.
module Tip where

infix 3 ===, =/=
infixr 0 ==>

(===) :: Eq a => a -> a -> Bool
x === y = x == y

(==>) :: Bool -> Bool -> Bool
False ==> _ = True
True ==> p = p

-- TIP's  question b  asks for an x with  b x : the property is  not b
question :: Bool -> Bool
question b = not b

(=/=) :: Eq a => a -> a -> Bool
x =/= y = not (x == y)

-- TIP's  neg b : the property  b  is expected to be false
neg :: Bool -> Bool
neg b = not b
