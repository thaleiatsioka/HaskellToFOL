-- | Bool versions of QuickCheck's (==>), (===), Property, so that the
-- properties of Spec.hs can be evaluated directly (MinCex.hs).
module QCBool ((==>), (===), Property) where

type Property = Bool

infixr 0 ==>
(==>) :: Bool -> Bool -> Bool
False ==> _ = True
True ==> b = b

infix 4 ===
(===) :: Eq a => a -> a -> Bool
(===) = (==)
