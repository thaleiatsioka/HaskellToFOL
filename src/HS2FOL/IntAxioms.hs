-- | --int-axioms: Int as an inductive datatype (Agda's representation),
--
-- > data Int = IPos INat | INegSuc INat      -- IPos n = n,  INegSuc n = -(n+1)
--
-- on top of private unary naturals  data INat = IZero | ISuc INat.  Every
-- integer has exactly one representation, so the provers' free equality on
-- constructor terms is integer equality, and the Int primitives get
-- ordinary equations (defined by pattern matching below), which every
-- prover can use.  Integer literals become constructor terms.
module HS2FOL.IntAxioms (intAxiomsPrelude, intLitsToCons, intOfHCon) where

import Data.List (isPrefixOf)

import HS2FOL.Syntax
import HS2FOL.Specialise (SFun (..))

-- | Replace the primitive Int section of the Prelude by the equational one.
intAxiomsPrelude :: String -> String
intAxiomsPrelude src = unlines (go (lines src))
  where
    go [] = []
    go (l : ls)
      | l == "data Int" =
          let rest = drop 1 (dropWhile (not . ("primNegateInt ::" `isPrefixOf`)) ls)
          in intSection ++ go rest
      | otherwise = l : go ls

intSection :: [String]
intSection =
  [ "data INat = IZero | ISuc INat"
  , "data Int = IPos INat | INegSuc INat"
  , ""
  , "iNatEq :: INat -> INat -> Bool"
  , "iNatEq IZero IZero = True"
  , "iNatEq IZero (ISuc _) = False"
  , "iNatEq (ISuc _) IZero = False"
  , "iNatEq (ISuc m) (ISuc n) = iNatEq m n"
  , ""
  , "iNatLt :: INat -> INat -> Bool"
  , "iNatLt _ IZero = False"
  , "iNatLt IZero (ISuc _) = True"
  , "iNatLt (ISuc m) (ISuc n) = iNatLt m n"
  , ""
  , "iNatLe :: INat -> INat -> Bool"
  , "iNatLe IZero _ = True"
  , "iNatLe (ISuc _) IZero = False"
  , "iNatLe (ISuc m) (ISuc n) = iNatLe m n"
  , ""
  , "iNatPlus :: INat -> INat -> INat"
  , "iNatPlus IZero n = n"
  , "iNatPlus (ISuc m) n = ISuc (iNatPlus m n)"
  , ""
  , "iNatTimes :: INat -> INat -> INat"
  , "iNatTimes IZero _ = IZero"
  , "iNatTimes (ISuc m) n = iNatPlus n (iNatTimes m n)"
  , ""
  , "-- truncated subtraction"
  , "iNatSub :: INat -> INat -> INat"
  , "iNatSub m IZero = m"
  , "iNatSub IZero (ISuc _) = IZero"
  , "iNatSub (ISuc m) (ISuc n) = iNatSub m n"
  , ""
  , "-- quotient and remainder for a positive divisor"
  , "iNatDiv :: INat -> INat -> INat"
  , "iNatDiv m n = if iNatLt m n then IZero else ISuc (iNatDiv (iNatSub m n) n)"
  , ""
  , "iNatMod :: INat -> INat -> INat"
  , "iNatMod m n = if iNatLt m n then m else iNatMod (iNatSub m n) n"
  , ""
  , "-- m - n as an Int"
  , "iNatMinus :: INat -> INat -> Int"
  , "iNatMinus m IZero = IPos m"
  , "iNatMinus IZero (ISuc n) = INegSuc n"
  , "iNatMinus (ISuc m) (ISuc n) = iNatMinus m n"
  , ""
  , "-- -n as an Int"
  , "iNatNeg :: INat -> Int"
  , "iNatNeg IZero = IPos IZero"
  , "iNatNeg (ISuc n) = INegSuc n"
  , ""
  , "primEqInt :: Int -> Int -> Bool"
  , "primEqInt (IPos m) (IPos n) = iNatEq m n"
  , "primEqInt (IPos _) (INegSuc _) = False"
  , "primEqInt (INegSuc _) (IPos _) = False"
  , "primEqInt (INegSuc m) (INegSuc n) = iNatEq m n"
  , ""
  , "primLtInt :: Int -> Int -> Bool"
  , "primLtInt (IPos m) (IPos n) = iNatLt m n"
  , "primLtInt (IPos _) (INegSuc _) = False"
  , "primLtInt (INegSuc _) (IPos _) = True"
  , "primLtInt (INegSuc m) (INegSuc n) = iNatLt n m"
  , ""
  , "primLeInt :: Int -> Int -> Bool"
  , "primLeInt (IPos m) (IPos n) = iNatLe m n"
  , "primLeInt (IPos _) (INegSuc _) = False"
  , "primLeInt (INegSuc _) (IPos _) = True"
  , "primLeInt (INegSuc m) (INegSuc n) = iNatLe n m"
  , ""
  , "primNegateInt :: Int -> Int"
  , "primNegateInt (IPos n) = iNatNeg n"
  , "primNegateInt (INegSuc n) = IPos (ISuc n)"
  , ""
  , "primPlusInt :: Int -> Int -> Int"
  , "primPlusInt (IPos m) (IPos n) = IPos (iNatPlus m n)"
  , "primPlusInt (IPos m) (INegSuc n) = iNatMinus m (ISuc n)"
  , "primPlusInt (INegSuc m) (IPos n) = iNatMinus n (ISuc m)"
  , "primPlusInt (INegSuc m) (INegSuc n) = INegSuc (ISuc (iNatPlus m n))"
  , ""
  , "primMinusInt :: Int -> Int -> Int"
  , "primMinusInt x y = primPlusInt x (primNegateInt y)"
  , ""
  , "primTimesInt :: Int -> Int -> Int"
  , "primTimesInt (IPos m) (IPos n) = IPos (iNatTimes m n)"
  , "primTimesInt (IPos m) (INegSuc n) = iNatNeg (iNatTimes m (ISuc n))"
  , "primTimesInt (INegSuc m) (IPos n) = iNatNeg (iNatTimes (ISuc m) n)"
  , "primTimesInt (INegSuc m) (INegSuc n) = IPos (iNatTimes (ISuc m) (ISuc n))"
  , ""
  , "-- Haskell's div rounds towards minus infinity; division by 0 is undefined"
  , "primDivInt :: Int -> Int -> Int"
  , "primDivInt (IPos m) (IPos (ISuc n)) = IPos (iNatDiv m (ISuc n))"
  , "primDivInt (IPos m) (INegSuc n) = iNatNeg (iNatDiv (iNatPlus m n) (ISuc n))"
  , "primDivInt (INegSuc m) (IPos (ISuc n)) = INegSuc (iNatDiv m (ISuc n))"
  , "primDivInt (INegSuc m) (INegSuc n) = IPos (iNatDiv (ISuc m) (ISuc n))"
  , ""
  , "-- mod has the sign of the divisor:  x == y * div x y + mod x y"
  , "primModInt :: Int -> Int -> Int"
  , "primModInt (IPos m) (IPos (ISuc n)) = IPos (iNatMod m (ISuc n))"
  , "primModInt x y = primMinusInt x (primTimesInt y (primDivInt x y))"
  ]

-- | Integer literals (at type Int, after specialisation) as constructor terms.
intLitsToCons :: SFun -> SFun
intLitsToCons f = f { sfClauses = map cl (sfClauses f) }
  where
    cl (Clause ps r) = Clause ps (rhs r)
    rhs (Plain e) = Plain (ex e)
    rhs (Guarded gs) = Guarded [ (ex g, ex e) | (g, e) <- gs ]
    ex e = case e of
      ELit n (TCon "Int" []) -> intExpr n
      EApp a b -> EApp (ex a) (ex b)
      ELam x b i -> ELam x (ex b) i
      ECase sc alts -> ECase (ex sc) [ Alt p (rhs r) | Alt p r <- alts ]
      ELet x a b -> ELet x (ex a) (ex b)
      _ -> e

intExpr :: Integer -> Expr
intExpr n
  | n >= 0 = EApp (ECon "IPos") (nat n)
  | otherwise = EApp (ECon "INegSuc") (nat (negate n - 1))
  where
    nat 0 = ECon "IZero"
    nat k = EApp (ECon "ISuc") (nat (k - 1))

-- | The value of an Int constructor term, given a reader for its INat
-- argument (Nothing if it cannot be read).
intOfHCon :: String -> Maybe Integer -> Maybe Integer
intOfHCon "IPos" (Just k) = Just k
intOfHCon "INegSuc" (Just k) = Just (negate k - 1)
intOfHCon _ _ = Nothing
