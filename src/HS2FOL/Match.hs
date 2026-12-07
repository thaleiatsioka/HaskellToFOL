-- | Pattern-match compilation (the classic algorithm of Wadler,
-- "Efficient compilation of pattern matching", SLPJ 1987, ch. 5).
--
-- The output only contains case expressions on variables whose
-- alternatives list *every* constructor of the datatype exactly once with
-- variable sub-patterns.  Default (catch-all) clauses are expanded into the
-- remaining constructors, and guards fall through to the following
-- clauses.  When such a tree is turned into equations, the equations are
-- therefore pairwise non-overlapping, which is what makes the translation
-- sound in first-order logic.  Missing cases become 'EFail' (no equation).
module HS2FOL.Match
  ( compileFun
  , MFun(..)
  , ConTable
  , mkConTable
  , conArity
  ) where

import Control.Monad
import Control.Monad.State.Strict
import qualified Data.Map as M
import Data.List (isPrefixOf)

import HS2FOL.Syntax
import HS2FOL.Specialise (SFun(..))

-- | constructor -> (all constructors of its type with their arities)
type ConTable = M.Map Name [(Name, Int)]

mkConTable :: [DataDecl] -> ConTable
mkConTable ds = M.fromList
  [ (c, [ (c', length ts') | (c', ts') <- dataCons d ]) | d <- ds, (c, _) <- dataCons d ]

conArity :: ConTable -> Name -> Int
conArity tbl c = case M.lookup c tbl of
  Just cs -> maybe 0 id (lookup c cs)
  Nothing -> 0

data MFun = MFun
  { mfName   :: Name
  , mfParams :: [Name]
  , mfBody   :: Expr
  , mfHsName :: String
  , mfType   :: Type
  }

type M a = StateT Int (Either String) a

freshM :: Name -> M Name
freshM base = do
  n <- get
  put (n + 1)
  return (baseName base ++ "%m" ++ show n)

compileFun :: ConTable -> SFun -> Either String MFun
compileFun tbl f = evalStateT go 0
  where
    go = if null (sfClauses f) then primFun else normal
    normal = do
      let cls = sfClauses f
          arities = [ length ps | Clause ps _ <- cls ]
      unless (all (== head arities) arities) $
        lift (Left ("equations of `" ++ sfName f ++ "' have different numbers of arguments"))
      let n = head arities
          names = [ case [ x | Clause ps _ <- cls, PVar x <- [ps !! i] ] of
                      (x : _) -> x
                      [] -> "x"
                  | i <- [0 .. n - 1] ]
      params <- mapM freshM names
      rows <- forM cls $ \(Clause ps rhs) -> (,) ps <$> compileRhs rhs
      body <- match tbl params rows EFail
      return MFun { mfName = sfName f, mfParams = params, mfBody = body
                  , mfHsName = sfHsName f, mfType = sfType f }

    -- a primitive (prim*): no equations; its meaning comes from the prover
    primFun = do
      unless ("prim" `isPrefixOf` sfHsName f) $
        lift (Left ("function `" ++ sfName f ++ "' has no equations"))
      let arity = length (funArgs (sfType f))
      params <- mapM freshM [ "x" | _ <- [1 .. arity] ]
      return MFun { mfName = sfName f, mfParams = params, mfBody = EFail
                  , mfHsName = sfHsName f, mfType = sfType f }
    funArgs t = case t of
      TFun a b -> a : funArgs b
      _ -> []

    compileRhs (Plain e) = Plain <$> compileExpr e
    compileRhs (Guarded gs) = Guarded <$> mapM (\(g, e) -> (,) <$> compileExpr g <*> compileExpr e) gs

    compileExpr :: Expr -> M Expr
    compileExpr e = case e of
      ECase s alts -> do
        s' <- compileExpr s
        rows <- forM alts $ \(Alt p r) -> (,) [p] <$> compileRhs r
        case s' of
          EVar v _ | '%' `elem` v -> match tbl [v] rows EFail
          _ -> do
            u <- freshM "c"
            ELet u s' <$> match tbl [u] rows EFail
      EApp a b -> EApp <$> compileExpr a <*> compileExpr b
      ELam x b i -> (\b' -> ELam x b' i) <$> compileExpr b
      ELet x a b -> ELet x <$> compileExpr a <*> compileExpr b
      _ -> return e

match :: ConTable -> [Name] -> [([Pat], Rhs)] -> Expr -> M Expr
match _ [] rows d = return (foldr rhsE d (map snd rows))
  where
    rhsE (Plain e) _ = e
    rhsE (Guarded gs) rest = foldr (\(g, e) r -> guardE g e r) rest gs
    guardE (ECon "True") e _ = e
    guardE g e r = ECase g [Alt (PCon "True" []) (Plain e), Alt (PCon "False" []) (Plain r)]
match tbl (u : us) rows0 d = do
  let rows = map (normalise u) rows0
  foldM (\rest grp -> matchGroup grp rest) d (reverse (groups rows))
  where
    groups [] = []
    groups (r : rs) =
      let (same, others) = span (\r' -> isWild r' == isWild r) rs
      in (r : same) : groups others
    isWild (PWild : _, _) = True
    isWild _ = False

    matchGroup grp rest
      | isWild (head grp) = match tbl us [ (ps, r) | (_ : ps, r) <- grp ] rest
      | otherwise = do
          let PCon c0 _ = head (fst (head grp))
              allCons = M.findWithDefault [(c0, 0)] c0 tbl
          alts <- forM allCons $ \(c, k) -> do
            let rowsC = [ (qs ++ ps, r) | (PCon c' qs : ps, r) <- grp, c' == c ]
                names = [ case [ x | (qs, _) <- [ (qs', ()) | (PCon c' qs' : _, _) <- grp, c' == c ], PVar x <- [qs !! i] ] of
                            (x : _) -> x
                            [] -> "y"
                        | i <- [0 .. k - 1] ]
            vs <- mapM freshM names
            body <- if null rowsC then return rest else match tbl (vs ++ us) rowsC rest
            return (Alt (PCon c (map PVar vs)) (Plain body))
          return (ECase (EVar u []) alts)

-- | Remove as-patterns and variable patterns in the first column by
-- substituting the scrutinised variable.
normalise :: Name -> ([Pat], Rhs) -> ([Pat], Rhs)
normalise u (p : ps, rhs) = case p of
  PVar x -> (PWild : ps, substRhs x rhs)
  PAs x q -> normalise u (q : ps, substRhs x rhs)
  _ -> (p : ps, rhs)
  where
    substRhs x r = let s = M.singleton x (EVar u []) in case r of
      Plain e -> Plain (substE s e)
      Guarded gs -> Guarded [ (substE s g, substE s e) | (g, e) <- gs ]
normalise _ r = r
