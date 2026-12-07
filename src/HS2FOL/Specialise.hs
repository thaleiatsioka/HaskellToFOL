-- | Monomorphisation of overloading.
--
-- Starting from a property, every reference to an overloaded name is
-- resolved at the types it is used at:
--
--   * class methods become instance-specific functions:
--     @(==)@ at @Nat@ becomes @eqNat@, at @[Nat]@ @eqList_Nat@
--   * functions with class constraints are copied per instantiation:
--     @elem@ at @Nat@ becomes @elem_Nat@
--   * functions without constraints are kept polymorphic (untyped FOL)
--   * numeric literals at type Nat become @Suc (... Zero)@
--
-- Only functions reachable from the property are kept.
module HS2FOL.Specialise
  ( specialise
  , SFun(..)
  , SProgram(..)
  , mangleType
  , methodBase
  ) where

import Control.Monad
import Control.Monad.State.Strict
import Data.List (isInfixOf, intercalate, nub)
import qualified Data.Map as M
import qualified Data.Set as S

import HS2FOL.Syntax
import HS2FOL.Types

data SFun = SFun
  { sfName    :: Name        -- ^ specialised name (e.g. eqNat)
  , sfClauses :: [Clause]
  , sfHsName  :: String      -- ^ Haskell name, for printing (e.g. ==)
  , sfType    :: Type        -- ^ type with type variables defaulted to Nat
  }

data SProgram = SProgram
  { spRoot :: SFun
  , spFuns :: [SFun]         -- ^ including the root
  , spData :: [DataDecl]
  }

data SS = SS
  { ssDone  :: M.Map Name ()           -- ^ specialised names already requested
  , ssQueue :: [(Name, Name, M.Map Name Type)]   -- ^ (spec name, key, subst)
  , ssOut   :: [SFun]
  }

type SM a = StateT SS (Either String) a

-- | Method names as they appear in FOL symbols.
methodBase :: Name -> Name
methodBase m = case m of
  "==" -> "eq"
  "/=" -> "neq"
  "<" -> "lt"
  "<=" -> "le"
  ">" -> "gt"
  ">=" -> "ge"
  "+" -> "plus"
  "-" -> "minus"
  "*" -> "times"
  _ -> m

mangleType :: Type -> String
mangleType t = case t of
  TCon "[]" [a] -> "List_" ++ mangleType a
  TCon "()" [] -> "Unit"
  TCon c ts | isTupleName c -> (if length ts == 2 then "Pair" else "Tuple" ++ show (length ts))
                               ++ concatMap (("_" ++) . mangleType) ts
  TCon c [] -> c
  TCon c ts -> c ++ concatMap (("_" ++) . mangleType) ts
  TFun a b -> "Fun_" ++ mangleType a ++ "_" ++ mangleType b
  TVar _ -> "Nat"

-- | Ambiguous type variables default to Nat (or to Int if the program has
-- no Nat).
defaultTo :: Type -> Type -> Type
defaultTo d t = substTy (M.fromList [ (v, d) | v <- tyVars t ]) t

specialise :: Typed -> Name -> Either String SProgram
specialise typed root = do
  let explain e = e ++ concat [ "; `" ++ x ++ "': " ++ e' | (x, e') <- M.toList (tyErrors typed)
                                , ("`" ++ x ++ "'") `isInfixOf` e ]
  info <- maybe (Left (case M.lookup root (tyErrors typed) of
                         Just e -> "`" ++ root ++ "' cannot be translated: " ++ explain e
                         Nothing -> "no property called `" ++ root ++ "'")) Right (M.lookup root (tyFuns typed))
  let Forall qvs _ _ = tfScheme info
      s0 = M.fromList [ (v, dflt) | v <- qvs ]
  out <- execStateT (request root root s0 >> loop) (SS M.empty [] [])
  let funs = reverse (ssOut out)
      rootF = head [ f | f <- funs, sfName f == root ]
  return SProgram { spRoot = rootF, spFuns = funs, spData = tyData typed }
  where
    dflt = if any ((== "Nat") . dataName) (tyData typed) then tNat else TCon "Int" []
    defaultNat = defaultTo dflt
    funs = tyFuns typed
    methodClass = M.fromList [ (m, c) | (c, ci) <- M.toList (tyClasses typed), m <- M.keys (ciMethods ci) ]

    request :: Name -> Name -> M.Map Name Type -> SM Name
    request name key s = do
      done <- gets ssDone
      unless (name `M.member` done) $
        modify $ \st -> st { ssDone = M.insert name () (ssDone st)
                           , ssQueue = ssQueue st ++ [(name, key, s)] }
      return name

    loop = do
      q <- gets ssQueue
      case q of
        [] -> return ()
        ((name, key, s) : rest) -> do
          modify $ \st -> st { ssQueue = rest }
          let info = funs M.! key
              Forall _ ps t = tfScheme info
              cvs = [ v | Pred _ (TVar v) <- ps ]
              ty | name == root = defaultNat (substTy s t)
                 | otherwise = substTy (M.filterWithKey (\k _ -> k `elem` cvs) s) t
          cls <- mapM (specClause s) (tfClauses info)
          let hs = case tfOrigin info of
                OMethod _ m _ -> m
                ODefault _ m -> m
                _ -> key
          modify $ \st -> st { ssOut = SFun name cls hs ty : ssOut st }
          loop

    specClause s (Clause ps rhs) = Clause ps <$> specRhs s rhs
    specRhs s (Plain e) = Plain <$> specExpr s e
    specRhs s (Guarded gs) = Guarded <$> mapM (\(g, e) -> (,) <$> specExpr s g <*> specExpr s e) gs

    specExpr :: M.Map Name Type -> Expr -> SM Expr
    specExpr s e = case e of
      EVar x ts
        | '%' `elem` x -> return (EVar x [])
        | otherwise -> do
            n <- resolve x (map (defaultNat . substTy s) ts)
            return (EVar n [])
      ELit n t -> case defaultNat (substTy s t) of
        TCon "Nat" [] | n >= 0 -> return (natExpr n)
        TCon "Int" [] -> return (ELit n (TCon "Int" []))
        t' -> lift (Left ("numeric literal " ++ show n ++ " at type " ++ showType t'
                          ++ ": only Nat (non-negative) and Int literals are supported"))
      EApp a b -> EApp <$> specExpr s a <*> specExpr s b
      ELam x b i -> (\b' -> ELam x b' i) <$> specExpr s b
      ECase sc alts -> ECase <$> specExpr s sc <*> mapM (\(Alt p r) -> Alt p <$> specRhs s r) alts
      ELet x a b -> ELet x <$> specExpr s a <*> specExpr s b
      _ -> return e

    resolve :: Name -> [Type] -> SM Name
    resolve x ts = case M.lookup x methodClass of
      Just cls -> resolveMethod cls x (head ts)
      Nothing -> case M.lookup x funs of
        Nothing -> lift (Left (case M.lookup x (tyErrors typed) of
                     Just err -> "`" ++ x ++ "' cannot be translated: " ++ err
                     Nothing -> "unknown function `" ++ x ++ "'"))
        Just info -> do
          let Forall qvs ps _ = tfScheme info
              s = M.fromList (zip qvs ts)
              cvs = nub [ v | Pred _ (TVar v) <- ps ]
              name | null cvs = x
                   | otherwise = x ++ "_" ++ intercalate "_" [ mangleType (M.findWithDefault dflt v s) | v <- cvs ]
          request name x s

    resolveMethod cls m t = do
      let ci = tyClasses typed M.! cls
          inst = [ i | i <- tyInstances typed, iiClass i == cls, sameHead (iiHead i) t ]
      key <- case inst of
        (i : _) | Just k <- M.lookup m (iiMethods i) -> return k
        (_ : _) | Just k <- M.lookup m (ciDefaults ci) -> return k
        (_ : _) -> lift (Left ("instance " ++ cls ++ " " ++ showType t ++ " does not define `" ++ m ++ "'"))
        [] -> lift (Left ("no instance " ++ cls ++ " " ++ showType t))
      let info = funs M.! key
          Forall qvs _ _ = tfScheme info
          Just hd = tfHead info
          s0 = maybe M.empty id (matchTy' hd t)
          s = M.union s0 (M.fromList [ (v, dflt) | v <- qvs ])
      request (methodBase m ++ mangleType t) key s

    sameHead (TCon a _) (TCon b _) = a == b
    sameHead _ _ = False

natExpr :: Integer -> Expr
natExpr 0 = ECon "Zero"
natExpr n = EApp (ECon "Suc") (natExpr (n - 1))

matchTy' :: Type -> Type -> Maybe (M.Map Name Type)
matchTy' pat t = go pat t M.empty
  where
    go (TVar a) ty s = case M.lookup a s of
      Nothing -> Just (M.insert a ty s)
      Just ty' | ty' == ty -> Just s
               | otherwise -> Nothing
    go (TCon c ps) (TCon c' ts) s | c == c' && length ps == length ts = foldM (\s' (p, x) -> go p x s') s (zip ps ts)
    go (TFun a b) (TFun c d) s = go a c s >>= go b d
    go _ _ _ = Nothing

_unusedS :: S.Set ()
_unusedS = S.empty
