-- | Core language of hs2fol.
--
-- The front end ("HS2FOL.Frontend") turns Haskell source into this small
-- language: top-level functions defined by clauses, algebraic datatypes,
-- simple type classes and instances.  Everything else (if, guards, where,
-- sections, list comprehensions, ...) is desugared away.
module HS2FOL.Syntax where

import Data.List (nub)
import qualified Data.Map as M
import qualified Data.Set as S

type Name = String

------------------------------------------------------------------------
-- Types

data Type
  = TVar Name
  | TCon Name [Type]          -- ^ "[]" for lists, "(,)" for pairs, "()" for unit
  | TFun Type Type
  deriving (Eq, Ord, Show, Read)

data Pred = Pred Name Type    -- ^ class constraint  C t
  deriving (Eq, Ord, Show, Read)

data Scheme = Forall [Name] [Pred] Type
  deriving (Eq, Show)

tBool, tNat :: Type
tBool = TCon "Bool" []
tNat  = TCon "Nat" []

tList :: Type -> Type
tList t = TCon "[]" [t]

funArgs :: Type -> ([Type], Type)
funArgs (TFun a b) = let (as, r) = funArgs b in (a : as, r)
funArgs t = ([], t)

tyVars :: Type -> [Name]
tyVars t = nub (go t)
  where
    go (TVar a) = [a]
    go (TCon _ ts) = concatMap go ts
    go (TFun a b) = go a ++ go b

substTy :: M.Map Name Type -> Type -> Type
substTy s t = case t of
  TVar a -> M.findWithDefault t a s
  TCon c ts -> TCon c (map (substTy s) ts)
  TFun a b -> TFun (substTy s a) (substTy s b)

-- | Haskell-like rendering of a type (for messages and for the back-mapper).
showType :: Type -> String
showType = go 0
  where
    go :: Int -> Type -> String
    go _ (TVar a) = a
    go _ (TCon "[]" [t]) = "[" ++ go 0 t ++ "]"
    go _ (TCon c ts) | isTupleName c = "(" ++ commaSep (map (go 0) ts) ++ ")"
    go _ (TCon c []) = c
    go p (TCon c ts) = paren (p > 1) (unwords (c : map (go 2) ts))
    go p (TFun a b) = paren (p > 0) (go 1 a ++ " -> " ++ go 0 b)
    paren True s = "(" ++ s ++ ")"
    paren False s = s
    commaSep = foldr1 (\a b -> a ++ ", " ++ b)

isTupleName :: Name -> Bool
isTupleName ('(' : ',' : _) = True
isTupleName _ = False

tupleName :: Int -> Name
tupleName n = "(" ++ replicate (n - 1) ',' ++ ")"

------------------------------------------------------------------------
-- Patterns and expressions

data Pat
  = PVar Name
  | PWild
  | PCon Name [Pat]
  | PAs Name Pat
  deriving (Eq, Show)

-- | Extra information carried by a lambda: its original source text, used
-- by the back-mapper to print lambda closures found in counterexamples.
newtype LamInfo = LamInfo String
  deriving (Eq, Show)

data Expr
  = EVar Name [Type]          -- ^ variable / global; after type inference the
                              --   list holds the instantiation of its scheme
  | ECon Name
  | ELit Integer Type         -- ^ numeric literal (type filled in by inference)
  | EApp Expr Expr
  | ELam Name Expr LamInfo
  | ECase Expr [Alt]
  | ELet Name Expr Expr       -- ^ non-recursive local binding
  | EFail                     -- ^ pattern-match failure / error / undefined
  deriving (Eq, Show)

data Alt = Alt Pat Rhs
  deriving (Eq, Show)

data Rhs
  = Plain Expr
  | Guarded [(Expr, Expr)]    -- ^ guards, falling through when all fail
  deriving (Eq, Show)

data Clause = Clause [Pat] Rhs
  deriving (Eq, Show)

------------------------------------------------------------------------
-- Declarations

data FunDecl = FunDecl
  { funName    :: Name
  , funClauses :: [Clause]
  , funSig     :: Maybe Scheme   -- ^ declared type signature, if any
  , funOrigin  :: Origin
  }
  deriving (Show)

-- | Where a function comes from (used for naming and back-mapping).
data Origin
  = OUser                        -- ^ ordinary top-level function
  | OLocal Name Name             -- ^ lambda-lifted local function (outer, local)
  | OMethod Name Name Type       -- ^ instance method (class, method, instance head)
  | ODefault Name Name           -- ^ class default method (class, method)
  deriving (Show)

data DataDecl = DataDecl
  { dataName   :: Name
  , dataParams :: [Name]
  , dataCons   :: [(Name, [Type])]
  , dataFields :: [(Name, [Maybe Name])]   -- ^ record field names per constructor
  }
  deriving (Show, Read, Eq)

data ClassDecl = ClassDecl
  { className    :: Name
  , classVar     :: Name
  , classMethods :: [(Name, Type)]       -- ^ method types mention classVar
  , classDefaults :: [FunDecl]           -- ^ default method definitions
  }
  deriving (Show)

data InstDecl = InstDecl
  { instClass   :: Name
  , instHead    :: Type                  -- ^ e.g. TCon "[]" [TVar "a"]
  , instContext :: [Pred]
  , instMethods :: [FunDecl]
  }
  deriving (Show)

data Program = Program
  { progData      :: [DataDecl]
  , progSynonyms  :: M.Map Name ([Name], Type)
  , progClasses   :: [ClassDecl]
  , progInstances :: [InstDecl]
  , progFuns      :: [FunDecl]
  }
  deriving (Show)

emptyProgram :: Program
emptyProgram = Program [] M.empty [] [] []

------------------------------------------------------------------------
-- Free variables and substitution

-- | Pattern variables bound by a pattern.
patVars :: Pat -> [Name]
patVars p = case p of
  PVar x -> [x]
  PWild -> []
  PCon _ ps -> concatMap patVars ps
  PAs x q -> x : patVars q

-- | Free (local) variables of an expression, in order of first occurrence.
-- Globals are excluded by the caller via the predicate.
freeVars :: (Name -> Bool) -> Expr -> [Name]
freeVars isGlobal e0 = nub (go S.empty e0)
  where
    go bound e = case e of
      EVar x _ | x `S.member` bound || isGlobal x -> []
               | otherwise -> [x]
      ECon _ -> []
      ELit _ _ -> []
      EApp a b -> go bound a ++ go bound b
      ELam x b _ -> go (S.insert x bound) b
      ECase s alts -> go bound s ++ concatMap (goAlt bound) alts
      ELet x a b -> go bound a ++ go (S.insert x bound) b
      EFail -> []
    goAlt bound (Alt p rhs) = goRhs (foldr S.insert bound (patVars p)) rhs
    goRhs bound (Plain e) = go bound e
    goRhs bound (Guarded gs) = concat [go bound g ++ go bound e | (g, e) <- gs]

-- | Substitution of expressions for variables.  All binders are unique
-- after the front end's renaming, so no capture can happen.
substE :: M.Map Name Expr -> Expr -> Expr
substE s e | M.null s = e
substE s e = case e of
  EVar x _ -> M.findWithDefault e x s
  ECon _ -> e
  ELit _ _ -> e
  EApp a b -> EApp (substE s a) (substE s b)
  ELam x b i -> ELam x (substE (M.delete x s) b) i
  ECase sc alts -> ECase (substE s sc) (map substAlt alts)
  ELet x a b -> ELet x (substE s a) (substE (M.delete x s) b)
  EFail -> EFail
  where
    substAlt (Alt p rhs) =
      let s' = foldr M.delete s (patVars p)
      in Alt p (substRhs s' rhs)
    substRhs s' (Plain x) = Plain (substE s' x)
    substRhs s' (Guarded gs) = Guarded [(substE s' g, substE s' x) | (g, x) <- gs]

-- | Split an application spine.
spine :: Expr -> (Expr, [Expr])
spine = go []
  where
    go acc (EApp f a) = go (a : acc) f
    go acc f = (f, acc)

apps :: Expr -> [Expr] -> Expr
apps = foldl EApp

eTrue, eFalse :: Expr
eTrue = ECon "True"
eFalse = ECon "False"

-- | Strip the uniqueness suffix that the front end adds to local names.
baseName :: Name -> Name
baseName n = case break (== '%') n of
  (b, _) -> b
