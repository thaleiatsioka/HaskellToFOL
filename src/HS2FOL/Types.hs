{-# LANGUAGE TupleSections #-}
-- | Type inference (Hindley-Milner with single-parameter type classes).
--
-- The result is an elaborated program: every occurrence of a global name
-- @EVar g ts@ records the types at which g's type scheme was instantiated,
-- and every literal records its type.  This is what the specialiser needs
-- to monomorphise overloading.
module HS2FOL.Types
  ( typecheck
  , Typed(..)
  , TFunInfo(..)
  , InstInfo(..)
  , ClassInfo(..)
  , expandSyn
  , conSchemeMap
  ) where

import Control.Monad
import Control.Monad.State.Strict
import Data.Graph (stronglyConnComp, flattenSCC)
import Data.List (nub, (\\))
import Data.Maybe (fromMaybe, isJust)
import qualified Data.Map as M
import qualified Data.Set as S

import HS2FOL.Syntax

data TFunInfo = TFunInfo
  { tfKey     :: Name          -- ^ unique key: function name, or $inst/$dm key
  , tfScheme  :: Scheme
  , tfClauses :: [Clause]
  , tfOrigin  :: Origin
  , tfHead    :: Maybe Type    -- ^ for instance/default methods: the instance
                               --   head (resp. class variable) in terms of
                               --   the scheme's type variables
  }

data InstInfo = InstInfo
  { iiClass   :: Name
  , iiHead    :: Type
  , iiContext :: [Pred]
  , iiMethods :: M.Map Name Name     -- ^ method -> function key
  }

data ClassInfo = ClassInfo
  { ciVar      :: Name
  , ciMethods  :: M.Map Name Type
  , ciDefaults :: M.Map Name Name    -- ^ method -> function key of default
  }

data Typed = Typed
  { tyFuns      :: M.Map Name TFunInfo
  , tyInstances :: [InstInfo]
  , tyClasses   :: M.Map Name ClassInfo
  , tyData      :: [DataDecl]
  , tyCons      :: M.Map Name Scheme
  , tyErrors    :: M.Map Name String   -- ^ definitions that could not be typed
  }

------------------------------------------------------------------------

data TcState = TcState
  { tcSubst :: M.Map Name Type
  , tcCount :: Int
  , tcPreds :: [Pred]
  }

type TC a = StateT TcState (Either String) a

tcFail :: String -> TC a
tcFail = lift . Left

freshTy :: TC Type
freshTy = do
  s <- get
  put s { tcCount = tcCount s + 1 }
  return (TVar ("t" ++ show (tcCount s)))

zonk :: Type -> TC Type
zonk t = do
  s <- gets tcSubst
  return (apply s t)

apply :: M.Map Name Type -> Type -> Type
apply s t = case t of
  TVar a -> case M.lookup a s of
    Just t' -> apply s t'
    Nothing -> t
  TCon c ts -> TCon c (map (apply s) ts)
  TFun a b -> TFun (apply s a) (apply s b)

unify :: String -> Type -> Type -> TC ()
unify ctx a b = do
  a' <- zonk a
  b' <- zonk b
  go a' b'
  where
    go (TVar x) (TVar y) | x == y = return ()
    go (TVar x) t = bind x t
    go t (TVar x) = bind x t
    go (TFun a1 b1) (TFun a2 b2) = unify ctx a1 a2 >> unify ctx b1 b2
    go (TCon c1 ts1) (TCon c2 ts2)
      | c1 == c2 && length ts1 == length ts2 = zipWithM_ (unify ctx) ts1 ts2
    go x y = tcFail ("type error in " ++ ctx ++ ": cannot match " ++ showType x ++ " with " ++ showType y)
    bind x t
      | x `elem` tyVars t = tcFail ("type error in " ++ ctx ++ ": infinite type " ++ x ++ " = " ++ showType t)
      | otherwise = modify $ \s -> s { tcSubst = M.insert x t (tcSubst s) }

instantiate :: Scheme -> TC ([Type], [Pred], Type)
instantiate (Forall vs ps t) = do
  ts <- mapM (const freshTy) vs
  let s = M.fromList (zip vs ts)
  return (ts, [ Pred c (substTy s ty) | Pred c ty <- ps ], substTy s t)

addPreds :: [Pred] -> TC ()
addPreds ps = modify $ \s -> s { tcPreds = ps ++ tcPreds s }

------------------------------------------------------------------------
-- Environment

data Env = Env
  { envGlobals :: M.Map Name Scheme
  , envGroup   :: M.Map Name Type        -- ^ monomorphic types of the current binding group
  , envLocals  :: M.Map Name Type
  , envCons    :: M.Map Name Scheme
  , envSyn     :: M.Map Name ([Name], Type)
  , envWhere   :: String
  }

expandSyn :: M.Map Name ([Name], Type) -> Type -> Type
expandSyn syn t = case t of
  TVar _ -> t
  TFun a b -> TFun (expandSyn syn a) (expandSyn syn b)
  TCon c ts -> case M.lookup c syn of
    Just (ps, body) | length ps == length ts ->
      expandSyn syn (substTy (M.fromList (zip ps (map (expandSyn syn) ts))) body)
    _ -> TCon c (map (expandSyn syn) ts)

builtinData :: [DataDecl]
builtinData =
  [ DataDecl "[]" ["a"] [("[]", []), (":", [TVar "a", TCon "[]" [TVar "a"]])] [("[]", []), (":", [Nothing, Nothing])]
  , DataDecl "()" [] [("()", [])] [("()", [])]
  ] ++
  [ DataDecl (tupleName n) vs [(tupleName n, map TVar vs)] [(tupleName n, map (const Nothing) vs)]
  | n <- [2 .. 7], let vs = [ "a" ++ show i | i <- [1 .. n] ] ]

conSchemeMap :: [DataDecl] -> M.Map Name Scheme
conSchemeMap ds = M.fromList
  [ (c, Forall (dataParams d) [] (foldr TFun (TCon (dataName d) (map TVar (dataParams d))) ts))
  | d <- ds, (c, ts) <- dataCons d ]

------------------------------------------------------------------------
-- Expressions

inferExpr :: Env -> Expr -> TC (Expr, Type)
inferExpr env e = case e of
  EVar x _
    | Just t <- M.lookup x (envLocals env) -> return (e, t)
    | Just t <- M.lookup x (envGroup env) -> return (EVar x [TCon "#group" []], t)
    | Just sc <- M.lookup x (envGlobals env) -> do
        (ts, ps, t) <- instantiate sc
        addPreds ps
        return (EVar x ts, t)
    | otherwise -> tcFail ("unknown identifier `" ++ baseName x ++ "' in " ++ envWhere env)
  ECon c -> case M.lookup c (envCons env) of
    Just sc -> do
      (_, _, t) <- instantiate sc
      return (e, t)
    Nothing -> tcFail ("unknown constructor `" ++ c ++ "' in " ++ envWhere env)
  ELit n _ -> do
    a <- freshTy
    addPreds [Pred "Num" a]
    return (ELit n a, a)
  EApp f a -> do
    (f', tf) <- inferExpr env f
    (a', ta) <- inferExpr env a
    r <- freshTy
    unify (envWhere env) tf (TFun ta r)
    return (EApp f' a', r)
  ELam x b i -> do
    a <- freshTy
    (b', tb) <- inferExpr env { envLocals = M.insert x a (envLocals env) } b
    return (ELam x b' i, TFun a tb)
  ECase s alts -> do
    (s', ts) <- inferExpr env s
    r <- freshTy
    alts' <- forM alts $ \(Alt p rhs) -> do
      (tp, binds) <- inferPat env p
      unify (envWhere env) ts tp
      let env' = env { envLocals = M.union (M.fromList binds) (envLocals env) }
      rhs' <- inferRhs env' r rhs
      return (Alt p rhs')
    return (ECase s' alts', r)
  ELet x a b -> do
    (a', ta) <- inferExpr env a
    (b', tb) <- inferExpr env { envLocals = M.insert x ta (envLocals env) } b
    return (ELet x a' b', tb)
  EFail -> do
    t <- freshTy
    return (EFail, t)

inferRhs :: Env -> Type -> Rhs -> TC Rhs
inferRhs env r rhs = case rhs of
  Plain e -> do
    (e', t) <- inferExpr env e
    unify (envWhere env) r t
    return (Plain e')
  Guarded gs -> Guarded <$> forM gs (\(g, e) -> do
    (g', tg) <- inferExpr env g
    unify (envWhere env) tg tBool
    (e', t) <- inferExpr env e
    unify (envWhere env) r t
    return (g', e'))

inferPat :: Env -> Pat -> TC (Type, [(Name, Type)])
inferPat env p = case p of
  PVar x -> do
    t <- freshTy
    return (t, [(x, t)])
  PWild -> (, []) <$> freshTy
  PAs x q -> do
    (t, bs) <- inferPat env q
    return (t, (x, t) : bs)
  PCon c ps -> case M.lookup c (envCons env) of
    Nothing -> tcFail ("unknown constructor `" ++ c ++ "' in pattern in " ++ envWhere env)
    Just sc -> do
      (_, _, t) <- instantiate sc
      let (args, res) = funArgs t
      when (length args /= length ps) $
        tcFail ("constructor `" ++ c ++ "' should have " ++ show (length args) ++ " arguments in " ++ envWhere env)
      rs <- mapM (inferPat env) ps
      zipWithM_ (unify (envWhere env)) args (map fst rs)
      return (res, concatMap snd rs)

inferClauses :: Env -> Type -> [Clause] -> TC [Clause]
inferClauses env t cls = forM cls $ \(Clause ps rhs) -> do
  rs <- mapM (inferPat env) ps
  r <- freshTy
  unify (envWhere env) t (foldr TFun r (map fst rs))
  let env' = env { envLocals = M.fromList (concatMap snd rs) }
  rhs' <- inferRhs env' r rhs
  return (Clause ps rhs')

------------------------------------------------------------------------
-- Context reduction

-- | Reduce predicates to predicates on type variables using instances.
reduce :: [InstInfo] -> String -> [Pred] -> TC [Pred]
reduce insts ctx ps = nub . concat <$> mapM red ps
  where
    red pr = do
      Pred c t <- (\(Pred c' t') -> Pred c' <$> zonk t') pr
      case t of
        TVar _ -> return [Pred c t]
        TFun _ _ -> tcFail ("no instance " ++ c ++ " for function type " ++ showType t ++ " in " ++ ctx)
        TCon k _ -> case [ i | i <- insts, iiClass i == c, headCon (iiHead i) == k ] of
          (i : _) -> do
            let Just s = matchTy (iiHead i) t
            concat <$> mapM red [ Pred c' (substTy s ty) | Pred c' ty <- iiContext i ]
          [] -> tcFail ("no instance " ++ c ++ " " ++ showType t ++ " (needed in " ++ ctx ++ ")")
    headCon (TCon k _) = k
    headCon _ = "?"

matchTy :: Type -> Type -> Maybe (M.Map Name Type)
matchTy pat t = go pat t M.empty
  where
    go (TVar a) ty s = case M.lookup a s of
      Nothing -> Just (M.insert a ty s)
      Just ty' | ty' == ty -> Just s
               | otherwise -> Nothing
    go (TCon c ps) (TCon c' ts) s | c == c' && length ps == length ts = foldM (\s' (p, x) -> go p x s') s (zip ps ts)
    go (TFun a b) (TFun c d) s = go a c s >>= go b d
    go _ _ _ = Nothing

------------------------------------------------------------------------
-- Programs

typecheck :: Program -> Either String Typed
typecheck prog = evalStateT run (TcState M.empty 0 [])
  where
    syn = progSynonyms prog
    exp' = expandSyn syn
    datas = [ d { dataCons = [ (c, map exp' ts) | (c, ts) <- dataCons d ] }
            | d <- builtinData ++ progData prog ]
    cons = conSchemeMap datas
    classNames = S.fromList (map className (progClasses prog))
    classes = M.fromList
      [ (className c, c) | c <- progClasses prog ]
    -- instances of unknown classes are ignored (Show, Arbitrary, ...)
    rawInsts = [ i | i <- progInstances prog, instClass i `S.member` classNames ]
    instKey i m = "$inst:" ++ instClass i ++ ":" ++ headName (instHead i) ++ ":" ++ m
    headName (TCon k _) = k
    headName t = showType t
    instInfos =
      [ InstInfo { iiClass = instClass i
                 , iiHead = exp' (instHead i)
                 , iiContext = instContext i
                 , iiMethods = M.fromList [ (funName f, instKey i (funName f))
                                          | f <- instMethods i
                                          , funName f `M.member` M.fromList (classMethods (classes M.! instClass i)) ] }
      | i <- rawInsts ]
    classInfos = M.fromList
      [ (className c, ClassInfo { ciVar = classVar c
                                , ciMethods = M.fromList [ (m, exp' t) | (m, t) <- classMethods c ]
                                , ciDefaults = M.fromList [ (funName f, "$dm:" ++ className c ++ ":" ++ funName f)
                                                          | f <- classDefaults c ] })
      | c <- progClasses prog ]
    methodSchemes = M.fromList
      [ (m, Forall (v : (tyVars t \\ [v])) [Pred (className c) (TVar v)] t)
      | c <- progClasses prog, let v = classVar c, (m, t0) <- classMethods c, let t = exp' t0 ]

    run = do
      let funs = progFuns prog
          funNames = S.fromList (map funName funs)
          deps f = [ g | g <- S.toList (globalRefs f), g `S.member` funNames ]
          sccs = stronglyConnComp [ (f, funName f, deps f) | f <- funs ]
          env0 = Env { envGlobals = methodSchemes, envGroup = M.empty, envLocals = M.empty
                     , envCons = cons, envSyn = syn, envWhere = "" }
      (env1, infos, errs) <- foldM (\(env, acc, errs) scc -> do
                                let fs = flattenSCC scc
                                st <- get
                                case runStateT (inferGroup env fs) st of
                                  Left err -> return (env, acc, errs ++ [ (funName f, err) | f <- fs ])
                                  Right ((env', is), st') -> do
                                    put st'
                                    return (env', acc ++ is, errs))
                             (env0, [], []) sccs
      -- default methods
      let tolerant act = do
            st <- get
            case runStateT act st of
              Left _ -> return []
              Right (x, st') -> put st' >> return [x]
      dms <- fmap concat $ forM [ (c, f) | c <- progClasses prog, f <- classDefaults c ] $ \(c, f) -> tolerant $ do
        let ci = classInfos M.! className c
            mt = ciMethods ci M.! funName f
        inferKnown env1 ("$dm:" ++ className c ++ ":" ++ funName f) f
                   mt [Pred (className c) (TVar (ciVar ci))] (TVar (ciVar ci))
      -- instance methods
      ims <- fmap concat $ forM [ (i, f) | i <- rawInsts, f <- instMethods i
                           , let ci = classInfos M.! instClass i
                           , funName f `M.member` ciMethods ci ] $ \(i, f) -> tolerant $ do
        let ci = classInfos M.! instClass i
            mt = ciMethods ci M.! funName f
            hd = exp' (instHead i)
        inferKnown env1 (instKey i (funName f)) f
                   (substTy (M.singleton (ciVar ci) hd) mt) (instContext i) hd
      return Typed
        { tyFuns = M.fromList [ (tfKey t, t) | t <- infos ++ dms ++ ims ]
        , tyInstances = instInfos
        , tyClasses = classInfos
        , tyData = datas
        , tyCons = cons
        , tyErrors = M.fromList errs
        }

    -- infer a binding group of ordinary functions
    inferGroup env fs = do
      modify $ \s -> s { tcPreds = [] }
      tys <- mapM (const freshTy) fs
      let envG = env { envGroup = M.fromList (zip (map funName fs) tys) }
      cls <- forM (zip fs tys) $ \(f, t) -> do
        c <- inferClauses envG { envWhere = "`" ++ funName f ++ "'" } t (funClauses f)
        case funSig f of
          Just (Forall _ _ st) -> do
            -- signatures are used as (flexible) type annotations
            let vs = tyVars st
            fr <- mapM (const freshTy) vs
            unify ("signature of `" ++ funName f ++ "'") t (substTy (M.fromList (zip vs fr)) (exp' st))
          Nothing -> return ()
        return c
      ps <- gets tcPreds
      ps' <- reduce instInfos (unwords (map funName fs)) ps
      tys' <- mapM zonk tys
      let qvs = nub (concatMap tyVars tys' ++ concatMap (\(Pred _ t) -> tyVars t) ps')
          schemes = [ Forall qvs ps' t | t <- tys' ]
          grpTys = map TVar qvs
      s <- gets tcSubst
      let infos = [ TFunInfo { tfKey = funName f
                             , tfScheme = sc
                             , tfClauses = map (zonkClause s grpTys) c
                             , tfOrigin = funOrigin f
                             , tfHead = Nothing }
                  | (f, sc, c) <- zip3 fs schemes cls ]
          env' = env { envGlobals = M.union (M.fromList (zip (map funName fs) schemes)) (envGlobals env) }
      return (env', infos)

    -- infer a function whose type is known up to instantiation (methods)
    inferKnown env key f mt0 ctx0 hd0 = do
      modify $ \s -> s { tcPreds = [] }
      let raw = nub (tyVars mt0 ++ tyVars hd0 ++ concatMap (\(Pred _ ty) -> tyVars ty) ctx0)
      frs <- mapM (const freshTy) raw
      let rn = substTy (M.fromList (zip raw frs))
          mt = rn mt0
          hd = rn hd0
          ctx = [ Pred c (rn ty) | Pred c ty <- ctx0 ]
      t <- freshTy
      unify key t mt
      c <- inferClauses env { envWhere = key } t (funClauses f)
      ps <- gets tcPreds
      ps' <- reduce instInfos key (ps ++ ctx)
      t' <- zonk t
      let qvs = nub (tyVars t' ++ concatMap (\(Pred _ ty) -> tyVars ty) ps')
      s <- gets tcSubst
      hd' <- zonk hd
      return TFunInfo { tfKey = key, tfScheme = Forall qvs ps' t'
                      , tfClauses = map (zonkClause s []) c, tfOrigin = funOrigin f
                      , tfHead = Just hd' }

-- | Globals referenced by a function (for dependency analysis).
globalRefs :: FunDecl -> S.Set Name
globalRefs f = S.fromList (concat [ rhsRefs rhs | Clause _ rhs <- funClauses f ])
  where
    rhsRefs (Plain e) = refs e
    rhsRefs (Guarded gs) = concat [ refs g ++ refs e | (g, e) <- gs ]
    refs e = case e of
      EVar x _ | not ('%' `elem` x) -> [x]
      EApp a b -> refs a ++ refs b
      ELam _ b _ -> refs b
      ECase s alts -> refs s ++ concat [ rhsRefs r | Alt _ r <- alts ]
      ELet _ a b -> refs a ++ refs b
      _ -> []

zonkClause :: M.Map Name Type -> [Type] -> Clause -> Clause
zonkClause s grp (Clause ps rhs) = Clause ps (zr rhs)
  where
    zr (Plain e) = Plain (ze e)
    zr (Guarded gs) = Guarded [ (ze g, ze e) | (g, e) <- gs ]
    ze e = case e of
      EVar x [TCon "#group" []] -> EVar x grp
      EVar x ts -> EVar x (map (apply s) ts)
      ELit n t -> ELit n (apply s t)
      EApp a b -> EApp (ze a) (ze b)
      ELam x b i -> ELam x (ze b) i
      ECase sc alts -> ECase (ze sc) [ Alt p (zr r) | Alt p r <- alts ]
      ELet x a b -> ELet x (ze a) (ze b)
      _ -> e

_unused :: ()
_unused = const () (fromMaybe, isJust)
