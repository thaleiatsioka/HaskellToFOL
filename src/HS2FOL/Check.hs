{-# LANGUAGE LambdaCase #-}
-- | Literal type check of a prover answer (diagnostics only).
--
-- The answer terms are type-checked as they stand, against the types of the
-- property's parameters, by Hindley-Milner inference over the FOL symbols
-- (constructors, closures, builders, app).  Every occurrence of an answer
-- variable gets its own type, so that a variable shared between positions
-- of different types (e.g. @a = suc(X1)@, @b = cons(zero, X1)@) is detected
-- separately from other type errors.
module HS2FOL.Check
  ( Literal(..)
  , checkAnswer
  , renderF
  ) where

import Control.Monad
import Control.Monad.State.Strict
import Data.List (intercalate, nub)
import qualified Data.Map as M

import HS2FOL.Syntax
import HS2FOL.Meta
import HS2FOL.Back (builtinData)

data Literal = Literal
  { litErrors    :: [String]                      -- ^ type errors (excluding shared-variable conflicts)
  , litShared    :: [(String, [(Name, Type)])]    -- ^ variables occurring more than once: (argument, type) per occurrence
  , litConflicts :: [String]                      -- ^ shared variables used at incompatible types
  , litUnchecked :: [String]                      -- ^ symbols whose type is unknown (e.g. lambdas)
  , litVarTypes  :: [(String, [Type])]            -- ^ every answer variable: the types of its occurrences
  , litConflictVars :: [(String, [Type])]         -- ^ the shared variables with incompatible types
  }

data CS = CS
  { csSub   :: M.Map Name Type
  , csN     :: Int
  , csErr   :: [String]
  , csOcc   :: [(String, Name, Type)]   -- ^ variable, argument, type of the occurrence
  , csUnk   :: [String]
  }

type C a = State CS a

checkAnswer :: Meta -> [(Name, Type, FTerm)] -> Literal
checkAnswer meta args = evalState run (CS M.empty 0 [] [] [])
  where
    run = do
      forM_ args $ \(n, ty, t) -> do
        ty' <- infer n t
        unifyE ("argument " ++ n ++ " (" ++ renderF t ++ ")") ty ty'
      s <- gets csSub
      occ <- gets csOcc
      errs <- gets csErr
      unk <- gets csUnk
      let vars = nub [ v | (v, _, _) <- occ ]
          occsOf v = [ (a, resolve s t) | (v', a, t) <- reverse occ, v' == v ]
          shared = [ (v, os) | v <- vars, let os = occsOf v, length os > 1 ]
          conflicts = [ v ++ " is used at " ++ intercalate " and " (nub [ showType t ++ " (in " ++ a ++ ")" | (a, t) <- os ])
                      | (v, os) <- shared, not (allUnify (map snd os)) ]
      return (Literal (reverse errs) shared conflicts (nub unk) [ (v, map snd (occsOf v)) | v <- vars ]
                      [ (v, map snd os) | (v, os) <- shared, not (allUnify (map snd os)) ])

    allUnify ts = case ts of
      (t : rest) -> isJustS (foldM (\s u -> unifyIn s t u) M.empty rest)
      [] -> True
    isJustS = maybe False (const True)

    fresh = do
      n <- gets csN
      modify (\s -> s { csN = n + 1 })
      return (TVar ("?" ++ show n))

    resolve s t = case t of
      TVar a | Just t' <- M.lookup a s -> resolve s t'
      TCon c ts -> TCon c (map (resolve s) ts)
      TFun a b -> TFun (resolve s a) (resolve s b)
      _ -> t

    unifyIn s a b = case (resolve s a, resolve s b) of
      (TVar x, TVar y) | x == y -> Just s
      (TVar x, t) -> bindV s x t
      (t, TVar x) -> bindV s x t
      (TFun a1 b1, TFun a2 b2) -> unifyIn s a1 a2 >>= \s' -> unifyIn s' b1 b2
      (TCon c1 ts1, TCon c2 ts2) | c1 == c2 && length ts1 == length ts2 ->
        foldM (\s' (x, y) -> unifyIn s' x y) s (zip ts1 ts2)
      _ -> Nothing
    bindV s x t | x `elem` tyVars t = Nothing
                | otherwise = Just (M.insert x t s)

    unifyE ctx a b = do
      s <- gets csSub
      case unifyIn s a b of
        Just s' -> modify (\st -> st { csSub = s' })
        Nothing -> modify (\st -> st { csErr = (ctx ++ ": expected " ++ showType (resolve s a)
                                                 ++ ", found " ++ showType (resolve s b)) : csErr st })

    instantiate t = do
      let vs = tyVars t
      fs <- mapM (const fresh) vs
      return (substTy (M.fromList (zip vs fs)) t)

    infer arg t = case t of
      FVar v -> do
        a <- fresh
        modify (\st -> st { csOcc = (v, arg, a) : csOcc st })
        return a
      FApp f as -> do
        argTys <- mapM (infer arg) as
        mft <- symType f
        case mft of
          Nothing -> do
            modify (\st -> st { csUnk = f : csUnk st })
            fresh
          Just ft -> applyTo (renderF t) ft argTys
    applyTo _ ft [] = return ft
    applyTo ctx ft (a : as) = do
      r <- fresh
      s <- gets csSub
      case resolve s ft of
        TFun p q -> do
          unifyE ("in " ++ ctx) p a
          applyTo ctx q as
        _ -> do
          unifyE ("in " ++ ctx) ft (TFun a r)
          applyTo ctx r as

    allData = metaData meta ++ builtinData
    conType c = case [ (d, ts) | d <- allData, (c', ts) <- dataCons d, c' == c ] of
      ((d, ts) : _) -> Just (foldr TFun (TCon (dataName d) (map TVar (dataParams d))) ts)
      [] -> Nothing
    caseType d = case [ x | x <- allData, dataName x == d ] of
      (dd : _) -> let r = TVar "%r"
                      scrut = TCon d (map TVar (dataParams dd))
                  in Just (foldr TFun (TFun scrut r) [ foldr TFun r ts | (_, ts) <- dataCons dd ])
      [] -> Nothing
    symType f = case lookup f (metaSyms meta) of
      Just (SICon c _) -> traverse instantiate (conType c)
      Just (SIClosure c _ _ True) -> traverse instantiate (conType c)
      Just (SIClosure _ _ _ False) -> traverse instantiate (lookup f (metaTypes meta))
      Just (SIFun _ _) -> traverse instantiate (lookup f (metaTypes meta))
      Just SIConst -> Just <$> instantiate (TFun (TVar "b") (TFun (TVar "a") (TVar "b")))
      Just SIId -> Just <$> instantiate (TFun (TVar "a") (TVar "a"))
      Just SIInt -> Just <$> instantiate (TFun (TVar "n") (TCon "Int" []))
      Just (SICase d) -> traverse instantiate (caseType d)
      Just SIApp -> Just <$> instantiate (TFun (TFun (TVar "a") (TVar "b")) (TFun (TVar "a") (TVar "b")))
      _ -> return Nothing

renderF :: FTerm -> String
renderF = \case
  FVar v -> v
  FApp f [] -> f
  FApp f as -> f ++ "(" ++ intercalate "," (map renderF as) ++ ")"
