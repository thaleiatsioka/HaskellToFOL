{-# LANGUAGE LambdaCase #-}
-- | Generation of first-order equations (TPTP FOF) from match-compiled,
-- monomorphised functions.
--
--   * every function becomes one equation per path through its
--     decision tree; equations are pairwise non-overlapping
--   * a case/if on something that is not a pattern variable becomes an
--     auxiliary function @f_caseN@ that pattern matches on its last argument
--   * higher-order functions are defunctionalised: application of an
--     unknown function is @app(F, X)@; partial applications and lambdas
--     become closure symbols (@map_pa1(F)@, @lamN(fvs)@) with @app@ rules
--   * small wrapper functions (e.g. @===@, @>@) are inlined
--   * no axioms for datatypes are generated
module HS2FOL.FOL
  ( translateProp
  , FTerm(..)
  , renderProblem
  , Problem(..)
  , polyEq
  , logicalEq
  , intBuiltin
  ) where

import Control.Monad
import Control.Monad.State.Strict
import Data.Char (isAlphaNum, isUpper, toLower, toUpper, isDigit)
import qualified Data.Char
import Data.List (intercalate, nub)
import qualified Data.List
import Data.Graph (stronglyConnComp, flattenSCC)
import Data.Maybe (fromMaybe)
import qualified Data.Map as M
import qualified Data.Set as S

import HS2FOL.Syntax
import HS2FOL.Match
import HS2FOL.Meta
import HS2FOL.Specialise (mangleType)
import HS2FOL.Back (builtinData)


data Item = IEq String FTerm FTerm | IComment String | IRaw String String  -- ^ name, full formula (FOF syntax, quantifiers included)
          | ICond String [(FTerm, FTerm)] FTerm FTerm  -- ^ conditional equation (--guards conditional): c1 = d1 & .. => l = r

data Problem = Problem
  { pbItems :: [Item]
  , pbConj  :: (String, [String], FTerm)   -- ^ name, variables, term that should equal false
  , pbMeta  :: Meta
  , pbConjText :: Maybe String              -- ^ overrides the conjecture formula (--logical-eq)
  }

data GS = GS
  { gsItems   :: [Item]                 -- ^ reversed
  , gsSym     :: M.Map String String    -- ^ key -> FOL symbol
  , gsUsed    :: S.Set String
  , gsInfo    :: M.Map String SymInfo
  , gsQueue   :: [Name]
  , gsNeeded  :: S.Set Name
  , gsLinks   :: S.Set (String, Int)
  , gsCount   :: M.Map String Int       -- ^ counters (aux functions, lambdas, equation names)
  , gsBuilt   :: S.Set String
  , gsTypes   :: M.Map String Type
  , gsQueueT  :: [(Type, Int)]
  }

type G a = StateT GS (Either String) a

isLocal :: Name -> Bool
isLocal = elem '%'

localFvs :: Expr -> [Name]
localFvs = freeVars (not . isLocal)

------------------------------------------------------------------------
-- Naming

opTable :: M.Map String String
opTable = M.fromList
  [ ("++", "opAppend"), (".", "opCompose"), ("!!", "opIndex"), ("&&", "opAnd")
  , ("||", "opOr"), ("==>", "implies"), ("===", "opEqEqEq"), ("$", "opApply")
  , ("<>", "opDiamond"), ("<|>", "opOrElse"), ("\\\\", "opDiff") ]

charName :: Char -> String
charName c = fromMaybe "Sym" (lookup c
  [ ('+', "Plus"), ('-', "Minus"), ('*', "Star"), ('/', "Slash"), ('=', "Eq"), ('<', "Lt")
  , ('>', "Gt"), ('!', "Bang"), ('.', "Dot"), (':', "Colon"), ('&', "Amp"), ('|', "Bar")
  , ('^', "Caret"), ('$', "Dollar"), ('%', "Percent"), ('@', "At"), ('#', "Hash")
  , ('~', "Tilde"), ('?', "Quest"), ('\\', "Backslash"), ('\'', "_prime") ])

sanitizeFun :: Name -> String
sanitizeFun n = case M.lookup n opTable of
  Just s -> s
  Nothing
    | all ok n && not (null n) ->
        let s = concatMap (\c -> if c == '\'' then "_prime" else [c]) n
        in case s of
             (c : cs) | isUpper c -> toLower c : cs
                      | isDigit c || c == '_' -> 'f' : s
             _ -> s
    | otherwise ->
        let (opPart, rest) = span (not . (== '_')) n
            base = case M.lookup opPart opTable of
              Just s -> s
              Nothing -> "op" ++ concatMap (\c -> if isAlphaNum c then [c] else charName c) opPart
        in base ++ rest
  where ok c = isAlphaNum c || c == '_' || c == '\''

conPref :: Name -> String
conPref c = case c of
  "[]" -> "nil"
  ":" -> "cons"
  "()" -> "unit"
  "True" -> "true"
  "False" -> "false"
  _ | isTupleName c -> let n = length c - 1 in if n == 2 then "pair" else "tuple" ++ show n
    | all (\x -> isUpper x || isDigit x) c -> map toLower c
    | all (\x -> isAlphaNum x || x == '_' || x == '\'') c -> sanitizeFun c
    | otherwise -> "op" ++ concatMap (\x -> if isAlphaNum x then [x] else charName x) c

varPref :: Name -> String
varPref x = case concatMap (\c -> if isAlphaNum c then [c] else if c == '\'' then "_p" else "_") (dropWhile (== '_') (baseName x)) of
  (c : cs) | isDigit c -> 'X' : c : cs
           | otherwise -> toUpper c : cs
  [] -> "X"

freshVars :: S.Set String -> [Name] -> ([String], S.Set String)
freshVars used = foldl step ([], used)
  where
    step (acc, u) x =
      let p = varPref x
          v = head [ c | c <- p : [ p ++ show i | i <- [(1 :: Int) ..] ], not (c `S.member` u) ]
      in (acc ++ [v], S.insert v u)

allocSym :: String -> String -> SymInfo -> G String
allocSym key pref info = do
  m <- gets gsSym
  case M.lookup key m of
    Just s -> return s
    Nothing -> do
      used <- gets gsUsed
      let s = head [ c | c <- pref : [ pref ++ "_" ++ show i | i <- [(1 :: Int) ..] ]
                       , not (c `S.member` used) ]
      modify $ \st -> st { gsSym = M.insert key s (gsSym st), gsUsed = S.insert s (gsUsed st)
                         , gsInfo = M.insert s info (gsInfo st) }
      return s

counter :: String -> G Int
counter k = do
  m <- gets gsCount
  let n = M.findWithDefault 0 k m + 1
  modify $ \st -> st { gsCount = M.insert k n m }
  return n

emit :: String -> FTerm -> FTerm -> G ()
emit base l r = do
  n <- counter ("eq:" ++ base)
  modify $ \st -> st { gsItems = IEq (base ++ "_" ++ show n) l r : gsItems st }

emitCond :: String -> [(FTerm, FTerm)] -> FTerm -> FTerm -> G ()
emitCond base [] l r = emit base l r
emitCond base cs l r = do
  n <- counter ("eq:" ++ base)
  modify $ \st -> st { gsItems = ICond (base ++ "_" ++ show n) cs l r : gsItems st }

comment :: String -> G ()
comment c = modify $ \st -> st { gsItems = IComment c : gsItems st }

appAll :: FTerm -> [FTerm] -> FTerm
appAll = foldl (\f a -> FApp "app" [f, a])

replaceVar :: String -> FTerm -> FTerm -> FTerm
replaceVar v t = go
  where
    go (FVar w) | w == v = t
    go (FApp f as) = FApp f (map go as)
    go x = x

------------------------------------------------------------------------
-- Simplification of core expressions

simp :: ConTable -> Expr -> Expr
simp tbl = go
  where
    go e = case e of
      EApp a b -> case go a of
        ELam x body _ -> go (substE (M.singleton x b) body)
        a' -> EApp a' (go b)
      ELet x a b -> go (substE (M.singleton x a) b)
      ELam x b i -> case go b of
        EApp f (EVar y _) | y == x && x `notElem` localFvs f -> f
        b' -> ELam x b' i
      ECase s alts ->
        let s' = go s in
        case spine s' of
          (ECon c, args)
            | length args == conArity tbl c
            , ((ys, r) : _) <- [ (ys, r) | Alt (PCon c' ys) (Plain r) <- alts, c' == c ] ->
                go (substE (M.fromList (zip [ y | PVar y <- ys ] args)) r)
          _ -> let alts' = [ Alt p (Plain (go r)) | Alt p (Plain r) <- alts ]
               in if all (\(Alt _ (Plain r)) -> r == EFail) alts' then EFail else ECase s' alts'
      _ -> e

------------------------------------------------------------------------
-- Translation of one property

translateProp :: Bool -> Bool -> Bool -> String -> FilePath -> ConTable -> [DataDecl] -> [MFun] -> Name -> Either String Problem
translateProp bottomUp untypedFuns condGuards modName srcFile tbl datas mfuns root = evalStateT run st0
  where
    st0 = GS { gsItems = [], gsSym = M.fromList [("app", "app")], gsUsed = S.fromList ["app"]
             , gsInfo = M.fromList [("app", SIApp)], gsQueue = [], gsNeeded = S.empty
             , gsLinks = S.empty, gsCount = M.empty, gsBuilt = S.empty, gsTypes = M.empty, gsQueueT = [] }
    funs = M.fromList [ (mfName f, f) | f <- mfuns ]
    rootF = funs M.! root
    sm = simp tbl

    -- wrappers: non-recursive functions whose body just calls another
    -- function/constructor on (a subset of) the parameters
    wrapperHead f = case spine (sm (mfBody f)) of
      (EVar g _, args) | not (isLocal g), g /= mfName f, allParams f args -> Just (Left g)
      (ECon c, args) | allParams f args -> Just (Right c)
      _ -> Nothing
    allParams f args = all (\case EVar x _ -> x `elem` mfParams f; _ -> False) args
                       && length (nub args) == length args
    wrappers = S.fromList [ mfName f | f <- mfuns, mfName f /= root, noCycle (mfName f) S.empty ]
    noCycle n seen
      | n `S.member` seen = False
      | otherwise = case M.lookup n funs >>= wrapperHead of
          Nothing -> not (S.null seen)
          Just (Right _) -> True
          Just (Left g) -> case M.lookup g funs >>= wrapperHead of
            Nothing -> True
            Just _ -> noCycle g (S.insert n seen)

    funSym g = case M.lookup g funs of
      Just f -> do
        s <- allocSym ("f:" ++ g) (sanitizeFun g) (SIFun (mfHsName f) (length (mfParams f)))
        modify $ \st -> st { gsTypes = M.insert s (mfType f) (gsTypes st) }
        return s
      Nothing -> lift (Left ("internal: unknown function " ++ g))
    conSym c = allocSym ("c:" ++ c) (conPref c) (SICon c (conArity tbl c))

    need g = do
      nd <- gets gsNeeded
      unless (g `S.member` nd) $
        modify $ \st -> st { gsNeeded = S.insert g nd, gsQueue = gsQueue st ++ [g] }

    run = do
      _ <- conSym "False"
      _ <- conSym "True"
      _ <- funSym root
      need root
      loop
      rs <- funSym root
      let (vs, _) = freshVars S.empty (mfParams rootF)
          (argTys, _) = funArgs (mfType rootF)
      unless (null (concatMap funTys argTys)) $
        comment (if untypedFuns then "function builders (untyped)"
                                else "typed function codes (for function-valued counterexamples)")
      conjArgs <- if untypedFuns
        then do
          untypedBuilders argTys
          return (map FVar vs)
        else do
          as <- zipWithM (\v t -> wrapVal 0 t (FVar v)) vs argTys
          builderLoop
          return as
      items <- gets ((if bottomUp then reorderBottomUp else reorder) . reverse . gsItems)
      info <- gets gsInfo
      tys <- gets gsTypes
      let meta = Meta { metaProp = root, metaModule = modName, metaSource = srcFile
                      , metaParams = zip (map baseName (mfParams rootF)) argTys
                      , metaVars = vs
                      , metaSyms = M.toList info
                      , metaTypes = M.toList tys
                      , metaArgs = conjArgs
                      , metaData = datas }
      fs <- conSym "False"
      return Problem { pbItems = items
                     , pbConj = (rs, vs, FApp "=" [FApp rs conjArgs, FApp fs []])
                     , pbMeta = meta, pbConjText = Nothing }

    loop = do
      q <- gets gsQueue
      case q of
        [] -> return ()
        (g : rest) -> do
          modify $ \st -> st { gsQueue = rest }
          genDef (funs M.! g)
          loop

    genDef f = do
      h <- funSym (mfName f)
      comment (mfHsName f ++ " :: " ++ showType (mfType f) ++
               (if sanitizeFun (mfHsName f) /= h then "   (" ++ h ++ ")" else ""))
      let (vs, used) = freshVars S.empty (mfParams f)
      genEqs h h (map FVar vs) (M.fromList (zip (mfParams f) vs)) used (mfBody f)

    genEqs h pre lhs vmap used e = genEqsC h pre lhs [] vmap used e

    -- equations  h(lhs) = ...  for a decision tree; with --guards
    -- conditional, a case on a Boolean that is not a pattern variable (a
    -- guard or an if) becomes conditions  b = true / b = false  of the
    -- equations instead of an auxiliary function
    genEqsC :: String -> String -> [FTerm] -> [(FTerm, FTerm)] -> M.Map Name String -> S.Set String -> Expr -> G ()
    genEqsC h pre lhs conds vmap used e0 = case sm e0 of
      EFail -> return ()
      ECase (EVar x _) alts | Just xv <- M.lookup x vmap ->
        forM_ alts $ \(Alt p rhs) -> case (p, rhs) of
          (PCon c ys0, Plain b) -> do
            let ys = [ y | PVar y <- ys0 ]
                (yvs, used') = freshVars (S.delete xv used) ys
            cs <- conSym c
            let ct = FApp cs (map FVar yvs)
                lhs' = map (replaceVar xv ct) lhs
                conds' = [ (replaceVar xv ct a, replaceVar xv ct b0) | (a, b0) <- conds ]
                vmap' = M.union (M.fromList (zip ys yvs)) (M.delete x vmap)
                b' = substE (M.singleton x (apps (ECon c) [ EVar y [] | y <- ys ])) b
            genEqsC h pre lhs' conds' vmap' used' b'
          _ -> lift (Left "internal: unexpected alternative after match compilation")
      ECase s alts | condGuards, all boolAlt alts -> do
        st <- term pre vmap s
        forM_ alts $ \(Alt (PCon c _) (Plain b)) -> do
          cs <- conSym c
          genEqsC h pre lhs (conds ++ [(st, FApp cs [])]) vmap used b
      ECase s alts -> do
        n <- counter ("scrut")
        let u = "scrut%g" ++ show n
            ce = ECase (EVar u []) alts
            fvs = filter (/= u) (localFvs ce)
        aux <- auxSym pre
        let (avs, aused) = freshVars S.empty (fvs ++ [u])
        genEqs aux pre (map FVar avs) (M.fromList (zip (fvs ++ [u]) avs)) aused ce
        st <- term pre vmap s
        fvTerms <- mapM (varTerm vmap) fvs
        emitCond pre conds (FApp h lhs) (FApp aux (fvTerms ++ [st]))
      e -> do
        r <- term pre vmap e
        emitCond pre conds (FApp h lhs) r

    boolAlt (Alt (PCon c []) (Plain _)) = c `elem` ["True", "False"]
    boolAlt _ = False

    varTerm vmap x = case M.lookup x vmap of
      Just v -> return (FVar v)
      Nothing -> lift (Left ("internal: unbound variable " ++ baseName x))

    auxSym pre = do
      n <- counter ("aux:" ++ pre)
      allocSym ("aux:" ++ pre ++ ":" ++ show n) (pre ++ "_case" ++ show n) SIAux

    term :: String -> M.Map Name String -> Expr -> G FTerm
    term pre vmap e = case spine e of
      (EVar x _, args) | isLocal x -> do
        v <- varTerm vmap x
        appAll v <$> mapM (term pre vmap) args
      (EVar g _, args) -> do
        f <- maybe (lift (Left ("internal: unknown function " ++ g))) return (M.lookup g funs)
        let n = length (mfParams f)
        if g `S.member` wrappers && length args >= n
          then term pre vmap (sm (apps (substE (M.fromList (zip (mfParams f) (take n args))) (mfBody f)) (drop n args)))
          else do
            need g
            args' <- mapM (term pre vmap) args
            s <- funSym g
            if length args >= n
              then return (appAll (FApp s (take n args')) (drop n args'))
              else do
                p <- closure (Left g) n (length args)
                return (FApp p args')
      (ECon c, args) -> do
        let n = conArity tbl c
        args' <- mapM (term pre vmap) args
        s <- conSym c
        if length args >= n
          then return (appAll (FApp s (take n args')) (drop n args'))
          else do
            p <- closure (Right c) n (length args)
            return (FApp p args')
      (lam@(ELam x b (LamInfo txt)), args) -> do
        let fvs = localFvs lam
        k <- counter "lam"
        ls <- allocSym ("lam:" ++ show k) ("lam" ++ show k) (SILam txt (map baseName fvs))
        let (vs, used) = freshVars S.empty (fvs ++ [x])
        genEqs "app" ls [FApp ls (map FVar (init vs)), FVar (last vs)]
               (M.fromList (zip (fvs ++ [x]) vs)) used b
        args' <- mapM (term pre vmap) args
        fvTerms <- mapM (varTerm vmap) fvs
        return (appAll (FApp ls fvTerms) args')
      (ELit n _, []) -> do
        i <- allocSym "int" "int" SIInt
        return (FApp i [FApp (show n) []])
      (EFail, args) -> do
        k <- counter "undef"
        s <- allocSym ("undef:" ++ show k) ("undef" ++ show k) SIUndef
        appAll (FApp s []) <$> mapM (term pre vmap) args
      (other, args) -> do
        let fvs = localFvs other
        aux <- auxSym pre
        let (vs, used) = freshVars S.empty fvs
        genEqs aux pre (map FVar vs) (M.fromList (zip fvs vs)) used other
        args' <- mapM (term pre vmap) args
        fvTerms <- mapM (varTerm vmap) fvs
        return (appAll (FApp aux fvTerms) args')

    -- closure symbol for a partial application with k of n arguments,
    -- together with the app rules  app(f_pak(X1..Xk), Y) = ...
    closure tgt n k = do
      forM_ [k .. n - 1] (link tgt n)
      paSym tgt k
    paSym tgt k = case tgt of
      Left g -> do
        s <- funSym g
        let f = funs M.! g
        p <- allocSym ("pa:f:" ++ g ++ ":" ++ show k) (s ++ "_pa" ++ show k)
                 (SIClosure (mfHsName f) (length (mfParams f)) k False)
        modify $ \st -> st { gsTypes = M.insert p (mfType f) (gsTypes st) }
        return p
      Right c -> do
        s <- conSym c
        allocSym ("pa:c:" ++ c ++ ":" ++ show k) (s ++ "_pa" ++ show k)
                 (SIClosure c (conArity tbl c) k True)
    link tgt n i = do
      pi' <- paSym tgt i
      done <- gets gsLinks
      unless ((pi', i) `S.member` done) $ do
        modify $ \st -> st { gsLinks = S.insert (pi', i) (gsLinks st) }
        let xs = [ FVar ("X" ++ show j) | j <- [1 .. i] ]
            y = FVar "Y"
        rhs <- if i + 1 == n
          then do
            base <- either funSym conSym tgt
            return (FApp base (xs ++ [y]))
          else do
            nxt <- paSym tgt (i + 1)
            return (FApp nxt (xs ++ [y]))
        emit pi' (FApp "app" [FApp pi' xs, y]) rhs

    -- Typed function codes for function-valued counterexamples.
    --
    -- A conjecture variable of function type T is not used directly (in
    -- untyped FOL it could be instantiated with a closure of another type);
    -- instead the property receives  fn_T(C)  where C is a *code* built
    -- from typed builders, interpreted by  eval_T:
    --   app(fn_T(C), X) = eval_T(C, X)
    --   eval_T(fn_const_T(V), X) = V                    (const v)
    --   eval_T(fn_id_T, X) = X                          (id, if T = a -> a)
    --   eval_T(fn_case_T(B1..Bn), Ci(X1..Xk)) = ...     (case analysis)
    --   eval_T(fn_K_T, X) = K(X)                        (unary constructor K)
    -- Data containing functions (e.g. [Nat -> Nat]) goes through decode_D.
    wrapVal :: Int -> Type -> FTerm -> G FTerm
    wrapVal depth t v
      | TFun _ _ <- t = do
          s <- codeType depth t
          return (FApp s [v])
      | not (null (funTys t)) = do
          d <- decodeType depth t
          return (FApp d [v])
      | otherwise = return v
    codeName t = case t of
      TFun a b -> mangleType a ++ "_" ++ mangleType b
      _ -> mangleType t
    codeType depth t = do
      let m = codeName t
      s <- allocSym ("fn:" ++ m) ("fn_" ++ m) (SIFunCode t)
      done <- gets gsBuilt
      unless (("q:" ++ m) `S.member` done) $ do
        modify $ \st -> st { gsBuilt = S.insert ("q:" ++ m) (gsBuilt st), gsQueueT = gsQueueT st ++ [(t, depth)] }
      return s
    decodeType depth t = do
      let m = mangleType t
      s <- allocSym ("decode:" ++ m) ("decode_" ++ m) SIAux
      once ("decode:" ++ m) $ case t of
        TCon d args | Just dd <- lookupDataDecl d -> do
          let sub = M.fromList (zip (dataParams dd) args)
          forM_ (dataCons dd) $ \(c, fts) -> do
            cs <- conSym c
            let xs = [ FVar ("X" ++ show j) | j <- [1 .. length fts] ]
            ys <- zipWithM (\ft x -> wrapVal depth (substTy sub ft) x) fts xs
            emit s (FApp s [FApp cs xs]) (FApp cs ys)
        _ -> return ()
      return s
    builderLoop = do
      q <- gets gsQueueT
      case q of
        [] -> return ()
        ((t, depth) : rest) -> do
          modify $ \st -> st { gsQueueT = rest }
          buildersFor t depth
          builderLoop
    buildersFor t depth = case t of
      TFun a b -> do
        let m = codeName t
        fs <- allocSym ("fn:" ++ m) ("fn_" ++ m) (SIFunCode t)
        ev <- allocSym ("eval:" ++ m) ("eval_" ++ m) SIAux
        emit fs (FApp "app" [FApp fs [FVar "C"], FVar "X"]) (FApp ev [FVar "C", FVar "X"])
        -- const
        cst <- allocSym ("fn_const:" ++ m) ("fn_const_" ++ m) SICodeConst
        v <- wrapVal (depth + 1) b (FVar "V")
        emit cst (FApp ev [FApp cst [FVar "V"], FVar "X"]) v
        -- id
        when (a == b) $ do
          i <- allocSym ("fn_id:" ++ m) ("fn_id_" ++ m) SICodeId
          emit i (FApp ev [FApp i [], FVar "X"]) (FVar "X")
        -- unary constructors of the result type taking the argument
        case b of
          TCon d args | Just dd <- lookupDataDecl d ->
            forM_ [ c | (c, [ft]) <- dataCons dd, substTy (M.fromList (zip (dataParams dd) args)) ft == a ] $ \c -> do
              k <- allocSym ("fn_con:" ++ c ++ ":" ++ m) ("fn_" ++ conPref c ++ "_" ++ m) (SICodeCon c)
              cs <- conSym c
              emit k (FApp ev [FApp k [], FVar "X"]) (FApp cs [FVar "X"])
          _ -> return ()
        -- case analysis on the argument (limited nesting)
        case a of
          TCon d args | depth < 2, Just dd <- lookupDataDecl d -> do
            cse <- allocSym ("fn_case:" ++ m) ("fn_case_" ++ m) (SICodeCase d)
            let sub = M.fromList (zip (dataParams dd) args)
                bs = [ FVar ("B" ++ show i) | i <- [1 .. length (dataCons dd)] ]
            forM_ (zip bs (dataCons dd)) $ \(bi, (c, fts)) -> do
              cs <- conSym c
              let xs = [ FVar ("X" ++ show j) | j <- [1 .. length fts] ]
                  branchTy = foldr TFun b (map (substTy sub) fts)
              rhs <- if null fts
                then wrapVal (depth + 1) b bi
                else do
                  f <- wrapVal (depth + 1) branchTy bi
                  return (appAll f xs)
              emit cse (FApp ev [FApp cse bs, FApp cs xs]) rhs
          _ -> return ()
      _ -> return ()
    -- The original, *untyped* function builders (kept for experiments,
    -- option --untyped-functions).  They are unsound for function-typed
    -- variables: the generic app lets a variable of type T be instantiated
    -- with a closure of another type.
    untypedBuilders argTys = do
      let fts = nub (concatMap funTys argTys)
      forM_ fts $ \t -> case t of
        TFun a b -> do
          once "u:const" $ do
            c <- allocSym "fn_const" "fn_const" SIConst
            emit c (FApp "app" [FApp c [FVar "Y"], FVar "X"]) (FVar "Y")
          when (a == b) $ once "u:id" $ do
            i <- allocSym "fn_id" "fn_id" SIId
            emit i (FApp "app" [FApp i [], FVar "X"]) (FVar "X")
          case a of
            TCon d _ | Just dd <- lookupDataDecl d -> once ("u:case:" ++ d) $ do
              cs <- allocSym ("fn_case:" ++ d) ("fn_case_" ++ mangleType (TCon d [])) (SICase d)
              let bs = [ FVar ("B" ++ show i) | i <- [1 .. length (dataCons dd)] ]
              forM_ (zip bs (dataCons dd)) $ \(bi, (c, fts')) -> do
                con <- conSym c
                let xs = [ FVar ("X" ++ show j) | j <- [1 .. length fts'] ]
                emit cs (FApp "app" [FApp cs bs, FApp con xs]) (appAll bi xs)
            _ -> return ()
          case b of
            TCon d _ | Just dd <- lookupDataDecl d ->
              forM_ [ (c, length fs) | (c, fs) <- dataCons dd, not (null fs) ] $ \(c, k) -> void (closure (Right c) k 0)
            _ -> return ()
        _ -> return ()
    once k act = do
      b <- gets gsBuilt
      unless (k `S.member` b) $ do
        modify $ \st -> st { gsBuilt = S.insert k b }
        act
    lookupDataDecl d = case [ dd | dd <- datas, dataName dd == d ] of
      (dd : _) -> Just dd
      [] -> Nothing
    funTys t = case t of
      TFun a b -> t : funTys a ++ funTys b
      TCon _ ts -> concatMap funTys ts
      _ -> []

-- | Output order: function builders first, then the definitions in reverse
-- order of discovery (so callees tend to come before their callers), and
-- the property's own definition last, just before the conjecture.
-- (Saturation provers are sensitive to input order: Vampire, for one,
-- solves prop_pythagoras in 16 s with this order and times out with the
-- property's definition first.)
reorder :: [Item] -> [Item]
reorder items = concat (builders ++ reverse defs ++ take 1 groups)
  where
    groups = splitGroups items
    rest = drop 1 groups
    isBuilder (IComment c : _) = any (`isPrefix` c) ["typed function codes", "untyped function builders", "function builders"]
    isBuilder _ = False
    builders = filter isBuilder rest
    defs = filter (not . isBuilder) rest
    isPrefix a b = take (length a) b == a
    splitGroups [] = []
    splitGroups (x : xs) = let (g, r) = break isComment xs in (x : g) : splitGroups r
    isComment (IComment _) = True
    isComment _ = False

-- | Bottom-up output order: function builders first, then the definitions
-- so that every function comes after the functions it calls (mutually
-- recursive functions are kept together, independent definitions are
-- ordered by name), and the property's definition last.
reorderBottomUp :: [Item] -> [Item]
reorderBottomUp items = concat (builders ++ map (gm M.!) (topo (M.keys gm)) ++ take 1 groups)
  where
    groups = splitGroups items
    rest = drop 1 groups
    isBuilder (IComment c : _) = any (`isPrefix` c) ["typed function codes", "untyped function builders", "function builders"]
    isBuilder _ = False
    builders = filter isBuilder rest
    defs = filter (not . isBuilder) rest
    isPrefix a b = take (length a) b == a
    splitGroups [] = []
    splitGroups (x : xs) = let (g, r) = break isComment xs in (x : g) : splitGroups r
    isComment (IComment _) = True
    isComment _ = False
    -- the symbols a group defines: heads of its equations (for app rules,
    -- the closure symbol inside)
    defines g = nub [ d | (l, _, _) <- eqsOf g, d <- headSym l ]
    eqsOf g = [ (l, r, []) | IEq _ l r <- g ] ++ [ (l, r, cs) | ICond _ cs l r <- g ]
    headSym (FApp "app" (FApp c _ : _)) = [c]
    headSym (FApp f _) = [f]
    headSym _ = []
    syms (FVar _) = []
    syms (FApp f as) = f : concatMap syms as
    uses g = nub [ f | (l, r, cs) <- eqsOf g, f <- syms r ++ concatMap syms (argsOf l) ++ concat [ syms a ++ syms b | (a, b) <- cs ], f /= "app" ]
    argsOf (FApp _ as) = as
    argsOf _ = []
    keyOf g = case defines g of
      (d : _) -> d
      [] -> case g of
        (IComment c : _) -> c
        _ -> ""
    gm = M.fromList [ (keyOf g, g) | g <- defs ]
    owner = M.fromList [ (d, keyOf g) | g <- defs, d <- defines g ]
    deps k = S.fromList [ o | f <- uses (gm M.! k), Just o <- [M.lookup f owner], o /= k ]
    -- strongly connected components (mutual recursion), then Kahn's
    -- algorithm on the components, always taking the smallest name
    sccs = map flattenSCC (stronglyConnComp [ (k, k, S.toList (deps k)) | k <- M.keys gm ])
    comp = M.fromList [ (k, i) | (i, ks) <- zip [(0 :: Int) ..] sccs, k <- ks ]
    compDeps i = S.fromList [ comp M.! d | k <- sccs !! i, d <- S.toList (deps k), comp M.! d /= i ]
    topo _ = go S.empty [0 .. length sccs - 1]
    go _ [] = []
    go done pending =
      let ready = [ i | i <- pending, compDeps i `S.isSubsetOf` done ]
          pick = case ready of
            [] -> head pending
            _ -> snd (minimum [ (minimum (sccs !! i), i) | i <- ready ])
      in sortOn' (sccs !! pick) ++ go (S.insert pick done) (filter (/= pick) pending)
    sortOn' = Data.List.sort

------------------------------------------------------------------------
-- Rendering

renderTerm :: FTerm -> String
renderTerm (FVar v) = v
renderTerm (FApp f []) = f
renderTerm (FApp f ts) = f ++ "(" ++ intercalate ", " (map renderTerm ts) ++ ")"

termVars :: FTerm -> [String]
termVars (FVar v) = [v]
termVars (FApp _ ts) = concatMap termVars ts

renderProblem :: String -> Problem -> String
renderProblem header pb = unlines $
  header :
  [ renderItem it | it <- pbItems pb ] ++
  [ "", "% the property: find arguments for which it evaluates to False"
  , let (n, vs, FApp "=" [l, r]) = pbConj pb
        q = if null vs then "" else "?[" ++ intercalate ", " vs ++ "]: "
    in case pbConjText pb of
         Just f -> "fof(" ++ n ++ ", conjecture, " ++ q ++ f ++ ")."
         Nothing -> "fof(" ++ n ++ ", conjecture, " ++ q ++ renderTerm l ++ " = " ++ renderTerm r ++ ")."
  , ""
  , metaPrefix ++ show (pbMeta pb)
  ]
  where
    renderItem (IComment c) = "\n% " ++ c
    renderItem (IRaw n f) = "fof(" ++ n ++ ", axiom, " ++ f ++ ")."
    renderItem (IEq n l r) =
      let vs = nub (termVars l ++ termVars r)
          q = if null vs then "" else "![" ++ intercalate ", " vs ++ "]: "
      in "fof(" ++ n ++ ", axiom, " ++ q ++ renderTerm l ++ " = " ++ renderTerm r ++ ")."
    renderItem (ICond n cs l r) =
      let vs = nub (termVars l ++ concat [ termVars a ++ termVars b | (a, b) <- cs ] ++ termVars r)
          q = if null vs then "" else "![" ++ intercalate ", " vs ++ "]: "
          c = intercalate " & " [ renderTerm a ++ " = " ++ renderTerm b | (a, b) <- cs ]
          c' = if length cs > 1 then "(" ++ c ++ ")" else c
      in "fof(" ++ n ++ ", axiom, " ++ q ++ "(" ++ c' ++ " => " ++ renderTerm l ++ " = " ++ renderTerm r ++ "))."


------------------------------------------------------------------------
-- Polymorphic equality (option --poly-eq)

-- | Replace the monomorphised instances of @==@ (eqNat, eqList_Nat, ...) and
-- @/=@ by one symbol each (@eq@, @neq@) shared by all types.  The equations
-- of the instances are renamed and merged; equations that become identical
-- (up to variable names) are kept once.  Since the instances of different
-- types match on constructors of different types, the merged equations do
-- not overlap; @eq@ applied to values of two different types has no
-- equation (it is stuck), as in Haskell, where it cannot occur.
polyEq :: Problem -> Problem
polyEq pb = pb { pbItems = items', pbConj = conj', pbMeta = meta' }
  where
    meta = pbMeta pb
    groupOf s = case lookup s (metaSyms meta) of
      Just (SIFun "==" 2) -> Just eqN
      Just (SIFun "/=" 2) -> Just neqN
      Just (SIFun "primEqInt" 2) -> Just eqN
      Just (SIClosure "primEqInt" 2 k False) -> Just (eqN ++ "_pa" ++ show k)
      Just (SIClosure "==" 2 k False) -> Just (eqN ++ "_pa" ++ show k)
      Just (SIClosure "/=" 2 k False) -> Just (neqN ++ "_pa" ++ show k)
      _ -> Nothing
    ren s = fromMaybe s (groupOf s)
    -- names not used by any other symbol (a constructor may be called Eq)
    isEqSym i = case i of
      SIFun h _ -> h `elem` ["==", "/=", "primEqInt"]
      SIClosure h _ _ False -> h `elem` ["==", "/=", "primEqInt"]
      _ -> False
    taken = S.fromList [ x | (x, i) <- metaSyms meta, not (isEqSym i) ]
    freshName b = head [ c | c <- b : [ b ++ "_" ++ show k | k <- [(1 :: Int) ..] ]
                           , not (c `S.member` taken), not ((c ++ "_pa0") `S.member` taken) ]
    eqN = freshName "eq"
    neqN = freshName "neq"
    rt t = case t of
      FVar v -> FVar v
      FApp f as -> FApp (ren f) (map rt as)
    -- alpha-normal form for de-duplication
    norm (l, r) = let vs = nub (termVars l ++ termVars r)
                      m = M.fromList (zip vs [ "V" ++ show i | i <- [0 :: Int ..] ])
                      go t = case t of
                        FVar v -> FVar (m M.! v)
                        FApp f as -> FApp f (map go as)
                  in (go l, go r)
    headSym (FApp f _) = Just f
    headSym _ = Nothing
    isGroupItem (IEq _ l _) = maybe False (\h -> h `elem` merged) (headSym l)
    isGroupItem _ = False
    merged = nub [ g | (s, _) <- metaSyms meta, Just g <- [groupOf s] ]
    isEqComment (IComment c) = any (`Data.List.isPrefixOf` c) ["== ::", "/= ::"]
    isEqComment _ = False
    step (seen, cnt, acc) it = case it of
      IEq n l r ->
        let l' = rt l; r' = rt r in
        case headSym l' of
          Just h | h `elem` merged ->
            let k = norm (l', r') in
            if k `elem` seen then (seen, cnt, acc) else
              let i = M.findWithDefault 0 h cnt + 1
              in (k : seen, M.insert h i cnt, IEq (h ++ "_" ++ show i) l' r' : acc)
          _ -> (seen, cnt, IEq n l' r' : acc)
      IComment c | isEqComment it -> (seen, cnt, IComment (relabel c) : acc)
      _ -> (seen, cnt, it : acc)
    (_, _, revItems) = foldl step ([], M.empty, []) (pbItems pb)
    relabel c = takeWhile (/= '(') c ++ "(the shared eq/neq at this type)"
    -- drop comments whose equations were all merged away
    items' = dropDangling (reverse revItems)
    dropDangling xs = case xs of
      (IComment _ : rest@(IComment _ : _)) -> dropDangling rest
      [IComment _] -> []
      (x : rest) -> x : dropDangling rest
      [] -> []
    _unused = isGroupItem
    conj' = let (n, vs, t) = pbConj pb in (n, vs, rt t)
    a = TVar "a"
    meta' = meta
      { metaSyms = nub [ (ren s, i') | (s, i) <- metaSyms meta
                       , let i' = case (groupOf s, i) of
                                    (Just _, SIFun h n) -> SIFun h n
                                    _ -> i ]
      , metaTypes = nub ([ (ren s, t) | (s, t) <- metaTypes meta, groupOf s == Nothing ]
                         ++ [ (g, TFun a (TFun a tBool)) | g <- merged ])
      , metaArgs = map rt (metaArgs meta)
      }


------------------------------------------------------------------------
-- Logical equality (option --logical-eq)

-- | No equality function: @==@ becomes TPTP's @=@.
--
-- * The property's body is turned into a formula: @==>@, @&&@, @||@, @not@
--   become connectives, @==@ / @===@ become @=@ (or @<=>@ between Boolean
--   formulas), @/=@ becomes @!=@, any other Boolean term @b@ becomes
--   @b = true@.  The conjecture is @?[X..]: ~(formula)@.
-- * Where @==@ is used as a value inside other functions (e.g. @elem@,
--   @filter (== x)@), it is the function @eq@, defined by logical equality:
--   @eq(X,X) = true@ and @X = Y | eq(X,Y) = false@.
-- * Since disequalities must now be provable, the constructors are made
--   free: pairwise distinct (@zero != suc(X)@, @true != false@) and
--   injective (@suc(X) = suc(Y) => X = Y@), for every data type whose
--   constructors occur in the problem.
logicalEq :: Problem -> Problem
logicalEq pb0 = pb { pbItems = items', pbConjText = Just conjF }
  where
    pb = polyEq pb0
    meta = pbMeta pb
    (_, _, FApp "=" [FApp propSym _, _]) = pbConj pb
    isPropEq (IEq _ (FApp f _) _) = f == propSym
    isPropEq _ = False
    eqN = head ([ x | (x, SIFun "==" 2) <- metaSyms meta ] ++ [ x | (x, SIFun "primEqInt" 2) <- metaSyms meta ] ++ ["eq"])
    neqN = head ([ x | (x, SIFun "/=" 2) <- metaSyms meta ] ++ ["neq"])
    isEqEq (IEq _ (FApp e _) _) = e == eqN
    isEqEq _ = False
    propRhs = head [ r | IEq _ _ r <- filter isPropEq (pbItems pb) ]
    kept = [ it | it <- pbItems pb, not (isPropEq it), not (isEqEq it) ]
    symOf hs = [ s | (s, SIFun h _) <- metaSyms meta, h == hs ] ++ [ s | (s, SICon h _) <- metaSyms meta, h == hs ]
    is hs f = f `elem` symOf hs
    trueS = head (symOf "True" ++ ["true"])
    falseS = head (symOf "False" ++ ["false"])
    formulaish t = case t of
      FApp f _ -> f `elem` [eqN, neqN] || any (`is` f) ["==>", "&&", "||", "not"] || f == trueS || f == falseS
      _ -> False
    toF t = case t of
      FApp f [a, b] | f == eqN, formulaish a || formulaish b -> "(" ++ toF a ++ " <=> " ++ toF b ++ ")"
                    | f == eqN -> "(" ++ renderTerm a ++ " = " ++ renderTerm b ++ ")"
                    | f == neqN, formulaish a || formulaish b -> "~(" ++ toF a ++ " <=> " ++ toF b ++ ")"
                    | f == neqN -> "(" ++ renderTerm a ++ " != " ++ renderTerm b ++ ")"
                    | "==>" `is` f -> "(" ++ toF a ++ " => " ++ toF b ++ ")"
                    | "&&" `is` f -> "(" ++ toF a ++ " & " ++ toF b ++ ")"
                    | "||" `is` f -> "(" ++ toF a ++ " | " ++ toF b ++ ")"
      FApp f [a] | "not" `is` f -> "~" ++ toF a
      FApp f [] | f == trueS -> "$true"
                | f == falseS -> "$false"
      _ -> "(" ++ renderTerm t ++ " = " ++ trueS ++ ")"
    conjF = "~" ++ toF propRhs
    -- free constructors
    used = nub (concatMap itemSyms kept ++ termSyms propRhs ++ [trueS, falseS])
    itemSyms it = case it of
      IEq _ l r -> termSyms l ++ termSyms r
      _ -> []
    termSyms t = case t of
      FVar _ -> []
      FApp f as -> f : concatMap termSyms as
    conSyms = [ (s, h, n) | (s, SICon h n) <- metaSyms meta, s `elem` used ]
    allData = metaData meta ++ builtinData ++ [ DataDecl "Bool" [] [("False", []), ("True", [])] [] ]
    groups = nub [ [ (s, n) | (s, h, n) <- conSyms, h `elem` map fst (dataCons d) ] | d <- allData ]
    vars p n = [ p ++ show i | i <- [1 .. n] ]
    app s vs = if null vs then s else s ++ "(" ++ intercalate ", " vs ++ ")"
    quant vs f = if null vs then f else "![" ++ intercalate ", " vs ++ "]: " ++ f
    distinct = [ IRaw ("distinct_" ++ a ++ "_" ++ b)
                   (quant (vars "X" n ++ vars "Y" m) (app a (vars "X" n) ++ " != " ++ app b (vars "Y" m)))
               | g <- groups, ((a, n), i) <- zip g [0 :: Int ..], ((b, m), j) <- zip g [0 ..], i < j ]
    inject = [ IRaw ("injective_" ++ a)
                 (quant (vars "X" n ++ vars "Y" n)
                   ("(" ++ app a (vars "X" n) ++ " = " ++ app a (vars "Y" n) ++ " => ("
                    ++ intercalate " & " [ x ++ " = " ++ y | (x, y) <- zip (vars "X" n) (vars "Y" n) ] ++ "))"))
             | g <- groups, (a, n) <- g, n > 0 ]
    eqDefs = [ IComment "== as a value: defined by logical equality"
             , IRaw "eq_refl" ("![X]: " ++ eqN ++ "(X, X) = " ++ trueS)
             , IRaw "eq_diff" ("![X, Y]: (X = Y | " ++ eqN ++ "(X, Y) = " ++ falseS ++ ")") ]
    usesEq = eqN `elem` concatMap itemSyms kept || (eqN ++ "(") `Data.List.isInfixOf` (" " ++ conjF)
                                                    && any (\w -> (eqN ++ "(") `Data.List.isPrefixOf` w) (tailsAfterSep conjF)
    tailsAfterSep str = [ drop 1 t | t <- Data.List.tails str, take 1 t `elem` ["(", " ", ",", "~"] ]
    items' = [ IComment "free constructors: distinct and injective" ] ++ distinct ++ inject
             ++ (if usesEq then eqDefs else []) ++ dropDangling' kept
    dropDangling' xs = case xs of
      (IComment _ : rest@(IComment _ : _)) -> dropDangling' rest
      [IComment _] -> []
      (x : rest) -> x : dropDangling' rest
      [] -> []



------------------------------------------------------------------------
-- Built-in integer arithmetic (option --int-builtin, for Vampire)

-- | Interpret the Int primitives with TPTP's integer arithmetic.  Values of
-- type Int are  int(N)  with  int: $int > $i  (everything else stays in
-- the untyped universe $i); the primitives get conditional axioms on the
-- arithmetic values.  The problem must be printed as TFF (see Main).
intBuiltin :: Problem -> Problem
intBuiltin pb
  | not usesInt = pb
  | otherwise = pb { pbItems = axioms ++ pbItems pb
                   , pbMeta = meta0 { metaSyms = metaSyms meta0 ++ [ ("int", SIInt) | not (any isInt (metaSyms meta0)) ] } }
  where
    meta0 = pbMeta pb
    meta = meta0
    isInt (_, SIInt) = True
    isInt _ = False
    syms = metaSyms meta
    symFor h = [ s | (s, SIFun h' _) <- syms, h' == h ]
    intS = head ([ s | (s, SIInt) <- syms ] ++ ["int"])
    con c = head ([ s | (s, SICon c' _) <- syms, c' == c ] ++ [map Data.Char.toLower c])
    trueS = con "True"
    falseS = con "False"
    i v = intS ++ "(" ++ v ++ ")"
    xy = "![X: $int, Y: $int]: "
    arith h op = [ IRaw (f ++ "_def") (xy ++ f ++ "(" ++ i "X" ++ ", " ++ i "Y" ++ ") = " ++ i (op ++ "(X, Y)")) | f <- symFor h ]
    guarded h op = [ IRaw (f ++ "_def") (xy ++ "(Y != 0 => " ++ f ++ "(" ++ i "X" ++ ", " ++ i "Y" ++ ") = " ++ i (op ++ "(X, Y)") ++ ")") | f <- symFor h ]
    test f c = IRaw (f ++ "_def") (xy ++ "((" ++ c ++ " => " ++ f ++ "(" ++ i "X" ++ ", " ++ i "Y" ++ ") = " ++ trueS ++ ") & (~("
                                    ++ c ++ ") => " ++ f ++ "(" ++ i "X" ++ ", " ++ i "Y" ++ ") = " ++ falseS ++ "))")
    eqSyms = nub (symFor "primEqInt")    -- the Int instance of ==  (eq with --poly-eq)
    axioms =
      [ IComment "built-in integer arithmetic: an Int is int(N), N: $int"
      , IRaw "int_type" ("$type") ]
      ++ arith "primPlusInt" "$sum" ++ arith "primMinusInt" "$difference" ++ arith "primTimesInt" "$product"
      ++ guarded "primDivInt" "$quotient_f" ++ guarded "primModInt" "$remainder_f"
      ++ [ IRaw (f ++ "_def") ("![X: $int]: " ++ f ++ "(" ++ i "X" ++ ") = " ++ i "$uminus(X)") | f <- symFor "primNegateInt" ]
      ++ [ test f "$less(X, Y)" | f <- symFor "primLtInt" ]
      ++ [ test f "$lesseq(X, Y)" | f <- symFor "primLeInt" ]
      ++ [ test f "X = Y" | f <- eqSyms ]
    usesInt = any isInt syms || any (\(_, x) -> case x of SIFun h _ -> "prim" `Data.List.isPrefixOf` h; _ -> False) syms
