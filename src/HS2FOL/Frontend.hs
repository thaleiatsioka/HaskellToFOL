{-# LANGUAGE LambdaCase #-}
-- | Front end: parse Haskell (haskell-src-exts), load local imports, and
-- desugar into the core language of "HS2FOL.Syntax".
--
-- Desugaring done here:
--
--   * every local binder gets a unique name (@x%7@), globals keep their name
--   * local function bindings (let/where) are lambda-lifted to top level
--     (named @outer_local@); non-recursive local values become 'ELet'
--   * if/then/else, guards and multi-way if become case on Bool / guarded rhs
--   * sections, tuples, list literals, list comprehensions
--   * numeric literal patterns become Nat constructor patterns
--   * @deriving (Eq, Ord)@ generates instance declarations
--   * record declarations generate selector functions
module HS2FOL.Frontend
  ( loadProgram
  , LoadedProgram(..)
  ) where

import Control.Monad
import Control.Monad.State.Strict
import Data.Char (isUpper)
import Data.List (nub, partition, isPrefixOf)
import Data.Maybe (fromMaybe, mapMaybe, catMaybes)
import qualified Data.Map as M
import qualified Data.Set as S
import qualified Language.Haskell.Exts as H
import System.Directory (doesFileExist)
import System.FilePath (takeDirectory, (</>), (<.>))

import HS2FOL.Syntax

data LoadedProgram = LoadedProgram
  { lpProgram :: Program
  , lpProps   :: [Name]       -- ^ property names from the main file (in order)
  , lpMainModule :: String    -- ^ module name of the main file
  }

------------------------------------------------------------------------
-- Loading

-- | QuickCheck's  ===  is  infix 4; TIP's (module Tip) is  infix 3, like
-- its  =/=  (TIP sources write  n < length xs === True).
parseMode :: Bool -> FilePath -> H.ParseMode
parseMode tip fp = H.defaultParseMode
  { H.parseFilename = fp
  , H.fixities = Just (H.preludeFixities ++ H.baseFixities ++ H.infixr_ 0 ["==>"]
                       ++ (if tip then H.infix_ 3 ["===", "=/="] else H.infix_ 4 ["==="]))
  , H.extensions = map H.EnableExtension [H.ScopedTypeVariables, H.LambdaCase]
  }

parseFile :: FilePath -> String -> IO (H.Module ())
parseFile fp src =
  let tip = any (\l -> take 2 (words l) == ["import", "Tip"]) (lines src) || fp `endsWith` "Tip.hs"
      endsWith a b = reverse b == take (length b) (reverse a)
  in
  case H.parseFileContentsWithMode (parseMode tip fp) src of
    H.ParseOk m -> return (void m)
    H.ParseFailed loc msg -> fail (fp ++ ":" ++ show (H.srcLine loc) ++ ": parse error: " ++ msg)

-- | Load the prelude (given as text) and the main file with its local imports.
loadProgram :: String -> FilePath -> IO LoadedProgram
loadProgram preludeSrc mainFile = do
  preludeMod <- parseFile "<hs2fol prelude>" preludeSrc
  (mods, _) <- loadRec S.empty mainFile
  src <- readFile mainFile
  mainMod <- parseFile mainFile src
  let modDecls = [ds | (_, H.Module _ _ _ _ ds) <- mods]
      preludeDecls = case preludeMod of H.Module _ _ _ _ ds -> ds; _ -> []
      mainName = case mainMod of
        H.Module _ (Just (H.ModuleHead _ (H.ModuleName _ n) _ _)) _ _ _ -> n
        _ -> "Main"
      props = [ n | d <- (case mainMod of H.Module _ _ _ _ ds -> ds; _ -> [])
                  , n <- declNames d, "prop" `isPrefixOf` n ]
  prog <- either fail return (desugarAll preludeDecls modDecls)
  return (LoadedProgram prog (nub props) mainName)
  where
    loadRec seen fp
      | fp `S.member` seen = return ([], seen)
      | otherwise = do
          src <- readFile fp
          m <- parseFile fp src
          let imports = case m of H.Module _ _ _ is _ -> is; _ -> []
              dir = takeDirectory fp
          (subs, seen') <- foldM (\(acc, sn) imp -> do
              let H.ModuleName _ mn = H.importModule imp
                  cand = dir </> map (\c -> if c == '.' then '/' else c) mn <.> "hs"
              ex <- doesFileExist cand
              if ex then do (ms, sn') <- loadRec sn cand
                            return (acc ++ ms, sn')
                    else return (acc, sn))
            ([], S.insert fp seen) imports
          return (subs ++ [(fp, m)], seen')

declNames :: H.Decl () -> [Name]
declNames = \case
  H.FunBind _ (m : _) -> [matchName m]
  H.PatBind _ (H.PVar _ n) _ _ -> [nameStr n]
  _ -> []
  where
    matchName (H.Match _ n _ _ _) = nameStr n
    matchName (H.InfixMatch _ _ n _ _ _) = nameStr n

------------------------------------------------------------------------
-- Desugaring monad

data DS = DS
  { dsCounter :: Int
  , dsLifted  :: [FunDecl]          -- ^ lambda-lifted local functions
  , dsGlobalNames :: S.Set Name     -- ^ names already used at top level
  , dsNatPats :: Bool               -- ^ integer literal patterns are Nat patterns
  , dsLitGuards :: Maybe [(Name, Integer)]  -- ^ literal patterns turned into guards (Int)
  , dsRecords :: M.Map Name [Name]  -- ^ record constructors and their field names
  , dsConArity :: M.Map Name Int    -- ^ constructor arities (for  C{}  patterns)
  }

type D a = StateT DS (Either String) a

dfail :: String -> D a
dfail = lift . Left

fresh :: Name -> D Name
fresh base = do
  s <- get
  put s { dsCounter = dsCounter s + 1 }
  return (baseName base ++ "%" ++ show (dsCounter s))

freshGlobal :: Name -> D Name
freshGlobal base = do
  s <- get
  let used = dsGlobalNames s
      cands = base : [base ++ show i | i <- [(2::Int)..]]
      n = head [c | c <- cands, not (c `S.member` used)]
  put s { dsGlobalNames = S.insert n used }
  return n

-- | Scope: local names in scope, mapped to their core expression
-- (a renamed variable, or a lifted function applied to its free variables).
type Scope = M.Map String Expr

isLocal :: Name -> Bool
isLocal = elem '%'

------------------------------------------------------------------------
-- Top level

desugarAll :: [H.Decl ()] -> [[H.Decl ()]] -> Either String Program
desugarAll preludeDecls modDecls = evalStateT go (DS 0 [] S.empty hasNat Nothing records arities)
  where
    -- literal patterns: Nat patterns if a module defines Nat, else guards (Int)
    hasNat = or [ dheadName h == "Nat" | ds <- modDecls, H.DataDecl _ _ _ h _ _ <- ds ]
    records = M.fromList [ (nameStr n, [ nameStr f | H.FieldDecl _ fns _ <- fds, f <- fns ])
                         | ds <- preludeDecls : modDecls, H.DataDecl _ _ _ _ cons _ <- ds
                         , H.QualConDecl _ _ _ (H.RecDecl _ n fds) <- cons ]
    arities = M.fromList [ a | ds <- preludeDecls : modDecls, H.DataDecl _ _ _ _ cons _ <- ds
                             , H.QualConDecl _ _ _ c <- cons, a <- arity c ]
    arity = \case
      H.ConDecl _ n ts -> [(nameStr n, length ts)]
      H.InfixConDecl _ _ n _ -> [(nameStr n, 2)]
      H.RecDecl _ n fds -> [(nameStr n, length [ () | H.FieldDecl _ fns _ <- fds, _ <- fns ])]
    go = do
      pre <- desugarDecls preludeDecls
      users <- mapM desugarDecls modDecls
      let user = foldr mergeProg emptyProgram users
          -- user definitions override prelude definitions with the same name
          userFunNames = S.fromList (map funName (progFuns user))
          userDataNames = S.fromList (map dataName (progData user))
          -- a module that hides a Prelude class method and defines a function
          -- of the same name (TIP's Definitions.hs defines its own  <  on
          -- Nat): the module's function and its uses are renamed, the class
          -- method keeps the name for the Prelude and the instances
          methods = S.fromList [ m | c <- progClasses pre, (m, _) <- classMethods c ]
          clash = S.intersection userFunNames methods
          ren = M.fromList [ (m, EVar (m ++ "'local") []) | m <- S.toList clash ]
          renFun f = f { funName = if funName f `S.member` clash then funName f ++ "'local" else funName f
                       , funClauses = [ Clause ps (renRhs r) | Clause ps r <- funClauses f ] }
          renRhs (Plain e) = Plain (substE ren e)
          renRhs (Guarded gs) = Guarded [ (substE ren g, substE ren e) | (g, e) <- gs ]
          user' = if S.null clash then user else user { progFuns = map renFun (progFuns user) }
          pre' = pre { progFuns = filter (\f -> not (funName f `S.member` userFunNames)) (progFuns pre)
                     , progData = filter (\d -> not (dataName d `S.member` userDataNames)) (progData pre) }
          p = mergeProg pre' user'
      lifted <- gets dsLifted
      return p { progFuns = progFuns p ++ reverse lifted }

mergeProg :: Program -> Program -> Program
mergeProg a b = Program
  { progData = progData a ++ progData b
  , progSynonyms = M.union (progSynonyms b) (progSynonyms a)
  , progClasses = progClasses a ++ progClasses b
  , progInstances = progInstances a ++ progInstances b
  , progFuns = progFuns a ++ progFuns b
  }

desugarDecls :: [H.Decl ()] -> D Program
desugarDecls decls = do
  modify $ \s -> s { dsGlobalNames = S.union (dsGlobalNames s) (S.fromList (concatMap declNames decls)) }
  let sigs = M.fromList [ (nameStr n, t) | H.TypeSig _ ns t <- decls, n <- ns ]
      knownClasses = S.fromList ["Eq", "Ord", "Num"] `S.union`
                     S.fromList [ dheadName h | H.ClassDecl _ _ h _ _ <- decls ]
  datas <- concat <$> mapM dataDecl decls
  let syns = M.fromList [ (dheadName h, (dheadVars h, convType t)) | H.TypeDecl _ h t <- decls ]
  classes <- catMaybes <$> mapM classDecl decls
  insts <- catMaybes <$> mapM instDecl decls
  funs <- funDecls sigs decls
  let derived = concatMap derive [ (d, cls) | (d, clss) <- datas, cls <- clss ]
      selectors = concatMap recordSelectors (map fst datas)
  return Program
    { progData = map fst datas
    , progSynonyms = syns
    , progClasses = classes
    , progInstances = insts ++ derived
    , progFuns = funs ++ selectors
    }
  where
    _ = knownClassesUnused
    knownClassesUnused = ()

-- | A local pattern binding  (a, b) = e  becomes  t = e; a = case t of (a, b) -> a; ...
splitPatBind :: H.Decl () -> D [H.Decl ()]
splitPatBind d = case d of
  H.PatBind _ p rhs mb | not (isVarPat p) -> do
    st <- get
    put st { dsCounter = dsCounter st + 1 }
    let t = "hs2fol_pat" ++ show (dsCounter st)
        var n = H.Var () (H.UnQual () (H.Ident () n))
        sel v = H.PatBind () (H.PVar () (H.Ident () v))
                  (H.UnGuardedRhs () (H.Case () (var t) [H.Alt () p (H.UnGuardedRhs () (var v)) Nothing])) Nothing
    return (H.PatBind () (H.PVar () (H.Ident () t)) rhs mb : map sel (hpatVars p))
  _ -> return [d]
  where
    isVarPat = \case
      H.PVar {} -> True
      H.PParen _ q -> isVarPat q
      H.PBangPat _ q -> isVarPat q
      _ -> False

fieldName :: H.QName () -> Name
fieldName = \case
  H.UnQual _ n -> nameStr n
  H.Qual _ _ n -> nameStr n
  q -> H.prettyPrint q

hpatVars :: H.Pat () -> [Name]
hpatVars = \case
  H.PVar _ n -> [nameStr n]
  H.PParen _ p -> hpatVars p
  H.PBangPat _ p -> hpatVars p
  H.PAsPat _ n p -> nameStr n : hpatVars p
  H.PApp _ _ ps -> concatMap hpatVars ps
  H.PInfixApp _ a _ b -> hpatVars a ++ hpatVars b
  H.PTuple _ _ ps -> concatMap hpatVars ps
  H.PList _ ps -> concatMap hpatVars ps
  H.PIrrPat _ p -> hpatVars p
  _ -> []

-- | Group FunBind/PatBind declarations into functions.
funDecls :: M.Map Name (H.Type ()) -> [H.Decl ()] -> D [FunDecl]
funDecls sigs decls = do
  let binds = [ d | d <- decls, isBind d ]
  let bound = S.fromList (concatMap declNames binds)
      -- primitive functions: a signature without equations (prim*)
      prims = [ FunDecl { funName = n, funClauses = [], funSig = Just (convScheme t), funOrigin = OUser }
              | (n, t) <- M.toList sigs, "prim" `isPrefixOf` n, not (n `S.member` bound) ]
  fs <- forM binds $ \d -> do
    let n = head (declNames d)
    cls <- bindClauses M.empty n d
    return FunDecl { funName = n
                   , funClauses = cls
                   , funSig = convScheme <$> M.lookup n sigs
                   , funOrigin = OUser }
  return (prims ++ fs)

isBind :: H.Decl () -> Bool
isBind = \case
  H.FunBind {} -> True
  H.PatBind _ (H.PVar _ _) _ _ -> True
  _ -> False

-- | The clauses of one binding (FunBind or simple PatBind).  The name is
-- used as prefix for lambda-lifted local functions.
bindClauses :: Scope -> Name -> H.Decl () -> D [Clause]
bindClauses scope outer = \case
  H.FunBind _ ms -> mapM (matchClause scope outer) ms
  H.PatBind _ _ rhs mbinds -> do
    c <- clause scope outer [] rhs mbinds
    return [etaClause c]
  d -> dfail ("unsupported binding: " ++ H.prettyPrint d)
  where
    matchClause sc o (H.Match _ _ ps rhs mb) = clause sc o ps rhs mb
    matchClause sc o (H.InfixMatch _ p _ ps rhs mb) = clause sc o (p : ps) rhs mb

-- | @f = \x -> e@  becomes  @f x = e@.
etaClause :: Clause -> Clause
etaClause (Clause ps (Plain (ELam x b _))) = etaClause (Clause (ps ++ [PVar x]) (Plain b))
etaClause c = c

clause :: Scope -> Name -> [H.Pat ()] -> H.Rhs () -> Maybe (H.Binds ()) -> D Clause
clause scope outer ps rhs mbinds = do
  ((ps', scope1), lits) <- withLitGuards (pats scope ps)
  (wrap, scope2) <- localBinds scope1 outer mbinds
  rhs' <- desugarRhs scope2 outer rhs
  return (Clause ps' (litGuard lits (wrapRhs wrap rhs')))

-- | Run a pattern conversion, collecting the literal patterns that become
-- guards (x == n).
withLitGuards :: D a -> D (a, [(Name, Integer)])
withLitGuards m = do
  old <- gets dsLitGuards
  modify $ \s -> s { dsLitGuards = Just [] }
  r <- m
  lits <- gets dsLitGuards
  modify $ \s -> s { dsLitGuards = old }
  return (r, maybe [] reverse lits)

litGuard :: [(Name, Integer)] -> Rhs -> Rhs
litGuard [] r = r
litGuard lits r =
  let g = foldr1 (\a b -> apps (EVar "&&" []) [a, b])
            [ apps (EVar "==" []) [EVar u [], ELit n (TVar "?")] | (u, n) <- lits ]
  in case r of
       Plain e -> Guarded [(g, e)]
       Guarded gs -> Guarded [ (apps (EVar "&&" []) [g, c], e) | (c, e) <- gs ]

wrapRhs :: (Expr -> Expr) -> Rhs -> Rhs
wrapRhs w (Plain e) = Plain (w e)
wrapRhs w (Guarded gs) = Guarded [ (w g, w e) | (g, e) <- gs ]

desugarRhs :: Scope -> Name -> H.Rhs () -> D Rhs
desugarRhs scope outer = \case
  H.UnGuardedRhs _ e -> Plain <$> expr scope outer e
  H.GuardedRhss _ grs -> Guarded <$> mapM guarded grs
  where
    guarded (H.GuardedRhs _ stmts e) = do
      g <- guardStmts stmts
      e' <- expr scope outer e
      return (g, e')
    guardStmts [H.Qualifier _ g] = expr scope outer g
    guardStmts (H.Qualifier _ g : rest) = do
      a <- expr scope outer g
      b <- guardStmts rest
      return (apps (EVar "&&" []) [a, b])
    guardStmts _ = dfail "pattern guards / let in guards are not supported"

------------------------------------------------------------------------
-- Local bindings (let / where): lambda lifting

localBinds :: Scope -> Name -> Maybe (H.Binds ()) -> D (Expr -> Expr, Scope)
localBinds scope _ Nothing = return (id, scope)
localBinds scope outer (Just (H.BDecls _ ds)) = localDecls scope outer ds
localBinds _ _ (Just _) = dfail "implicit parameters are not supported"

localDecls :: Scope -> Name -> [H.Decl ()] -> D (Expr -> Expr, Scope)
localDecls scope outer ds0 = do
  ds <- concat <$> mapM splitPatBind ds0
  let binds = filter isBind ds
      names = concatMap declNames binds
      isFun d = case d of
        H.FunBind _ (H.Match _ _ ps _ _ : _) -> not (null ps)
        H.FunBind _ (H.InfixMatch {} : _) -> True
        H.PatBind _ _ (H.UnGuardedRhs _ (H.Lambda {})) _ -> True
        _ -> False
  -- Value bindings that are not (mutually) recursive become lets; every
  -- other binding is lifted to the top level.
  let (funBinds, valBinds0) = partition isFun binds
      groupNames = S.fromList names
      mentions d = S.fromList (concatMap hsNames (declRhsExps d)) `S.intersection` groupNames
      recursiveVal d = head (declNames d) `S.member` closure d
      closure d = go S.empty (S.toList (mentions d))
        where go acc [] = acc
              go acc (x:xs) | x `S.member` acc = go acc xs
                            | otherwise = go (S.insert x acc)
                                (xs ++ concat [ S.toList (mentions d') | d' <- binds, declNames d' == [x] ])
      (recVals, valBinds) = partition recursiveVal valBinds0
      liftBinds = funBinds ++ recVals
  -- names for lifted functions
  liftNames <- forM liftBinds $ \d -> do
    let n = head (declNames d)
    g <- freshGlobal (outer ++ "_" ++ n)
    return (n, g)
  valNames <- forM valBinds $ \d -> do
    let n = head (declNames d)
    u <- fresh n
    return (n, u)
  let marker g = EVar ("LIFT:" ++ g) []
      scopeM = M.union (M.fromList ([ (n, marker g) | (n, g) <- liftNames ]
                                   ++ [ (n, EVar u []) | (n, u) <- valNames ])) scope
  -- desugar lifted bodies
  liftedRaw <- forM (zip liftBinds liftNames) $ \(d, (_, g)) -> do
    cls <- bindClauses scopeM g d
    return (g, cls)
  -- free variables of each lifted function (closed over the group)
  let isGlobalName x = not (isLocal x)
      directFvs = M.fromList [ (g, nub (concatMap (clauseFvs isGlobalName) cls)) | (g, cls) <- liftedRaw ]
      directLifts = M.fromList [ (g, nub (concatMap clauseMarkers cls)) | (g, cls) <- liftedRaw ]
      fixFvs m = let m' = M.mapWithKey (\g fvs -> nub (fvs ++ concat [ M.findWithDefault [] h m | h <- M.findWithDefault [] g directLifts ])) m
                 in if m' == m then m else fixFvs m'
      fvsOf = fixFvs directFvs
      replaceMarkers = mapMarkers (\g -> apps (EVar g []) [ EVar v [] | v <- M.findWithDefault [] g fvsOf ])
  forM_ liftedRaw $ \(g, cls) -> do
    let fvs = M.findWithDefault [] g fvsOf
        cls' = [ Clause (map PVar fvs ++ ps) (mapRhs replaceMarkers rhs) | Clause ps rhs <- cls ]
    -- the fvs are renamed per clause to keep binders unique
    cls'' <- mapM freshenClause cls'
    modify $ \s -> s { dsLifted = FunDecl g cls'' Nothing (OLocal outer g) : dsLifted s }
  -- value bindings, in dependency order
  vals <- forM (zip valBinds valNames) $ \(d, (_, u)) -> do
    rhsE <- valueRhs scopeM outer d
    return (u, replaceMarkers rhsE)
  let ordered = topoVals vals
      scope' = M.map replaceMarkers scopeM
      wrap body = foldr (\(u, e) b -> ELet u e b) (replaceMarkers body) ordered
  return (wrap, scope')
  where
    mapRhs f (Plain e) = Plain (f e)
    mapRhs f (Guarded gs) = Guarded [ (f g, f e) | (g, e) <- gs ]
    clauseFvs isG (Clause ps rhs) =
      let bound = S.fromList (concatMap patVars ps)
          fv e = filter (not . (`S.member` bound)) (freeVars (\x -> isG x || "LIFT:" `isPrefixOf` x) e)
      in case rhs of
           Plain e -> fv e
           Guarded gs -> concat [ fv g ++ fv e | (g, e) <- gs ]
    clauseMarkers (Clause _ rhs) = case rhs of
      Plain e -> markers e
      Guarded gs -> concat [ markers g ++ markers e | (g, e) <- gs ]
    valueRhs sc o d = case d of
      H.PatBind _ _ rhs mb -> do
        (w, sc') <- localBinds sc o mb
        r <- desugarRhs sc' o rhs
        case wrapRhs w r of
          Plain e -> return e
          Guarded gs -> return (foldr (\(g, e) rest -> ifE g e rest) EFail gs)
      H.FunBind _ [H.Match _ _ [] rhs mb] -> valueRhs sc o (H.PatBind () (H.PWildCard ()) rhs mb)
      _ -> dfail "unsupported local binding"
    topoVals vs =
      let go done [] = reverse done
          go done pending =
            let doneNames = S.fromList (map fst done)
                pendNames = S.fromList (map fst pending)
                ready = [ v | v@(_, e) <- pending
                            , all (\x -> not (x `S.member` pendNames) || x `S.member` doneNames)
                                  (freeVars (not . isLocal) e) ]
            in case ready of
                 [] -> reverse done ++ pending
                 (r:_) -> go (r : done) (filter ((/= fst r) . fst) pending)
      in go [] vs

markers :: Expr -> [Name]
markers e = [ drop 5 x | x <- allVars e, "LIFT:" `isPrefixOf` x ]
  where
    allVars ex = case ex of
      EVar x _ -> [x]
      EApp a b -> allVars a ++ allVars b
      ELam _ b _ -> allVars b
      ECase s alts -> allVars s ++ concat [ rhsVars r | Alt _ r <- alts ]
      ELet _ a b -> allVars a ++ allVars b
      _ -> []
    rhsVars (Plain x) = allVars x
    rhsVars (Guarded gs) = concat [ allVars g ++ allVars x | (g, x) <- gs ]

mapMarkers :: (Name -> Expr) -> Expr -> Expr
mapMarkers f = go
  where
    go e = case e of
      EVar x _ | "LIFT:" `isPrefixOf` x -> f (drop 5 x)
      EApp a b -> EApp (go a) (go b)
      ELam x b i -> ELam x (go b) i
      ECase s alts -> ECase (go s) [ Alt p (goR r) | Alt p r <- alts ]
      ELet x a b -> ELet x (go a) (go b)
      _ -> e
    goR (Plain x) = Plain (go x)
    goR (Guarded gs) = [ (go g, go x) | (g, x) <- gs ] `seq` Guarded [ (go g, go x) | (g, x) <- gs ]

-- | Rename the variables bound by a clause's patterns (used after lifting,
-- when the free variables became parameters).
freshenClause :: Clause -> D Clause
freshenClause (Clause ps rhs) = do
  let vs = concatMap patVars ps
  new <- mapM fresh vs
  let ren = M.fromList (zip vs new)
      sub = M.map (\v -> EVar v []) ren
      renP p = case p of
        PVar x -> PVar (ren M.! x)
        PAs x q -> PAs (ren M.! x) (renP q)
        PCon c qs -> PCon c (map renP qs)
        PWild -> PWild
  return (Clause (map renP ps) (case rhs of
                                  Plain e -> Plain (substE sub e)
                                  Guarded gs -> Guarded [ (substE sub g, substE sub e) | (g, e) <- gs ]))

-- | Names (as strings) mentioned in the right-hand sides of a declaration.
declRhsExps :: H.Decl () -> [H.Exp ()]
declRhsExps d = case d of
  H.FunBind _ ms -> concat [ rhsExps r ++ bindExps mb | H.Match _ _ _ r mb <- ms ]
                    ++ concat [ rhsExps r ++ bindExps mb | H.InfixMatch _ _ _ _ r mb <- ms ]
  H.PatBind _ _ r mb -> rhsExps r ++ bindExps mb
  _ -> []
  where
    rhsExps (H.UnGuardedRhs _ e) = [e]
    rhsExps (H.GuardedRhss _ gs) = concat [ e : [ g | H.Qualifier _ g <- ss ] | H.GuardedRhs _ ss e <- gs ]
    bindExps (Just (H.BDecls _ ds)) = concatMap declRhsExps ds
    bindExps _ = []

hsNames :: H.Exp () -> [Name]
hsNames e = [ nameStr n | H.UnQual _ n <- universeQNames e ]
  where
    universeQNames :: H.Exp () -> [H.QName ()]
    universeQNames ex = [ q | H.Var _ q <- universeExp ex ] ++ [ q | H.QVarOp _ q <- universeOps ex ]
    universeExp :: H.Exp () -> [H.Exp ()]
    universeExp ex = ex : concatMap universeExp (childrenExp ex)
    universeOps ex = [ op | H.InfixApp _ _ op _ <- universeExp ex ]
                  ++ [ op | H.LeftSection _ _ op <- universeExp ex ]
                  ++ [ op | H.RightSection _ op _ <- universeExp ex ]

childrenExp :: H.Exp () -> [H.Exp ()]
childrenExp ex = case ex of
  H.InfixApp _ a _ b -> [a, b]
  H.App _ a b -> [a, b]
  H.NegApp _ a -> [a]
  H.Lambda _ _ b -> [b]
  H.Let _ (H.BDecls _ ds) b -> b : concatMap declRhsExps ds
  H.If _ a b c -> [a, b, c]
  H.Case _ s alts -> s : concat [ altExps a | a <- alts ]
  H.Tuple _ _ es -> es
  H.List _ es -> es
  H.Paren _ a -> [a]
  H.LeftSection _ a _ -> [a]
  H.RightSection _ _ a -> [a]
  H.ListComp _ e qs -> e : concat [ stmtExps s | H.QualStmt _ s <- qs ]
  H.ExpTypeSig _ a _ -> [a]
  H.MultiIf _ gs -> concat [ e : [ g | H.Qualifier _ g <- ss ] | H.GuardedRhs _ ss e <- gs ]
  _ -> []
  where
    altExps (H.Alt _ _ r mb) = (case r of
        H.UnGuardedRhs _ e -> [e]
        H.GuardedRhss _ gs -> concat [ e : [ g | H.Qualifier _ g <- ss ] | H.GuardedRhs _ ss e <- gs ])
      ++ (case mb of Just (H.BDecls _ ds) -> concatMap declRhsExps ds; _ -> [])
    stmtExps (H.Generator _ _ e) = [e]
    stmtExps (H.Qualifier _ e) = [e]
    stmtExps (H.LetStmt _ (H.BDecls _ ds)) = concatMap declRhsExps ds
    stmtExps _ = []

------------------------------------------------------------------------
-- Patterns

pats :: Scope -> [H.Pat ()] -> D ([Pat], Scope)
pats scope [] = return ([], scope)
pats scope (p : ps) = do
  (p', s1) <- pat scope p
  (ps', s2) <- pats s1 ps
  return (p' : ps', s2)

pat :: Scope -> H.Pat () -> D (Pat, Scope)
pat scope = \case
  H.PVar _ n -> do
    u <- fresh (nameStr n)
    return (PVar u, M.insert (nameStr n) (EVar u []) scope)
  H.PWildCard _ -> return (PWild, scope)
  H.PParen _ p -> pat scope p
  H.PBangPat _ p -> pat scope p
  H.PAsPat _ n p -> do
    u <- fresh (nameStr n)
    (p', s) <- pat (M.insert (nameStr n) (EVar u []) scope) p
    return (PAs u p', s)
  H.PApp _ q ps -> do
    (ps', s) <- pats scope ps
    return (PCon (qconName q) ps', s)
  H.PInfixApp _ a q b -> do
    (ps', s) <- pats scope [a, b]
    return (PCon (qconName q) ps', s)
  H.PTuple _ _ ps -> do
    (ps', s) <- pats scope ps
    return (PCon (tupleName (length ps)) ps', s)
  H.PList _ ps -> do
    (ps', s) <- pats scope ps
    return (foldr (\a b -> PCon ":" [a, b]) (PCon "[]" []) ps', s)
  H.PLit _ sign (H.Int _ n0 _) -> do
    let n = case sign of H.Negative _ -> negate n0; _ -> n0
    natp <- gets dsNatPats
    lits <- gets dsLitGuards
    case lits of
      _ | natp && n >= 0 -> return (natPat n, scope)
      Just ls -> do
        u <- fresh "lit"
        modify $ \s -> s { dsLitGuards = Just ((u, n) : ls) }
        return (PVar u, scope)
      Nothing -> dfail ("an integer literal pattern is only supported in equations and case alternatives: "
                        ++ show n)
  H.PRec _ q [] -> do                 -- C{}: the constructor, any arguments
    ar <- gets dsConArity
    case M.lookup (qconName q) ar of
      Just k -> return (PCon (qconName q) (replicate k PWild), scope)
      Nothing -> dfail ("unknown constructor in pattern: " ++ H.prettyPrint q)
  p -> dfail ("unsupported pattern: " ++ H.prettyPrint p)

natPat :: Integer -> Pat
natPat 0 = PCon "Zero" []
natPat n = PCon "Suc" [natPat (n - 1)]

------------------------------------------------------------------------
-- Expressions

expr :: Scope -> Name -> H.Exp () -> D Expr
expr scope outer = go
  where
    go :: H.Exp () -> D Expr
    go = \case
      H.Var _ q -> return (varRef scope (qvarName q))
      H.Con _ q -> return (ECon (qconName q))
      H.Lit _ (H.Int _ n _) -> return (ELit n (TVar "?"))
      H.Lit _ l -> dfail ("unsupported literal: " ++ H.prettyPrint l)
      H.App _ (H.Var _ q) _ | qvarName q == "error" -> return EFail
      H.App _ a b -> EApp <$> go a <*> go b
      H.InfixApp _ a op b
        | opName op == "$" -> EApp <$> go a <*> go b
        | otherwise -> do
            a' <- go a; b' <- go b
            return (apps (opRef op) [a', b'])
      H.Paren _ e -> go e
      H.RecConstr _ q fus -> do
        let c = qconName q
        recs <- gets dsRecords
        fields <- maybe (dfail ("not a record constructor: " ++ c)) return (M.lookup c recs)
        vals <- mapM (\(f, e) -> (,) f <$> go e) [ (fieldName fq, e) | H.FieldUpdate _ fq e <- fus ]
        args <- forM fields $ \f -> maybe (dfail ("record construction without field " ++ f)) return (lookup f vals)
        return (apps (ECon c) args)
      H.RecUpdate _ r fus -> do
        recs <- gets dsRecords
        r' <- go r
        vals <- mapM (\(f, e) -> (,) f <$> go e) [ (fieldName fq, e) | H.FieldUpdate _ fq e <- fus ]
        case [ (c, fs) | (c, fs) <- M.toList recs, all ((`elem` fs) . fst) vals ] of
          [(c, fields)] -> do
            xs <- mapM fresh fields
            let body = apps (ECon c) [ maybe (EVar x []) id (lookup f vals) | (f, x) <- zip fields xs ]
            return (ECase r' [Alt (PCon c (map PVar xs)) (Plain body)])
          _ -> dfail "record update: the fields must belong to exactly one constructor"
      H.NegApp _ (H.Lit _ (H.Int _ n _)) -> return (ELit (negate n) (TVar "?"))
      H.NegApp _ a -> do
        a' <- go a
        return (EApp (EVar "negate" []) a')
      H.Lambda _ ps body -> lambda ps body
      H.LCase _ alts -> do
        u <- fresh "lc"
        alts' <- mapM (alt scope outer) alts
        return (ELam u (ECase (EVar u []) alts') (LamInfo (H.prettyPrint (H.LCase () alts))))
      H.Let _ binds body -> do
        (w, s') <- localBinds scope outer (Just binds)
        w <$> expr s' outer body
      H.If _ c t e -> ifE <$> go c <*> go t <*> go e
      H.MultiIf _ grs -> do
        gs <- forM grs $ \(H.GuardedRhs _ ss e) -> case ss of
          [H.Qualifier _ g] -> (,) <$> go g <*> go e
          _ -> dfail "unsupported multi-way if"
        return (foldr (\(g, e) rest -> ifE g e rest) EFail gs)
      H.Case _ s alts -> ECase <$> go s <*> mapM (alt scope outer) alts
      H.Tuple _ _ es -> apps (ECon (tupleName (length es))) <$> mapM go es
      H.List _ es -> foldr (\a b -> apps (ECon ":") [a, b]) (ECon "[]") <$> mapM go es
      H.LeftSection _ e op -> do
        e' <- go e
        return (EApp (opRef op) e')
      sec@(H.RightSection _ op e) -> do
        e' <- go e
        x <- fresh "x"
        return (ELam x (apps (opRef op) [EVar x [], e']) (LamInfo (H.prettyPrint sec)))
      H.ExpTypeSig _ e _ -> go e
      H.ListComp _ e quals -> listComp e [ s | H.QualStmt _ s <- quals ]
      H.EnumFromTo _ a b -> do
        a' <- go a; b' <- go b
        return (apps (EVar "enumFromTo" []) [a', b'])
      e -> dfail ("unsupported expression: " ++ H.prettyPrint e)

    opRef op = case op of
      H.QVarOp _ q -> varRef scope (qvarName q)
      H.QConOp _ q -> ECon (qconName q)

    lambda [] body = go body
    lambda (p : ps) body = do
      let info = LamInfo (H.prettyPrint (H.Lambda () (p : ps) body))
      case p of
        H.PVar _ n -> do
          u <- fresh (nameStr n)
          b <- expr (M.insert (nameStr n) (EVar u []) scope) outer (mkLam ps body)
          return (ELam u b info)
        _ -> do
          u <- fresh "p"
          (p', s') <- pat scope p
          b <- expr s' outer (mkLam ps body)
          return (ELam u (ECase (EVar u []) [Alt p' (Plain b)]) info)
    mkLam [] b = b
    mkLam ps b = H.Lambda () ps b

    -- list comprehensions; [e | x <- xs, guards] becomes map/filter
    listComp e quals = case quals of
      [] -> (\e' -> apps (ECon ":") [e', ECon "[]"]) <$> go e
      (H.Generator _ (H.PVar _ n) l : rest)
        | all isQualifier rest -> do
            l' <- go l
            x <- fresh (nameStr n)
            let scope' = M.insert (nameStr n) (EVar x []) scope
                gs = [ g | H.Qualifier _ g <- rest ]
            gs' <- mapM (expr scope' outer) gs
            e' <- expr scope' outer e
            let filtered = case gs' of
                  [] -> l'
                  _ -> apps (EVar "filter" []) [ELam x (foldr1 (\a b -> apps (EVar "&&" []) [a, b]) gs') (compInfo n gs), l']
                isId = case e' of EVar v _ -> v == x; _ -> False
            if isId then return filtered
            else do
              x2 <- fresh (nameStr n)
              let e2 = substE (M.singleton x (EVar x2 [])) e'
              return (apps (EVar "map" []) [ELam x2 e2 (LamInfo (H.prettyPrint (H.Lambda () [H.PVar () n] e))), filtered])
      (H.Generator _ p l : rest) -> do
        l' <- go l
        u <- fresh "u"
        (p', s') <- pat scope p
        inner <- expr s' outer (H.ListComp () e (map (H.QualStmt ()) rest))
        let f = ELam u (ECase (EVar u []) [Alt p' (Plain inner), Alt PWild (Plain (ECon "[]"))]) (LamInfo "<comprehension>")
        return (apps (EVar "concatMap" []) [f, l'])
      (H.Qualifier _ g : rest) -> do
        g' <- go g
        inner <- go (H.ListComp () e (map (H.QualStmt ()) rest))
        return (ifE g' inner (ECon "[]"))
      (H.LetStmt _ binds : rest) -> do
        (w, s') <- localBinds scope outer (Just binds)
        w <$> expr s' outer (H.ListComp () e (map (H.QualStmt ()) rest))
      _ -> dfail "unsupported list comprehension"
    isQualifier (H.Qualifier {}) = True
    isQualifier _ = False
    compInfo n gs = LamInfo (H.prettyPrint (H.Lambda () [H.PVar () n] (foldr1 (\a b -> H.InfixApp () a (H.QVarOp () (H.UnQual () (H.Symbol () "&&"))) b) gs)))

alt :: Scope -> Name -> H.Alt () -> D Alt
alt scope outer (H.Alt _ p rhs mb) = do
  ((p', s1), lits) <- withLitGuards (pat scope p)
  (w, s2) <- localBinds s1 outer mb
  r <- desugarRhs s2 outer rhs
  return (Alt p' (litGuard lits (wrapRhs w r)))

ifE :: Expr -> Expr -> Expr -> Expr
ifE c t e = ECase c [Alt (PCon "True" []) (Plain t), Alt (PCon "False" []) (Plain e)]

varRef :: Scope -> Name -> Expr
varRef scope n = case M.lookup n scope of
  Just e -> e
  Nothing -> case n of
    "otherwise" -> eTrue
    "undefined" -> EFail
    _ -> EVar n []

------------------------------------------------------------------------
-- Names

nameStr :: H.Name () -> String
nameStr (H.Ident _ s) = s
nameStr (H.Symbol _ s) = s

qvarName :: H.QName () -> String
qvarName = \case
  H.UnQual _ n -> nameStr n
  H.Qual _ _ n -> nameStr n
  H.Special _ s -> specialName s

qconName :: H.QName () -> String
qconName = qvarName

specialName :: H.SpecialCon () -> String
specialName = \case
  H.UnitCon _ -> "()"
  H.ListCon _ -> "[]"
  H.Cons _ -> ":"
  H.TupleCon _ _ n -> tupleName n
  H.FunCon _ -> "->"
  _ -> "?special"

opName :: H.QOp () -> String
opName (H.QVarOp _ q) = qvarName q
opName (H.QConOp _ q) = qconName q

------------------------------------------------------------------------
-- Types

convType :: H.Type () -> Type
convType = \case
  H.TyVar _ n -> TVar (nameStr n)
  H.TyFun _ a b -> TFun (convType a) (convType b)
  H.TyList _ t -> TCon "[]" [convType t]
  H.TyTuple _ _ ts -> TCon (tupleName (length ts)) (map convType ts)
  H.TyParen _ t -> convType t
  H.TyBang _ _ _ t -> convType t
  H.TyForall _ _ _ t -> convType t
  t@(H.TyApp {}) -> case tyspine t [] of
    (H.TyCon _ q, args) -> TCon (qconName q) (map convType args)
    (H.TyList _ _, _) -> error "bad list type"
    (h, _) -> error ("unsupported type application: " ++ H.prettyPrint h)
  H.TyCon _ q -> TCon (qconName q) []
  t -> error ("unsupported type: " ++ H.prettyPrint t)
  where
    tyspine (H.TyApp _ f a) acc = tyspine f (a : acc)
    tyspine (H.TyParen _ t) acc = tyspine t acc
    tyspine h acc = (h, acc)

convScheme :: H.Type () -> Scheme
convScheme t = case t of
  H.TyForall _ _ (Just ctx) body -> Forall (tyVars (convType body)) (convContext ctx) (convType body)
  _ -> let ty = convType t in Forall (tyVars ty) [] ty

convContext :: H.Context () -> [Pred]
convContext = \case
  H.CxSingle _ a -> asst a
  H.CxTuple _ as -> concatMap asst as
  H.CxEmpty _ -> []
  where
    asst (H.TypeA _ t) = case convType t of
      TCon c [ty] -> [Pred c ty]
      _ -> []
    asst (H.ParenA _ a) = asst a
    asst _ = []

dheadName :: H.DeclHead () -> Name
dheadName = \case
  H.DHead _ n -> nameStr n
  H.DHApp _ h _ -> dheadName h
  H.DHParen _ h -> dheadName h
  H.DHInfix _ _ n -> nameStr n

dheadVars :: H.DeclHead () -> [Name]
dheadVars = \case
  H.DHead _ _ -> []
  H.DHApp _ h v -> dheadVars h ++ [tvbName v]
  H.DHParen _ h -> dheadVars h
  H.DHInfix _ v _ -> [tvbName v]
  where
    tvbName (H.UnkindedVar _ n) = nameStr n
    tvbName (H.KindedVar _ n _) = nameStr n

------------------------------------------------------------------------
-- Data, classes, instances

dataDecl :: H.Decl () -> D [(DataDecl, [Name])]
dataDecl = \case
  H.DataDecl _ _ _ h cons derivs -> do
    let cs = [ conDecl c | H.QualConDecl _ _ _ c <- cons ]
        d = DataDecl { dataName = dheadName h
                     , dataParams = dheadVars h
                     , dataCons = [ (n, ts) | (n, ts, _) <- cs ]
                     , dataFields = [ (n, fs) | (n, _, fs) <- cs ] }
        clss = [ irName r | H.Deriving _ _ rs <- derivs, r <- rs ]
    return [(d, clss)]
  _ -> return []
  where
    conDecl = \case
      H.ConDecl _ n ts -> (nameStr n, map convType ts, map (const Nothing) ts)
      H.InfixConDecl _ a n b -> (nameStr n, [convType a, convType b], [Nothing, Nothing])
      H.RecDecl _ n fds -> let fs = [ (nameStr f, convType t) | H.FieldDecl _ fns t <- fds, f <- fns ]
                           in (nameStr n, map snd fs, map (Just . fst) fs)
    irName = \case
      H.IRule _ _ _ ih -> ihName ih
      H.IParen _ r -> irName r
    ihName = \case
      H.IHCon _ q -> qconName q
      H.IHParen _ i -> ihName i
      H.IHApp _ i _ -> ihName i
      H.IHInfix _ _ q -> qconName q

classDecl :: H.Decl () -> D (Maybe ClassDecl)
classDecl = \case
  H.ClassDecl _ _ h _ items -> do
    let v = case dheadVars h of [a] -> a; _ -> "a"
        ds = [ d | H.ClsDecl _ d <- fromMaybe [] items ]
        meths = [ (nameStr n, convType t) | H.TypeSig _ ns t <- ds, n <- ns ]
    defs <- forM (filter isBind ds) $ \d -> do
      let n = head (declNames d)
      cls <- bindClauses M.empty n d
      return FunDecl { funName = n, funClauses = cls, funSig = Nothing
                     , funOrigin = ODefault (dheadName h) n }
    return (Just ClassDecl { className = dheadName h, classVar = v
                           , classMethods = meths, classDefaults = defs })
  _ -> return Nothing

instDecl :: H.Decl () -> D (Maybe InstDecl)
instDecl = \case
  H.InstDecl _ _ rule items -> do
    let (ctx, ih) = unRule rule
        (cls, ty) = unHead ih
        ds = [ d | H.InsDecl _ d <- fromMaybe [] items, isBind d ]
    meths <- forM ds $ \d -> do
      let n = head (declNames d)
      cls' <- bindClauses M.empty n d
      return FunDecl { funName = n, funClauses = cls', funSig = Nothing
                     , funOrigin = OMethod cls n ty }
    return (Just InstDecl { instClass = cls, instHead = ty
                          , instContext = maybe [] convContext ctx
                          , instMethods = meths })
  _ -> return Nothing
  where
    unRule (H.IRule _ _ ctx ih) = (ctx, ih)
    unRule (H.IParen _ r) = unRule r
    unHead = \case
      H.IHApp _ (H.IHCon _ q) t -> (qconName q, convType t)
      H.IHApp _ i t -> let (c, _) = unHead i in (c, convType t)
      H.IHParen _ i -> unHead i
      H.IHCon _ q -> (qconName q, TCon "?" [])
      H.IHInfix _ t q -> (qconName q, convType t)

-- | Derived instances (Eq and Ord); other derived classes are ignored.
derive :: (DataDecl, Name) -> [InstDecl]
derive (d, cls) = case cls of
  "Eq" -> [mkInst "Eq" [ FunDecl "==" eqClauses Nothing (OMethod "Eq" "==" headTy) ]]
  "Ord" -> [mkInst "Ord" [ FunDecl "compare" cmpClauses Nothing (OMethod "Ord" "compare" headTy) ]]
  _ -> []
  where
    headTy = TCon (dataName d) (map TVar (dataParams d))
    mkInst c ms = InstDecl c headTy [ Pred c (TVar a) | a <- dataParams d ] ms
    cons = dataCons d
    vars pre n = [ pre ++ "%d" ++ show i | i <- [1 .. n] ]
    eqClauses =
      [ Clause [PCon c (map PVar xs), PCon c (map PVar ys)]
               (Plain (conj [ apps (EVar "==" []) [EVar x [], EVar y []] | (x, y) <- zip xs ys ]))
      | (c, ts) <- cons, let n = length ts, let xs = vars "x" n, let ys = vars "y" n ]
      ++ [ Clause [PWild, PWild] (Plain eFalse) | length cons > 1 ]
    conj [] = eTrue
    conj es = foldr1 (\a b -> apps (EVar "&&" []) [a, b]) es
    cmpClauses =
      [ Clause [PCon c (map PVar xs), PCon c' (map PVar ys)] (Plain body)
      | (i, (c, ts)) <- zip [(0::Int)..] cons, (j, (c', ts')) <- zip [0..] cons
      , let xs = if i == j || True then vars "x" (length ts) else []
      , let ys = vars "y" (length ts')
      , let body | i < j = ECon "LT"
                 | i > j = ECon "GT"
                 | otherwise = lexi [ apps (EVar "compare" []) [EVar x [], EVar y []] | (x, y) <- zip xs ys ] ]
    lexi [] = ECon "EQ"
    lexi es = foldr1 (\a b -> apps (EVar "thenCmp" []) [a, b]) es

recordSelectors :: DataDecl -> [FunDecl]
recordSelectors d =
  [ FunDecl f [ Clause [PCon c [ if j == i then PVar "r%sel" else PWild | j <- [0 .. length fs - 1] ]] (Plain (EVar "r%sel" []))
              | (c, fs) <- dataFields d, i <- [ k | (k, Just f') <- zip [0..] fs, f' == f ] ]
            Nothing OUser
  | f <- nub [ f | (_, fs) <- dataFields d, Just f <- fs ] ]
