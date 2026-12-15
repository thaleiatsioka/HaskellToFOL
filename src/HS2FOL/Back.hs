{-# LANGUAGE LambdaCase #-}
-- | Mapping prover answers back to Haskell values, and checking them.
module HS2FOL.Back
  ( readMeta
  , parseAnswer
  , Answer(..)
  , counterexample
  , verify
  , Verdict(..)
    -- used by HS2FOL.Repair
  , Rule(..), readRules, vampireDefs, expandDefs, substF, builtinData
  , symInfo, paren, hsVar, defaultVal, answerAlternatives, defaultTerm
  ) where

import Control.Exception (try, SomeException, evaluate)
import Control.Monad.State.Strict
import Data.Char (isAlphaNum, isUpper, isLower, isDigit, isSpace)
import Data.List (isPrefixOf, isInfixOf, intercalate)
import Data.Maybe (fromMaybe, mapMaybe, listToMaybe)
import qualified Data.Map as M
import System.Directory (getTemporaryDirectory, createDirectoryIfMissing)
import System.Exit (ExitCode(..))
import System.FilePath ((</>), takeDirectory, takeBaseName)
import System.Process (readProcessWithExitCode)
import System.Posix.Process (getProcessID)
import System.Timeout (timeout)

import HS2FOL.Syntax
import HS2FOL.Meta

readMeta :: String -> Either String Meta
readMeta src = case [ drop (length metaPrefix) l | l <- lines src, metaPrefix `isPrefixOf` l ] of
  (m : _) -> case reads m of
    [(meta, _)] -> Right meta
    _ -> Left "could not read hs2fol metadata"
  [] -> Left "not an hs2fol problem file (no metadata line)"

------------------------------------------------------------------------
-- Prover output

data Answer
  = Answer String [Maybe FTerm]   -- ^ prover name, one (optional) term per conjecture variable
  | NoAnswer String               -- ^ reason
  deriving Show

-- | Understands E / Vampire (@SZS answers Tuple [[...]|_]@) and Twee
-- (@The goal is true when:@ followed by @X = t@ lines).
parseAnswer :: [String] -> String -> Answer
parseAnswer vars out
  | Just tup <- szsTuple = case parseTuple tup of
      Just ts | length ts == length vars -> Answer prover (map Just ts)
      Just ts -> NoAnswer ("answer tuple has " ++ show (length ts) ++ " components, expected " ++ show (length vars))
      Nothing -> NoAnswer ("could not parse answer tuple: " ++ tup)
  | "The goal is true when:" `isInfixOf` out =
      let ls = takeWhile (not . all isSpace) (drop 1 (dropWhile (not . ("The goal is true when:" `isInfixOf`)) (lines out)))
          binds = mapMaybe bindLine ls
          -- twee renames the conjecture's variables (X, Y, Z, ...), in order
          byName = M.fromList binds
          tweeNames = take (length vars) (["X", "Y", "Z", "W", "V", "U", "T", "S"] ++ [ "X" ++ show i | i <- [(1::Int)..] ])
      in if length binds == length vars
           then Answer "twee" (map (Just . snd) binds)
           else Answer "twee" [ M.lookup v byName | v <- tweeNames ]
  | twee && "RESULT: Theorem" `isInfixOf` out = Answer "twee" (map (const Nothing) vars)
  | any (`isInfixOf` out) ["SZS status Theorem", "SZS status Unsatisfiable"] && null vars = Answer prover []
  | any (`isInfixOf` out) ["SZS status Theorem", "SZS status Unsatisfiable"] =
      NoAnswer "proof found but no answer tuple was printed"
  | otherwise = NoAnswer (status out)
  where
    prover | "Vampire" `isInfixOf` out || " for " `isInfixOf` (fromMaybe "" szsLine) = "vampire"
           | "# " `isInfixOf` out || "eprover" `isInfixOf` out = "E"
           | otherwise = "prover"
    twee = "Here is the input problem" `isInfixOf` out || "RESULT:" `isInfixOf` out
    szsLine = listToMaybe [ l | l <- lines out, "SZS answers Tuple" `isInfixOf` l ]
    szsTuple = do
      l <- szsLine
      let rest = dropWhile isSpace (drop (length "SZS answers Tuple") (snd (breakOn "SZS answers Tuple" l)))
      return rest
    bindLine l = case break (== '=') (dropWhile isSpace l) of
      (v, '=' : t) -> do
        tm <- parseTerm (dropWhile isSpace t)
        return (trim v, tm)
      _ -> Nothing
    status o = case [ l | l <- lines o, "SZS status" `isInfixOf` l || "RESULT:" `isInfixOf` l ] of
      (l : _) -> trim l
      [] -> "no result (timeout or no proof)"

breakOn :: String -> String -> (String, String)
breakOn pat s = go "" s
  where
    go acc r@(c : cs) | pat `isPrefixOf` r = (reverse acc, r)
                      | otherwise = go (c : acc) cs
    go acc [] = (reverse acc, [])

trim :: String -> String
trim = reverse . dropWhile isSpace . reverse . dropWhile isSpace

-- | Parse  [[t1, t2]|_]  or  [[t1,t2],[...]|_]  and return the first tuple.
parseTuple :: String -> Maybe [FTerm]
parseTuple s0 = case parseTupleAlts s0 of
  Just (ts : _) -> Just ts
  _ -> Nothing

-- | All alternatives of an answer tuple.  Vampire may give a disjunctive
-- answer, @[(∀X0.[a1,..]|[b1,..])|_]@ or @[∀X0.([a1,..]|[b1,..])|_]@:
-- one of the alternatives is a solution, but not necessarily a known one.
parseTupleAlts :: String -> Maybe [[FTerm]]
parseTupleAlts s0 = do
  s1 <- expect '[' (skip s0)
  let s2 = forall' (paren' (forall' (skip s1)))
      s3 = paren' s2
  alts (skip s3)
  where
    paren' s = case skip s of ('(' : r) -> skip r; r -> r
    forall' s = case skip s of
      ('\8704' : r) -> skip (drop 1 (dropWhile (/= '.') r))
      r -> r
    alts s = do
      s' <- expect '[' (skip s)
      (ts, r) <- terms (skip s')
      case skip r of
        ('|' : r') | ('[' : _) <- skip r' -> do rest <- alts r'; return (ts : rest)
        _ -> return [ts]
    terms s = do
      (t, r) <- term s
      case skip r of
        (',' : r') -> do (ts, r'') <- terms (skip r'); return (t : ts, r'')
        (']' : r') -> return ([t], r')
        _ -> Nothing
    expect c (x : r) | x == c = Just r
    expect _ _ = Nothing

-- | The alternatives of the answer in a prover output (one for most answers).
answerAlternatives :: String -> [[FTerm]]
answerAlternatives out =
  case [ l | l <- lines out, "SZS answers Tuple" `isInfixOf` l ] of
    (l : _) -> let rest = dropWhile isSpace (drop (length "SZS answers Tuple") (snd (breakOn "SZS answers Tuple" l)))
               in fromMaybe [] (parseTupleAlts rest)
    [] -> []

skip :: String -> String
skip = dropWhile isSpace

parseTerm :: String -> Maybe FTerm
parseTerm s = case term s of
  Just (t, r) | all isSpace r -> Just t
  _ -> Nothing

term :: String -> Maybe (FTerm, String)
term s0 = case skip s0 of
  ('\'' : r) -> let (n, r') = break (== '\'') r in Just (FApp n [], drop 1 r')
  ('-' : s@(d : _)) | isDigit d -> let (n, r) = span isDigit s in coefficient ('-' : n) r
  s@(c : _)
    | isUpper c || c == '_' -> let (n, r) = span identChar s in Just (FVar n, r)
    | isDigit c, (n, r) <- span isDigit s -> coefficient n r
    | isLower c || c == '$' -> do
        let (n, r) = span identChar s
        case skip r of
          ('(' : r') -> do
            (args, r'') <- argList (skip r')
            return (FApp n args, r'')
          _ -> return (FApp n [], r)
  _ -> Nothing
  where
    identChar c = isAlphaNum c || c == '_' || c == '$'
    -- Vampire prints a linear monomial c*t as  c(t), e.g. -1(X0) for -X0
    coefficient n r = case skip r of
      ('(' : r') -> do
        (t, r'') <- term (skip r')
        case skip r'' of
          (')' : r3) -> return (FApp "$product" [FApp n [], t], r3)
          _ -> Nothing
      _ -> return (FApp n [], r)
    argList s = do
      (t, r) <- term s
      case skip r of
        (',' : r') -> do (ts, r'') <- argList (skip r'); return (t : ts, r'')
        (')' : r') -> return ([t], r')
        _ -> Nothing

------------------------------------------------------------------------
-- Haskell values

-- | Render the counterexample as Haskell argument expressions.
--
-- Prover answers are FOL terms that may still contain function calls
-- (including auxiliary functions that have no Haskell counterpart), Vampire
-- definitions (sF1, ...) and unconstrained variables.  They are evaluated
-- with the problem's own equations, variables get a type-correct default,
-- and the resulting value is printed as Haskell.
counterexample :: Meta -> String -> String -> [Maybe FTerm] -> [(Name, String)]
counterexample meta problemSrc proverOut tms =
  [ (n, value ty arg) | ((n, ty), arg) <- zip (metaParams meta) (metaArgs meta) ]
  where
    rules = readRules problemSrc
    defs = vampireDefs proverOut
    answers = M.fromList [ (v, t) | (v, Just t) <- zip (metaVars meta) tms ]
    value ty arg =
      let t0 = substF answers arg
          t1 = normalize rules (expandDefs defs t0)
          vt1 = inferVars meta ty t1
          t2 = substF (M.fromList [ (v, d) | (v, vty) <- M.toList vt1, Just d <- [defaultTerm meta 4 vty] ]) t1
          t3 = normalize rules t2
          vt3 = inferVars meta ty t3
      in render meta vt3 0 (Just ty) t3

------------------------------------------------------------------------
-- Evaluation with the problem's equations

-- | An equation  f(args) = rhs, possibly with conditions  c1 = d1 & ..
-- (from --guards conditional): it applies when each ci evaluates to di.
data Rule = Rule [FTerm] FTerm [(FTerm, FTerm)]

-- | The equations of an hs2fol problem file (one per line).
readRules :: String -> M.Map String [Rule]
readRules src = M.fromListWith (flip (++))
  [ (h, [Rule args r cs]) | l <- lines src, "fof(" `isPrefixOf` l || "tff(" `isPrefixOf` l, ", axiom, " `isInfixOf` l
                          , Just (FApp h args, r, cs) <- [parseEq (snd (breakOn ", axiom, " l))] ]
  where
    parseEq x = do
      let body0 = drop (length ", axiom, ") x
          body1 = case body0 of
            ('!' : r) -> drop 1 (dropWhile (/= ':') r)
            _ -> body0
      case skip body1 of
        ('(' : rest) -> conditional rest
        _ -> do
          (lhs, r2) <- equation body1
          (rhs, _) <- term r2
          return (lhs, rhs, [])
    equation s0 = do
      (lhs, r1) <- term s0
      case skip r1 of
        ('=' : r) | take 1 r /= ">" -> Just (lhs, r)
        _ -> Nothing
    -- (c1 = d1 => l = r)   or   ((c1 = d1 & c2 = d2) => l = r)
    conditional s0 = do
      let (inner, s1) = case skip s0 of
            ('(' : r) -> (True, r)
            r -> (False, r)
      (cs, s2) <- conds (skip s1)
      s3 <- if inner then case skip s2 of (')' : r) -> Just r; _ -> Nothing else Just s2
      s4 <- case skip s3 of ('=' : '>' : r) -> Just r; _ -> Nothing
      (lhs, s5) <- equation (skip s4)
      (rhs, _) <- term (skip s5)
      return (lhs, rhs, cs)
    conds s0 = do
      (a, r1) <- equation s0
      (b, r2) <- term (skip r1)
      case skip r2 of
        ('&' : r) -> do (more, r') <- conds (skip r); return ((a, b) : more, r')
        r -> Just ([(a, b)], r)

substF :: M.Map String FTerm -> FTerm -> FTerm
substF s t = case t of
  FVar v -> M.findWithDefault t v s
  FApp f as -> FApp f (map (substF s) as)

-- | Innermost normalisation (bounded).
normalize :: M.Map String [Rule] -> FTerm -> FTerm
normalize rules t0 = fst (go t0 (200000 :: Int))
  where
    go t fuel | fuel <= 0 = (t, 0)
    go t@(FVar _) fuel = (t, fuel)
    go (FApp f as) fuel =
      let (as', fuel') = goList as fuel
          t' = FApp f as'
      in case [ substF s r | Rule ps r [] <- M.findWithDefault [] f rules, Just s <- [matchArgs ps as'] ] of
           (r : _) -> go r (fuel' - 1)
           [] -> (t', fuel')
    goList [] fuel = ([], fuel)
    goList (a : as) fuel = let (a', f1) = go a fuel
                               (as', f2) = goList as f1
                           in (a' : as', f2)
    matchArgs ps as | length ps == length as = foldM' M.empty (zip ps as)
                    | otherwise = Nothing
    foldM' s [] = Just s
    foldM' s ((p, a) : rest) = match1 s p a >>= \s' -> foldM' s' rest
    match1 s (FVar v) a = Just (M.insert v a s)
    match1 s (FApp c ps) (FApp c' as) | c == c' = matchArgs' s ps as
    match1 _ _ _ = Nothing
    matchArgs' s ps as | length ps == length as = foldM' s (zip ps as)
                       | otherwise = Nothing

-- | Definitions introduced by Vampire (sF1, sF2, ...) in its proof output.
vampireDefs :: String -> M.Map String ([String], FTerm)
vampireDefs out = M.fromList (mapMaybe parseDef entries)
  where
    entries = [ e | e <- splitOn "fof(" out, "introduced(definition" `isInfixOf` e ]
    parseDef e = do
      let formula = filter (not . (`elem` "\n")) (fst (breakOn "introduced(" e))
          afterRole = drop 1 (dropWhile (/= ',') (drop 1 (dropWhile (/= ',') formula)))
          noParen = dropWhile (\c -> c == '(' || isSpace c) afterRole
          (vars, body) = case noParen of
            ('!' : r) -> let (vs, r') = break (== ']') (drop 1 (dropWhile (/= '[') r))
                         in (map trim (splitOn "," vs), dropWhile (\c -> c == ':' || c == '(' || isSpace c) (drop 1 r'))
            _ -> ([], noParen)
      (lhs, r1) <- term body
      r2 <- case skip r1 of
        ('=' : r) -> Just r
        _ -> Nothing
      (rhs, _) <- term r2
      case lhs of
        FApp f args | "sF" `isPrefixOf` f || "sK" `isPrefixOf` f
                    , all isVarT args -> Just (f, ([ v | FVar v <- args ], rhs))
        _ -> Nothing
    isVarT (FVar _) = True
    isVarT _ = False

expandDefs :: M.Map String ([String], FTerm) -> FTerm -> FTerm
expandDefs defs = go (50 :: Int)
  where
    go 0 t = t
    go d t = case t of
      FVar _ -> t
      FApp f as -> let as' = map (go d) as in
        case M.lookup f defs of
          Just (vs, rhs) | length vs == length as' -> go (d - 1) (substF (M.fromList (zip vs as')) rhs)
          _ -> FApp f as'

splitOn :: String -> String -> [String]
splitOn sep str = case breakOn sep str of
  (a, []) -> [a]
  (a, rest) -> a : splitOn sep (drop (length sep) rest)

------------------------------------------------------------------------
-- Types of the variables in a witness term

inferVars :: Meta -> Type -> FTerm -> M.Map String Type
inferVars meta ty0 t0 = case runStateT (infer t0 >>= unifyT ty0) (M.empty, M.empty, 0 :: Int) of
  Nothing -> M.empty
  Just (_, (sub, vars, _)) -> M.map (resolve sub) vars
  where
    fresh = do
      (s, v, n) <- get
      put (s, v, n + 1)
      return (TVar ("?" ++ show n))
    resolve sub t = case t of
      TVar a | Just t' <- M.lookup a sub -> resolve sub t'
      TCon c ts -> TCon c (map (resolve sub) ts)
      TFun a b -> TFun (resolve sub a) (resolve sub b)
      _ -> t
    -- untyped provers may build ill-typed (never inspected) subterms:
    -- a failing constraint is simply ignored
    unifyT a b = do
      (s, v, n) <- get
      case unifyIn s a b of
        Just s' -> put (s', v, n)
        Nothing -> return ()
    unifyIn s a b = case (resolve s a, resolve s b) of
      (TVar x, TVar y) | x == y -> Just s
      (TVar x, t) -> bindV s x t
      (t, TVar x) -> bindV s x t
      (TFun a1 b1, TFun a2 b2) -> unifyIn s a1 a2 >>= \s' -> unifyIn s' b1 b2
      (TCon c1 ts1, TCon c2 ts2) | c1 == c2 && length ts1 == length ts2 ->
        foldl (\ms (x, y) -> ms >>= \s' -> unifyIn s' x y) (Just s) (zip ts1 ts2)
      _ -> Nothing
    bindV s x t | x `elem` tyVars t = Nothing
                | otherwise = Just (M.insert x t s)
    instantiate t = do
      let vs = tyVars t
      fs <- mapM (const fresh) vs
      return (substTy (M.fromList (zip vs fs)) t)
    -- type of a term: returns the type
    infer t = case t of
      FVar v -> do
        (_, vars, _) <- get
        case M.lookup v vars of
          Just ty -> return ty
          Nothing -> do
            a <- fresh
            modify (\(s, vs, n) -> (s, M.insert v a vs, n))
            return a
      FApp f as -> do
        argTys <- mapM infer as
        mft <- symType f
        case mft of
          Nothing -> fresh
          Just ft -> applyTo ft argTys
    applyTo ft [] = return ft
    applyTo ft (a : as) = do
      r <- fresh
      unifyT ft (TFun a r)
      applyTo r as
    conType c = case [ (d, ts) | d <- allData, (c', ts) <- dataCons d, c' == c ] of
      ((d, ts) : _) -> Just (foldr TFun (TCon (dataName d) (map TVar (dataParams d))) ts)
      [] -> Nothing
    allData = metaData meta ++ builtinData
    symType f = case lookup f (metaSyms meta) of
      Just (SICon c _) -> maybe (return Nothing) (fmap Just . instantiate) (conType c)
      Just (SIClosure c _ _ True) -> maybe (return Nothing) (fmap Just . instantiate) (conType c)
      Just (SIFun _ _) -> maybe (return Nothing) (fmap Just . instantiate) (lookup f (metaTypes meta))
      Just (SIClosure _ _ _ False) -> maybe (return Nothing) (fmap Just . instantiate) (lookup f (metaTypes meta))
      Just (SIFunCode t) -> return (Just (TFun (TCon "#code" []) t))
      Just SIApp -> Just <$> instantiate (TFun (TFun (TVar "a") (TVar "b")) (TFun (TVar "a") (TVar "b")))
      _ -> return Nothing

builtinData :: [DataDecl]
builtinData = [ DataDecl "[]" ["a"] [("[]", []), (":", [TVar "a", TCon "[]" [TVar "a"]])] [] ]
  ++ [ DataDecl (tupleName k) vs [(tupleName k, map TVar vs)] []
     | k <- [2 .. 7], let vs = [ "a" ++ show i | i <- [1 .. k] ] ]

-- | A FOL term for some value of the given type, built from the symbols
-- that occur in the problem.
defaultTerm :: Meta -> Int -> Type -> Maybe FTerm
defaultTerm _ 0 _ = Nothing
defaultTerm meta d ty = case ty of
  TFun _ _ -> Nothing
  TCon tc args -> case [ dd | dd <- metaData meta ++ builtinData, dataName dd == tc ] of
    (dd : _) ->
      let sub = M.fromList (zip (dataParams dd) args)
          rec' fs = any (mentions tc) fs
          order = [ x | x@(_, []) <- dataCons dd ] ++ [ x | x@(_, fs) <- dataCons dd, not (rec' fs) ] ++ dataCons dd
          try' (c, fs) = do
            sym <- symOf (\i -> case i of SICon c' _ -> c' == c; _ -> False)
            vs <- mapM (defaultTerm meta (d - 1) . substTy sub) fs
            return (FApp sym vs)
      in listToMaybe (mapMaybe try' order)
    [] -> Nothing
  _ -> Nothing
  where
    symOf p = listToMaybe [ s | (s, i) <- metaSyms meta, p i ]
    mentions c t = case t of
      TCon c' ts -> c == c' || any (mentions c) ts
      TFun a b -> mentions c a || mentions c b
      _ -> False

symInfo :: Meta -> String -> Maybe SymInfo
symInfo meta s = lookup s (metaSyms meta)

paren :: Bool -> String -> String
paren True s = "(" ++ s ++ ")"
paren False s = s

hsVar :: Name -> String
hsVar n | isOp n = "(" ++ n ++ ")"
        | otherwise = n
  where isOp = not . all (\c -> isAlphaNum c || c == '_' || c == '\'')

conFields :: Meta -> Name -> Maybe Type -> [Maybe Type]
conFields meta c mty = case [ (d, ts) | d <- builtinData ++ metaData meta, (c', ts) <- dataCons d, c' == c ] of
  ((d, ts) : _) -> case mty of
    Just (TCon dn args) | dn == dataName d && length args == length (dataParams d) ->
      map (Just . substTy (M.fromList (zip (dataParams d) args))) ts
    _ -> map (const Nothing) ts
  [] -> []

-- | Render a FOL term as a Haskell expression (precedence 0 = top, 1 = argument).
render :: Meta -> M.Map String Type -> Int -> Maybe Type -> FTerm -> String
render meta vt p mty tm = case tm of
  FVar v -> case M.lookup v vt of
    Just t | null (tyVars t) -> defaultVal meta p t
    _ -> maybe "undefined" (defaultVal meta p) mty
  -- A subterm that is still a (stuck) function call, or a constructor of the
  -- wrong type, was never inspected by the computation the prover found:
  -- any value of the right type will do.
  FApp s _ | Just t <- mty, null (tyVars t), not (isFunTy t), irrelevant s t -> defaultVal meta p t
  FApp s args -> case symInfo meta s of
    Just (SICon c _)
      | Just k <- natVal tm -> if natNum then show k else natCon k
      | c == ":" , Just (es, end) <- listSpine tm ->
          let elTy = case mty of Just (TCon "[]" [a]) -> Just a; _ -> Nothing
          in case end of
               Nothing -> "[" ++ intercalate ", " (map (render meta vt 0 elTy) es) ++ "]"
               Just rest -> paren (p > 0) (intercalate " : " (map (render meta vt 1 elTy) es ++ [render meta vt 1 mty rest]))
      | c == "[]" -> "[]"
      | isTupleName c -> "(" ++ intercalate ", " [ render meta vt 0 t a | (t, a) <- zip (conFields meta c mty ++ repeat Nothing) args ] ++ ")"
      | null args -> hsVar c
      | otherwise -> paren (p > 0) (unwords (hsVar c : [ render meta vt 1 t a | (t, a) <- zip (conFields meta c mty ++ repeat Nothing) args ]))
    Just (SIFun hs _) -> appStr (hsVar hs) args
    Just (SIClosure hs _ _ _) -> appStr (hsVar hs) args
    Just (SILam txt fvs)
      | null fvs -> "(" ++ txt ++ ")"
      | otherwise -> "(let { " ++ intercalate "; " [ v ++ " = " ++ render meta vt 0 Nothing a | (v, a) <- zip fvs args ]
                     ++ " } in " ++ txt ++ ")"
    Just (SIFunCode t) | [c] <- args -> renderCode p t c
    Just SIConst | [a] <- args -> paren (p > 0) ("const " ++ render meta vt 1 (case mty of Just (TFun _ b) -> Just b; _ -> Nothing) a)
    Just SIId -> "id"
    Just (SICase d) -> caseLam d args
    Just SIApp -> case args of
      [f, x] -> paren (p > 0) (render meta vt 0 Nothing f ++ " " ++ render meta vt 1 Nothing x)
      _ -> "undefined"
    _ -> "undefined"
  where
    isFunTy (TFun _ _) = True
    isFunTy _ = False
    irrelevant s t = case symInfo meta s of
      Just (SICon c _) -> case t of
        TCon d _ -> case [ dd | dd <- builtinData ++ metaData meta, dataName dd == d ] of
          (dd : _) -> c `notElem` map fst (dataCons dd)
          [] -> False
        _ -> False
      _ -> True
    natNum = True
    natCon k = if k == 0 then "Zero" else paren (p > 0) ("Suc " ++ natCon' (k - 1))
    natCon' k = if k == 0 then "Zero" else "(Suc " ++ natCon' (k - 1) ++ ")"
    natVal t = case t of
      FVar _ | mty == Just tNat -> Just 0
      FApp s [] | Just (SICon "Zero" 0) <- symInfo meta s -> Just (0 :: Integer)
      FApp s [a] | Just (SICon "Suc" 1) <- symInfo meta s -> (+ 1) <$> natVal' a
      _ -> Nothing
    natVal' t = case t of
      FVar _ -> Just 0
      _ -> natVal t
    listSpine t = case t of
      FVar _ -> Just ([], Nothing)
      FApp s [h, r] | Just (SICon ":" _) <- symInfo meta s -> do
        (es, end) <- listSpine r <|> Just ([], Just r)
        return (h : es, end)
      FApp s [] | Just (SICon "[]" _) <- symInfo meta s -> Just ([], Nothing)
      _ -> Nothing
    a <|> b = maybe b Just a
    appStr f [] = f
    appStr f as = paren (p > 0) (unwords (f : map (render meta vt 1 Nothing) as))
    -- a value of type t that is stored inside a code (functions are codes)
    renderVal q t v = case t of
      TFun _ _ -> renderCode q t v
      _ -> render meta vt q (Just t) v
    -- the function of type t coded by c
    renderCode q t c = case (t, c) of
      (TFun _ b, FApp s as) -> case (symInfo meta s, as) of
        (Just SICodeConst, [v]) -> paren (q > 0) ("const " ++ renderVal 1 b v)
        (Just SICodeId, []) -> "id"
        (Just (SICodeCon k), []) -> hsVar k
        (Just (SICodeCase d), bs) -> caseLam' t d bs
        _ -> paren (q > 0) ("const " ++ defaultVal meta 1 b)
      (TFun _ b, _) -> paren (q > 0) ("const " ++ defaultVal meta 1 b)
      _ -> "undefined"
    caseLam' t d bs =
      let (dom, cod) = case t of
            TFun a b -> (a, b)
            _ -> (TVar "?", TVar "?")
          cons = case [ dd | dd <- builtinData ++ metaData meta, dataName dd == d ] of
            (dd : _) -> dataCons dd
            [] -> []
          branch (c, ts) b =
            let vs = [ "v" ++ show i | i <- [1 .. length ts] ]
                ftys = [ fromMaybe (TVar "?") ft | ft <- conFields meta c (Just dom) ]
                pat | isTupleName c = "(" ++ intercalate ", " vs ++ ")"
                    | c == ":" = "(" ++ intercalate " : " vs ++ ")"
                    | otherwise = unwords (hsVar c : vs)
                constArg = case b of
                  FApp s' [v] | Just SICodeConst <- symInfo meta s' -> Just v
                  _ -> Nothing
                body | null vs = renderVal 0 cod b
                     | [_] <- vs, Just v <- constArg = renderVal 0 cod v
                     | otherwise = unwords (renderCode 1 (foldr TFun cod ftys) b : vs)
            in pat ++ " -> " ++ body
      in "(\\hs2fol_x -> case hs2fol_x of { " ++ intercalate "; " (zipWith branch cons bs) ++ " })"
    caseLam d bs =
      let cons = case [ dd | dd <- metaData meta, dataName dd == d ] of
            (dd : _) -> dataCons dd
            [] -> case d of
              "[]" -> [("[]", []), (":", [TVar "a", TVar "a"])]
              _ -> []
          (dom, cod) = case mty of
            Just (TFun a b) -> (Just a, Just b)
            _ -> (Nothing, Nothing)
          fieldTys c = conFields meta c dom
          branch (c, ts) b =
            let vs = [ "v" ++ show i | i <- [1 .. length ts] ]
                bty = fmap (\r -> foldr TFun r [ fromMaybe (TVar "?") t | t <- fieldTys c ]) cod
                pat | isTupleName c = "(" ++ intercalate ", " vs ++ ")"
                    | c == ":" = "(" ++ intercalate " : " vs ++ ")"
                    | otherwise = unwords (hsVar c : vs)
                body | null vs = render meta vt 0 bty b
                     | otherwise = unwords (render meta vt 1 bty b : vs)
            in pat ++ " -> " ++ body
      in "(\\hs2fol_x -> case hs2fol_x of { " ++ intercalate "; " (zipWith branch cons bs) ++ " })"

-- | Some value of a type (used when the prover leaves a variable unconstrained).
defaultVal :: Meta -> Int -> Type -> String
defaultVal meta p ty = go (4 :: Int) p ty
  where
    go 0 _ _ = "undefined"
    go d q t = case t of
      TCon "Nat" [] | libNat -> "0"     -- lib/Nat.hs (Zero, Suc; Num instance)
      TCon "Int" [] -> "0"
      TCon "[]" _ -> "[]"
      TCon c ts | isTupleName c -> "(" ++ intercalate ", " (map (go (d - 1) 0) ts) ++ ")"
      TCon c ts -> case [ dd | dd <- metaData meta, dataName dd == c ] of
        (dd : _) ->
          let s = M.fromList (zip (dataParams dd) ts)
              nonRec = [ (k, fs) | (k, fs) <- dataCons dd, not (any (mentions c) fs) ]
              pick = case [ x | x@(_, []) <- dataCons dd ] ++ nonRec ++ dataCons dd of
                (x : _) -> Just x
                [] -> Nothing
          in case pick of
               Just (k, []) -> hsVar k
               Just (k, fs) -> paren (q > 0) (unwords (hsVar k : map (go (d - 1) 1 . substTy s) fs))
               Nothing -> "undefined"
        [] -> "undefined"
      TFun _ b -> paren (q > 0) ("const " ++ go (d - 1) 1 b)
      TVar _ -> "undefined"
    mentions c t = case t of
      TCon c' ts -> c == c' || any (mentions c) ts
      TFun a b -> mentions c a || mentions c b
      _ -> False
    libNat = or [ "Zero" `elem` map fst (dataCons dd) | dd <- metaData meta, dataName dd == "Nat" ]

------------------------------------------------------------------------
-- Verification in GHC

data Verdict = Verified | Exception String | Discarded | NotCounterexample | VerifyError String
  deriving (Show, Eq)

-- | Evaluate the property on the counterexample with GHC (via QuickCheck's
-- 'once', so both Bool and Property work).  A counterexample is verified
-- when the property evaluates to False (no exception, antecedent true).
verify :: Meta -> [(Name, String)] -> IO Verdict
verify meta args = do
  v <- verifyWith False meta args
  case v of
    -- a polymorphic property whose type variables only occur under
    -- undefined: annotate the arguments with the (defaulted) types used
    -- in the translation
    VerifyError e | "Ambiguous type variable" `isInfixOf` e -> verifyWith True meta args
    _ -> return v

verifyWith :: Bool -> Meta -> [(Name, String)] -> IO Verdict
verifyWith annotate meta args = do
  src <- readFile (metaSource meta)
  tmp <- getTemporaryDirectory
  pid <- getProcessID
  let dir = tmp </> ("hs2fol-verify-" ++ metaProp meta ++ "-" ++ show pid)
      imports = importLines src
      ann x = case lookup x (metaParams meta) of
        Just t | annotate -> " :: " ++ showType t
        _ -> ""
      expr = unwords (metaProp meta : [ "(" ++ a ++ ann x ++ ")" | (x, a) <- args ])
      prog = unlines $
        [ "{-# LANGUAGE ScopedTypeVariables #-}"
        , "module Main (main) where" ]
        ++ imports ++
        [ "import " ++ metaModule meta
        , "import qualified Test.QuickCheck as HS2FOL_QC"
        , "import qualified Prelude as HS2FOL_P" ]
        -- a module with an explicit Prelude import list (TIP's
        -- Definitions.hs): the harness is qualified, and the printed
        -- counterexample may use undefined and const
        -- (any import of Prelude, even the qualified one above, turns off the
        -- implicit  import Prelude, so it is restored when the module has none)
        ++ [ if any (\l -> take 2 (words l) == ["import", "Prelude"]) imports
               then "import Prelude (undefined, const)" else "import Prelude" ] ++
        [ "main :: HS2FOL_P.IO ()"
        , "main = do"
        , "  r <- HS2FOL_QC.quickCheckWithResult HS2FOL_QC.stdArgs { HS2FOL_QC.chatty = HS2FOL_P.False, HS2FOL_QC.maxSuccess = 1 }"
        , "         (HS2FOL_QC.once (" ++ expr ++ "))"
        , "  HS2FOL_P.putStrLn HS2FOL_P.$ case r of"
        , "    HS2FOL_QC.Failure { HS2FOL_QC.theException = HS2FOL_P.Nothing } -> \"VERIFIED\""
        , "    HS2FOL_QC.Failure { HS2FOL_QC.reason = rs } -> \"EXCEPTION \" HS2FOL_P.++ rs"
        , "    HS2FOL_QC.GaveUp {} -> \"DISCARDED\""
        , "    HS2FOL_QC.Success {} -> \"PASSED\""
        , "    _ -> \"UNKNOWN\""
        ]
  createDirectoryIfMissing True dir
  writeFile (dir </> "Main.hs") prog
  -- a module whose file name differs from its name (TIP's Queue1.hs is
  -- module Queue) is found under its module name in the scratch directory
  let modFile = dir </> map (\c -> if c == '.' then '/' else c) (metaModule meta) ++ ".hs"
      renamed = takeBaseName (metaSource meta) /= reverse (takeWhile (/= '.') (reverse (metaModule meta)))
  when renamed $ do
    createDirectoryIfMissing True (takeDirectory modFile)
    writeFile modFile src
  r <- timeout (120 * 1000000) $ try (readProcessWithExitCode "runghc"
          ([ "-i" ++ dir | renamed ] ++ [ "-i" ++ takeDirectory (metaSource meta), "-v0", dir </> "Main.hs" ]) "")
  return $ case r of
    Nothing -> VerifyError "timeout"
    Just (Left e) -> VerifyError (show (e :: SomeException))
    Just (Right (ExitSuccess, out, _))
      | "VERIFIED" `isInfixOf` out -> Verified
      | "DISCARDED" `isInfixOf` out -> Discarded
      | "PASSED" `isInfixOf` out -> NotCounterexample
      | "EXCEPTION" `isInfixOf` out -> Exception (trim (drop 9 (dropWhile (/= 'E') out)))
      | otherwise -> VerifyError out
    Just (Right (_, out, err)) -> VerifyError (out ++ err)
  where
    _ = evaluate

-- | Import declarations of the source module (with continuation lines).
importLines :: String -> [String]
importLines src = go (lines src)
  where
    go (l : ls)
      | "import " `isPrefixOf` l =
          let (cont, rest) = span (\x -> not (null x) && isSpace (head x)) ls
          in (l : cont) ++ go rest
      | otherwise = go ls
    go [] = []
