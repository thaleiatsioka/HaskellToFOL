{-# LANGUAGE LambdaCase, NondecreasingIndentation #-}
-- | Demand-driven reconstruction of counterexamples.
--
-- A prover answer is a tuple of FOL terms.  In the untyped encoding these
-- terms need not be well typed: e.g. for  f :: Nat -> [Nat]  a prover may
-- answer with the closure  (1 :)  and pass a list as the Nat argument.
-- Instead of translating the answer literally, we
--
--   1. evaluate the property lazily on the answer, with the problem's own
--      equations (an orthogonal rewrite system, so this is the computation
--      the prover found), recording which parts of the arguments are
--      inspected (forced to a constructor);
--   2. read every argument back at its Haskell type: an uninspected part
--      becomes bottom (undefined); an inspected part keeps its constructor,
--      which must belong to the expected type, otherwise the answer is
--      reported as ill typed;
--   3. read every function-typed argument back from its *observed
--      behaviour* (the calls made to it and the inspected part of each
--      result), as a table  \x -> case x of { p1 -> r1; ...; _ -> undefined }.
--      Results are copied as values, so a function never needs to be the
--      (possibly ill-typed) closure the prover chose.
--
-- By laziness the property evaluates to False on the partial values, and by
-- monotonicity also on any total values obtained by replacing bottoms.
module HS2FOL.Repair
  ( repair
  , HVal(..)
  , Repaired(..)
  , showPartial
  , showTotal
  ) where

import Control.Monad
import System.Environment (lookupEnv)
import System.IO (hPutStrLn, stderr)
import Data.IORef
import Data.List (intercalate, nub, isPrefixOf)
import Data.Char (toLower)
import qualified Data.Map as M

import HS2FOL.Syntax
import HS2FOL.Meta
import HS2FOL.IntAxioms (intOfHCon)
import HS2FOL.Back (Rule(..), readRules, vampireDefs, expandDefs, substF, builtinData,
                    symInfo, paren, hsVar, defaultVal)

------------------------------------------------------------------------
-- Graph of lazily evaluated terms

data Cell
  = CApp String [Node]          -- ^ symbol applied to nodes (a value if no rule applies)
  | CInd Node                   -- ^ evaluated: indirection to the result
  | CFun Int Type Node          -- ^ a function-typed argument (observed), with its closure
  | CCopy Node                  -- ^ value copied from a function result (not yet evaluated)
  | CWrap Type Node             -- ^ an argument value of a type that contains function types:
                                --   when evaluated, its function-typed fields are observed

data Node = Node { nId :: Int, nCell :: IORef Cell, nDemanded :: IORef Bool }

data St = St
  { stCount :: IORef Int
  , stFuel  :: IORef Int
  , stObs   :: IORef (M.Map Int [(Node, Node)])   -- ^ function id -> (argument, result) in call order
  , stFunTy :: IORef (M.Map Int Type)
  , stRules :: M.Map String [Rule]
  , stMeta  :: Meta
  }

newNode :: St -> Cell -> IO Node
newNode st c = do
  i <- atomicModifyIORef' (stCount st) (\n -> (n + 1, n))
  Node i <$> newIORef c <*> newIORef False

deref :: Node -> IO Node
deref n = do
  c <- readIORef (nCell n)
  case c of
    CInd m -> deref m
    _ -> return n

build :: St -> M.Map String Node -> FTerm -> IO Node
build st env t = case t of
  FVar v -> maybe (newNode st (CApp ("$var:" ++ v) [])) return (M.lookup v env)
  FApp f as -> mapM (build st env) as >>= newNode st . CApp f

data Stuck = Stuck String deriving Show

-- | Evaluate to weak head normal form.  In marked mode every node reached
-- is recorded as demanded (inspected by the property); unmarked mode is used
-- inside the functions of function arguments.
whnf :: St -> Bool -> Node -> IO (Either Stuck Node)
whnf st marked n0 = do
  n <- deref n0
  when marked $ writeIORef (nDemanded n) True
  fuel <- atomicModifyIORef' (stFuel st) (\f -> (f - 1, f))
  if fuel <= 0 then return (Left (Stuck "evaluation did not terminate")) else do
  cell <- readIORef (nCell n)
  case cell of
    CInd m -> whnf st marked m
    CFun {} -> return (Right n)
    CWrap ty src -> do
      r <- whnf st marked src
      case r of
        Left e -> return (Left e)
        Right v -> do
          c <- readIORef (nCell v)
          case (c, ty) of
            (CApp h cs, TCon d targs)
              | Just (SICon hc _) <- symInfo (stMeta st) h
              , (dd : _) <- [ x | x <- builtinData ++ metaData (stMeta st), dataName x == d ]
              , Just fts <- lookup hc (dataCons dd)
              , length fts == length cs -> do
                  let sub = M.fromList (zip (dataParams dd) targs)
                  cs' <- zipWithM (\ft x -> wrapNode st (substTy sub ft) x) fts cs
                  writeIORef (nCell n) (CApp h cs')
                  return (Right n)
            _ -> do
              writeIORef (nCell n) (CInd v)
              return (Right v)
    CCopy src -> do
      r <- whnf st False src
      case r of
        Left e -> return (Left e)
        Right v -> do
          CApp h cs <- readIORef (nCell v) >>= \c -> case c of
            CApp {} -> return c
            _ -> return (CApp "$fun" [v])
          cs' <- mapM (\c -> newNode st (CCopy c)) cs
          writeIORef (nCell n) (CApp h cs')
          return (Right n)
    CApp "app" [fn, arg] -> do
      rf <- whnf st marked fn
      case rf of
        Left e -> return (Left e)
        Right fv -> readIORef (nCell fv) >>= \c -> case c of
          CFun k ty clo | marked -> do
            -- an observed call of a function argument
            res <- newNode st (CApp "app" [clo, arg])
            out <- case ty of
              TFun _ b@(TFun _ _) -> newFun st b res
              _ -> newNode st (CCopy res)
            modifyIORef' (stObs st) (M.insertWith (flip (++)) k [(arg, out)])
            writeIORef (nCell n) (CInd out)
            whnf st marked out
          CFun _ _ clo -> do
            res <- newNode st (CApp "app" [clo, arg])
            writeIORef (nCell n) (CInd res)
            whnf st marked res
          _ -> reduce n "app" [fn, arg]
    CApp f as -> reduce n f as
  where
    reduce n f as = case M.lookup f (stRules st) of
      Nothing -> builtin n as            -- constructor / closure / built-in Int / stuck
      Just rules -> tryRules n as rules
    -- Int primitives (interpreted by Vampire's arithmetic with --int-builtin)
    builtin n as = do
      CApp f _ <- readIORef (nCell n) >>= \c -> case c of
        CApp {} -> return c
        _ -> return (CApp "?" [])
      case (primName (stMeta st) f, as) of
        (Just op, [a, b]) | op `elem` ["primPlusInt", "primMinusInt", "primTimesInt", "primDivInt", "primModInt"] -> do
          ra <- intOf a
          rb <- intOf b
          case (ra, rb) of
            (Right x, Right y)
              | op `elem` ["primDivInt", "primModInt"] && y == 0 -> return (Left (Stuck "division by zero"))
              | otherwise -> do
                  let r = case op of
                        "primPlusInt" -> x + y
                        "primMinusInt" -> x - y
                        "primTimesInt" -> x * y
                        "primDivInt" -> x `div` y
                        _ -> x `mod` y
                  setInt n r
            (Left e, _) -> return (Left e)
            (_, Left e) -> return (Left e)
        (Just "primNegateInt", [a]) -> do
          ra <- intOf a
          either (return . Left) (setInt n . negate) ra
        (Just op, [a, b]) | op `elem` ["primEqInt", "primLtInt", "primLeInt", "==", "/="] -> do
          ra <- intOf a
          case ra of
            Left e | op `elem` ["==", "/="] -> return (Right n)   -- not an Int: stuck
                   | otherwise -> return (Left e)
            Right x -> do
              rb <- intOf b
              case rb of
                Left e -> return (Left e)
                Right y -> setBool n (case op of
                  "primLtInt" -> x < y
                  "primLeInt" -> x <= y
                  "/=" -> x /= y
                  _ -> x == y)
        _ -> return (Right n)
    intOf a = do
      r <- whnf st marked a
      case r of
        Left e -> return (Left e)
        Right v -> readIORef (nCell v) >>= \c -> case c of
          CApp i [x] | Just SIInt <- symInfo (stMeta st) i -> do
            when marked $ markAll x
            Right <$> numeral x
          _ -> return (Left (Stuck "an Int operation is applied to a value that is not an Int"))
    markAll x = do
      m <- deref x
      writeIORef (nDemanded m) True
      readIORef (nCell m) >>= \c -> case c of
        CApp _ cs -> mapM_ markAll cs
        _ -> return ()
    setInt n r = do
      i <- intSym
      v <- build st M.empty (FApp i [FApp (show r) []])
      writeIORef (nCell n) (CInd v)
      whnf st marked v
    setBool n b = do
      let want = if b then "True" else "False"
          s = head ([ x | (x, SICon c _) <- metaSyms (stMeta st), c == want ] ++ [map toLower want])
      v <- newNode st (CApp s [])
      writeIORef (nCell n) (CInd v)
      whnf st marked v
    intSym = return (head ([ x | (x, SIInt) <- metaSyms (stMeta st) ] ++ ["int"]))

    tryRules n as [] = builtin n as       -- no equation applies: built-in Int, or stuck
    tryRules n as (Rule ps rhs cs : rest) = do
      m <- matchAll (zip ps as) M.empty
      m' <- case m of
        Right (Just env) -> checkConds cs env
        other -> return other
      case m' of
        Left e -> return (Left e)
        Right Nothing -> tryRules n as rest
        Right (Just env) -> do
          r <- build st env rhs
          writeIORef (nCell n) (CInd r)
          whnf st marked r
    -- conditions of a conditional equation, in order (as Haskell's guards)
    checkConds [] env = return (Right (Just env))
    checkConds ((c, d) : more) env = do
      cn <- build st env c
      r <- match1 d cn env
      case r of
        Right (Just env') -> checkConds more env'
        other -> return other
    matchAll [] env = return (Right (Just env))
    matchAll ((p, a) : rest) env = do
      r <- match1 p a env
      case r of
        Right (Just env') -> matchAll rest env'
        other -> return other
    match1 (FVar v) a env = return (Right (Just (M.insert v a env)))
    match1 (FApp c ps) a env = do
      r <- whnf st marked a
      case r of
        Left e -> return (Left e)
        Right v -> readIORef (nCell v) >>= \cell -> case cell of
          CApp h cs | h == c && length cs == length ps -> matchAll (zip ps cs) env
          _ -> return (Right Nothing)

-- | The Haskell name of a primitive or of (polymorphic) equality.
primName :: Meta -> String -> Maybe String
primName meta f = case symInfo meta f of
  Just (SIFun h _) | "prim" `isPrefixOf` h || h `elem` ["==", "/="] -> Just h
  _ -> Nothing

-- | The value of an integer term: a numeral, or Vampire arithmetic on
-- numerals ($sum, $difference, $product, $uminus); a free variable is 0.
numeral :: Node -> IO Integer
numeral x0 = do
  x <- deref x0
  readIORef (nCell x) >>= \c -> case c of
    CApp t [] | [(k, "")] <- reads t -> return k
    CApp "$sum" [a, b] -> (+) <$> numeral a <*> numeral b
    CApp "$difference" [a, b] -> (-) <$> numeral a <*> numeral b
    CApp "$product" [a, b] -> (*) <$> numeral a <*> numeral b
    CApp "$uminus" [a] -> negate <$> numeral a
    _ -> return 0

newFun :: St -> Type -> Node -> IO Node
newFun st ty clo = do
  k <- atomicModifyIORef' (stCount st) (\n -> (n + 1, n))
  modifyIORef' (stFunTy st) (M.insert k ty)
  newNode st (CFun k ty clo)

------------------------------------------------------------------------
-- Haskell values read back from the graph

data HVal
  = HBot Type                          -- ^ never inspected: any value
  | HCon Name Type [HVal]              -- ^ constructor at a type
  | HFun Type [(HVal, HVal)]           -- ^ table: argument pattern -> result; else bottom
  | HConst Type HVal                   -- ^ \_ -> result (only one distinct result)
  | HInt Integer                       -- ^ an Int
  deriving (Eq, Show)

data Repaired
  = Repaired [(Name, HVal)]
  | IllTyped String
  deriving Show

-- | Evaluate the property on the answer and read the arguments back.
repair :: Meta -> String -> String -> [Maybe FTerm] -> IO Repaired
repair meta problemSrc proverOut tms = do
  st <- St <$> newIORef 0 <*> newIORef 2000000 <*> newIORef M.empty <*> newIORef M.empty
           <*> pure (readRules problemSrc) <*> pure meta
  let defs = vampireDefs proverOut
      answers = M.fromList [ (v, t) | (v, Just t) <- zip (metaVars meta) tms ]
      tys = map snd (metaParams meta)
  args <- forM (zip tys (metaArgs meta)) $ \(ty, a) ->
    wrapArg meta st ty (expandDefs defs (substF answers a))
  propSym <- case [ s | (s, SIFun h _) <- metaSyms meta, h == metaProp meta ] of
    (s : _) -> return s
    [] -> return (metaProp meta)
  root <- newNode st (CApp propSym args)
  r <- whnf st True root
  dbg <- lookupEnv "HS2FOL_STEPS"
  when (dbg /= Nothing) $ do
    f <- readIORef (stFuel st)
    hPutStrLn stderr ("HS2FOL-STEPS: " ++ show (2000000 - f))
  case r of
    Left (Stuck e) -> return (IllTyped e)
    Right v -> do
      CApp h _ <- readIORef (nCell v) >>= \c -> case c of
        CApp {} -> return c
        _ -> return (CApp "?" [])
      case symInfo meta h of
        Just (SICon "False" _) -> do
          ok <- forceDispatch meta st
          case ok of
            Left e -> return (IllTyped e)
            Right () -> do
              vals <- mapM (\(n, ty) -> readBack meta st ty n) (zip args tys)
              return $ case sequence vals of
                Left e -> IllTyped e
                Right hv -> Repaired (zip (map fst (metaParams meta)) hv)
        _ -> return (IllTyped ("the answer does not evaluate the property to False (it evaluates to "
                               ++ showHead meta h ++ ")"))
  where
    showHead m h = case symInfo m h of
      Just (SICon c _) -> c
      _ -> "the stuck expression " ++ h ++ "(...)"

-- | Wrap the function-typed positions of an answer term (also inside data,
-- e.g. a list of functions) so that their calls are observed.
wrapArg :: Meta -> St -> Type -> FTerm -> IO Node
wrapArg _ st ty t = build st M.empty t >>= wrapNode st ty

-- | Observe the function-typed positions of a value of the given type
-- (directly, or lazily inside data such as a list of functions).
wrapNode :: St -> Type -> Node -> IO Node
wrapNode st ty n
  | TFun _ _ <- ty = newFun st ty n
  | hasFun ty = newNode st (CWrap ty n)
  | otherwise = return n
  where
    hasFun t = case t of
      TFun _ _ -> True
      TCon _ ts -> any hasFun ts
      _ -> False

-- | When a function argument is called with several arguments that lead to
-- different results, the reconstructed table must inspect its argument:
-- force those arguments completely (in marked mode, since the repaired
-- program will inspect them).  Repeat until no new calls appear.
forceDispatch :: Meta -> St -> IO (Either String ())
forceDispatch meta st = go (0 :: Int)
  where
    go i | i > 20 = return (Right ())
    go i = do
      obs <- readIORef (stObs st)
      tys <- readIORef (stFunTy st)
      results <- forM (M.toList obs) $ \(k, calls) ->
        if length calls < 2 then return [] else do
          let TFun _ b = M.findWithDefault (TFun tNat tNat) k tys
          rs <- mapM (readBack meta st b . snd) calls
          if length (nub [ x | Right x <- rs ]) <= 1 && all isRight' rs
            then return []                      -- same result for every call: \_ -> r
            else mapM (deepForce st . fst) calls
      case [ e | Left e <- concat results ] of
        (e : _) -> return (Left e)
        [] -> do
          after <- readIORef (stObs st)
          if sum (map length (M.elems after)) == sum (map length (M.elems obs))
            then return (Right ())
            else go (i + 1)
    isRight' (Right _) = True
    isRight' _ = False

deepForce :: St -> Node -> IO (Either String ())
deepForce st n = do
  r <- whnf st True n
  case r of
    Left (Stuck e) -> return (Left e)
    Right v -> readIORef (nCell v) >>= \c -> case c of
      CApp _ cs -> do
        rs <- mapM (deepForce st) cs
        return (sequence_ rs)
      _ -> return (Right ())

-- | Read a node back at a Haskell type.
readBack :: Meta -> St -> Type -> Node -> IO (Either String HVal)
readBack meta st ty n0 = do
  n <- deref n0
  dem <- readIORef (nDemanded n)
  cell <- readIORef (nCell n)
  case cell of
    CFun k fty _ -> do
      calls <- M.findWithDefault [] k <$> readIORef (stObs st)
      if null calls then return (Right (HBot fty)) else do
        let TFun a b = fty
        rs <- forM calls $ \(arg, out) -> do
          ro <- readBack meta st b out
          ra <- readBack meta st a arg
          return ((,) <$> ra <*> ro)
        case sequence rs of
          Left e -> return (Left e)
          Right pairs -> do
            let results = nub (map snd pairs)
            return . Right $ case results of
              [r] -> HConst fty r
              _ -> HFun fty (nubBy' pairs)
    _ | not dem -> return (Right (HBot ty))
    CApp h [x] | Just SIInt <- symInfo meta h -> case ty of
      TCon "Int" [] -> Right . HInt <$> numeral x
      _ -> return (Left ("a value of type Int is used where a value of type " ++ showType ty ++ " is expected"))
    CApp h cs -> case symInfo meta h of
      Just (SICon c _) -> case conTypes c of
        Nothing -> return (Left ("unknown constructor " ++ c))
        Just (d, params, fts)
          | TCon d' targs <- ty, d' == d, length targs == length params -> do
              let sub = M.fromList (zip params targs)
              vs <- zipWithM (\ft x -> readBack meta st (substTy sub ft) x) fts cs
              return (HCon c ty <$> sequence vs)
          | otherwise ->
              return (Left ("a value " ++ c ++ "(...) of type " ++ d ++ " is used where a value of type "
                     ++ showType ty ++ " is expected"))
      _ | ty `isFun` () ->
            return (Left ("a function value of the wrong kind (" ++ h ++ ") is used at type " ++ showType ty))
        | otherwise ->
            return (Left ("the property inspects a value that the answer does not determine: "
                   ++ showStuck h ++ " at type " ++ showType ty))
    CCopy _ -> return (Right (HBot ty))
    CInd m -> readBack meta st ty m
  where
    conTypes c = case [ (dataName d, dataParams d, ts) | d <- builtinData ++ metaData meta, (c', ts) <- dataCons d, c' == c ] of
      (x : _) -> Just x
      [] -> Nothing
    isFun (TFun _ _) () = True
    isFun _ () = False
    showStuck h | take 5 h == "$var:" = "the unconstrained answer variable " ++ drop 5 h
                | otherwise = h ++ "(...)"
    nubBy' ps = foldr (\p acc -> if fst p `elem` map fst acc then acc else p : acc) [] (reverse ps)

------------------------------------------------------------------------
-- Printing

-- | With bottoms printed as  undefined  (the counterexample proper).
showPartial :: Meta -> HVal -> String
showPartial meta = pv meta False 0

-- | With bottoms replaced by default values of their types (by
-- monotonicity also a counterexample).
showTotal :: Meta -> HVal -> String
showTotal meta = pv meta True 0

pv :: Meta -> Bool -> Int -> HVal -> String
pv meta total p v = case v of
  HBot ty | total -> defaultVal meta p ty
          | otherwise -> "undefined"
  HInt k | k < 0 -> paren (p > 0) (show k)
         | otherwise -> show k
  HCon c _ [x] | Just k <- intOfHCon c (inatOf x) -> if k < 0 then paren (p > 0) (show k) else show k
  HCon "Zero" _ [] -> "0"
  HCon "Suc" _ [x] | Just k <- natOf x -> show (k + 1)
                   | otherwise -> paren (p > 0) ("Suc " ++ pv meta total 1 x)
  HCon "[]" _ [] -> "[]"
  HCon ":" _ _ | Just xs <- listOf v -> "[" ++ intercalate ", " (map (pv meta total 0) xs) ++ "]"
  HCon ":" _ [x, xs] -> paren (p > 0) (pv meta total 1 x ++ " : " ++ pv meta total 0 xs)
  HCon c _ xs | isTupleName c -> "(" ++ intercalate ", " (map (pv meta total 0) xs) ++ ")"
  HCon c _ [] -> hsVar c
  HCon c _ xs -> paren (p > 0) (unwords (hsVar c : map (pv meta total 1) xs))
  HConst (TFun _ b) r -> paren (p > 0) ("\\_ -> " ++ pv meta total 0 (withTy b r))
  HConst _ r -> paren (p > 0) ("\\_ -> " ++ pv meta total 0 r)
  HFun (TFun _ b) tbl ->
    paren (p > 0) ("\\hs2fol_x -> case hs2fol_x of { "
      ++ intercalate "; " ([ pat a ++ " -> " ++ pv meta total 0 r | (a, r) <- tbl ]
                           ++ [ "_ -> " ++ pv meta total 0 (HBot b) ]) ++ " }")
  HFun _ _ -> "undefined"
  where
    natOf (HCon "Zero" _ []) = Just (0 :: Integer)
    natOf (HCon "Suc" _ [x]) = (+ 1) <$> natOf x
    natOf (HBot _) | total = Just 0
    natOf _ = Nothing
    -- --int-axioms: a strict Int has no partial values, so an uninspected
    -- part of its unary magnitude is 0
    inatOf (HCon "IZero" _ []) = Just (0 :: Integer)
    inatOf (HCon "ISuc" _ [x]) = (+ 1) <$> inatOf x
    inatOf (HBot _) = Just 0
    inatOf _ = Nothing
    listOf (HCon "[]" _ []) = Just []
    listOf (HCon ":" _ [x, xs]) = (x :) <$> listOf xs
    listOf (HBot _) | total = Just []
    listOf _ = Nothing
    withTy _ r = r
    -- patterns: constructor syntax; never-inspected parts become _
    pat a = case a of
      HBot _ -> "_"
      HCon c _ [x] | Just k <- intOfHCon c (inatOf x) -> if k < 0 then "(" ++ show k ++ ")" else show k
      HCon "Zero" _ [] -> "Zero"
      HCon "Suc" _ [x] -> "(Suc " ++ pat x ++ ")"
      HCon "[]" _ [] -> "[]"
      HCon ":" _ [x, xs] -> "(" ++ pat x ++ " : " ++ pat xs ++ ")"
      HCon c _ xs | isTupleName c -> "(" ++ intercalate ", " (map pat xs) ++ ")"
      HCon c _ [] -> hsVar c
      HCon c _ xs -> "(" ++ unwords (hsVar c : map pat xs) ++ ")"
      HInt k -> if k < 0 then "(" ++ show k ++ ")" else show k
      _ -> "_"
