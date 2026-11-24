{-# OPTIONS_GHC -Wno-orphans #-}
-- | QuickCheck baselines for the Isabelle benchmarks.
--
-- For every property there are two ways of testing it:
--
--   basic   type-directed generators only, as a programmer who is not a
--           QuickCheck expert would write them: Nat from a random Int,
--           QuickCheck's own instances for lists / Maybe / functions
--           (Fun), and the obvious recursive generator for trees.
--
--   custom  generators engineered for the property: small value domains,
--           preconditions (==> antecedents) satisfied by construction,
--           and the structural constraints the property needs.  They do
--           not hard-code a counterexample.
--
-- usage:  QC <runs> <maxSuccess> [prop ...]
-- prints one JSON object per (property, generator) on stdout.
module Main (main) where

import Prelude hiding (length, take, drop, (!!), replicate, splitAt)
import qualified Prelude as P
import Control.Exception (evaluate)
import Control.Monad
import Data.List (nub, intercalate, sortBy)
import Data.Ord (comparing, Down(..))
import System.Environment (getArgs)
import System.IO
import System.Timeout (timeout)
import Test.QuickCheck
import Test.QuickCheck.Random (mkQCGen)

import Nat
import Isabelle

------------------------------------------------------------------------
-- basic generators (type-directed)

instance Arbitrary Nat where
  arbitrary = toNat . toInteger . abs <$> (arbitrary :: Gen Int)
  shrink n = map (toNat . toInteger) (shrink (fromIntegral (fromNat n) :: Int))

instance CoArbitrary Nat where
  coarbitrary n = coarbitrary (fromNat n)

instance Function Nat where
  function = functionMap fromNat (toNat . max 0)

instance Arbitrary Tree where
  arbitrary = sized gen
    where gen 0 = oneof [pure Twig, Leaf <$> arbitrary]
          gen n = oneof [pure Twig, Leaf <$> arbitrary, Branch <$> gen (n `div` 2) <*> gen (n `div` 2)]

instance Arbitrary NTree where
  arbitrary = sized gen
    where gen 0 = Tip <$> arbitrary
          gen n = oneof [Tip <$> arbitrary, Node <$> arbitrary <*> gen (n `div` 2) <*> gen (n `div` 2)]

instance Arbitrary Colour where
  arbitrary = elements [Red, Green, Blue]

instance Arbitrary Point where
  arbitrary = Point <$> arbitrary <*> arbitrary

instance Arbitrary CPoint where
  arbitrary = CPoint <$> arbitrary <*> arbitrary <*> arbitrary

------------------------------------------------------------------------
-- custom-generator helpers

smallNat :: Int -> Gen Nat
smallNat k = toNat . toInteger <$> choose (0, k)

smallList :: Int -> Int -> Gen [Nat]
smallList maxLen k = do
  n <- choose (0, maxLen)
  vectorOf n (smallNat k)

smallList1 :: Int -> Int -> Gen [Nat]
smallList1 maxLen k = do
  n <- choose (1, maxLen)
  vectorOf n (smallNat k)

-- a small menu of "interesting" functions (with names, for printing)
data NFun = NFun String (Nat -> Nat)
instance Show NFun where show (NFun s _) = s
natFun :: Gen NFun
natFun = oneof
  [ pure (NFun "id" id), pure (NFun "Suc" Suc)
  , (\k -> NFun ("const " ++ show k) (const k)) <$> smallNat 2
  , (\k -> NFun ("(+" ++ show k ++ ")") (+ k)) <$> smallNat 2
  , pure (NFun "(*2)" (* 2)), pure (NFun "(-1)" (\n -> n - 1)) ]

data BFun = BFun String (Nat -> Bool)
instance Show BFun where show (BFun s _) = s
boolFun :: Gen BFun
boolFun = oneof
  [ pure (BFun "const True" (const True)), pure (BFun "const False" (const False))
  , (\k -> BFun ("(< " ++ show k ++ ")") (< k)) <$> smallNat 3
  , (\k -> BFun ("(== " ++ show k ++ ")") (== k)) <$> smallNat 3
  , (\k -> BFun ("(/= " ++ show k ++ ")") (/= k)) <$> smallNat 3 ]

data LFun = LFun String (Nat -> [Nat])
instance Show LFun where show (LFun s _) = s
listFun :: Gen LFun
listFun = oneof
  [ (\l -> LFun ("const " ++ show l) (const l)) <$> smallList 3 2
  , pure (LFun "(\\n -> [n])" (\n -> [n])), pure (LFun "(\\n -> [n, n])" (\n -> [n, n]))
  , pure (LFun "(\\n -> [0, n])" (\n -> [0, n])) ]

data MFun = MFun String (Nat -> Maybe Nat)
instance Show MFun where show (MFun s _) = s
maybeFun :: Gen MFun
maybeFun = oneof
  [ pure (MFun "const Nothing" (const Nothing))
  , (\k -> MFun ("const (Just " ++ show k ++ ")") (const (Just k))) <$> smallNat 2
  , pure (MFun "Just" Just), pure (MFun "Just . Suc" (Just . Suc)) ]

smallTree :: Int -> Gen Tree
smallTree 0 = oneof [pure Twig, Leaf <$> smallNat 2]
smallTree d = frequency [(1, pure Twig), (2, Leaf <$> smallNat 2), (3, Branch <$> smallTree (d - 1) <*> smallTree (d - 1))]

smallNTree :: Int -> Gen NTree
smallNTree 0 = Tip <$> smallNat 2
smallNTree d = frequency [(1, Tip <$> smallNat 2), (2, Node <$> smallNat 2 <*> smallNTree (d - 1) <*> smallNTree (d - 1))]

-- lists of lists whose lengths are non-increasing (sorted (rev (map length xs)))
descLists :: Gen [[Nat]]
descLists = do
  n <- choose (1, 4)
  lens <- sortBy (comparing Down) <$> vectorOf n (choose (0, 3))
  mapM (\l -> vectorOf l (smallNat 2)) lens

distinctList :: Gen [Nat]
distinctList = nub <$> smallList 4 4

------------------------------------------------------------------------
-- the tests

data Test = Test String Property Property   -- name, basic, custom

tests :: [Test]
tests =
  [ Test "prop_map_comp"
      (property (\(Fn f) (Fn g) xs -> prop_map_comp f g xs))
      (forAll ((,,) <$> natFun <*> natFun <*> smallList1 3 3) (\(NFun _ f, NFun _ g, xs) -> prop_map_comp f g xs))
  , Test "prop_map_comp_wrong"
      (property (\(Fn f) (Fn g) xs -> prop_map_comp_wrong f g xs))
      (forAll ((,,) <$> natFun <*> natFun <*> smallList1 3 3) (\(NFun _ f, NFun _ g, xs) -> prop_map_comp_wrong f g xs))
  , Test "prop_rev_app" (property prop_rev_app)
      (forAll ((,) <$> smallList 3 3 <*> smallList 3 3) (uncurry prop_rev_app))
  , Test "prop_rev_app_wrong" (property prop_rev_app_wrong)
      (forAll ((,) <$> smallList1 3 3 <*> smallList1 3 3) (uncurry prop_rev_app_wrong))
  , Test "prop_rev_rev" (property prop_rev_rev) (forAll (smallList 4 3) prop_rev_rev)
  , Test "prop_rev_id" (property prop_rev_id) (forAll (smallList1 4 3) prop_rev_id)
  , Test "prop_app_append"
      (property (\fs gs x -> prop_app_append (map applyFun fs) (map applyFun gs) x))
      (forAll ((,,) <$> resize 3 (listOf natFun) <*> resize 3 (listOf natFun) <*> smallNat 3)
         (\(fs, gs, x) -> prop_app_append [ f | NFun _ f <- fs ] [ g | NFun _ g <- gs ] x))
  , Test "prop_app_append_wrong"
      (property (\fs gs x -> prop_app_append_wrong (map applyFun fs) (map applyFun gs) x))
      (forAll ((,,) <$> resize 3 (listOf1 natFun) <*> resize 3 (listOf1 natFun) <*> smallNat 3)
         (\(fs, gs, x) -> prop_app_append_wrong [ f | NFun _ f <- fs ] [ g | NFun _ g <- gs ] x))
  , Test "prop_occurs_del1" (property prop_occurs_del1)
      (forAll ((,) <$> smallNat 2 <*> smallList 4 2) (uncurry prop_occurs_del1))
  , Test "prop_occurs_del1_nonempty" (property prop_occurs_del1_nonempty)
      (forAll ((,) <$> smallNat 2 <*> smallList1 4 2) (uncurry prop_occurs_del1_nonempty))
  , Test "prop_occurs_del1_pos" (property prop_occurs_del1_pos)
      (forAll (do a <- smallNat 2; xs <- smallList 4 2; ys <- smallList 4 2; return (a, xs ++ [a] ++ ys))
         (uncurry prop_occurs_del1_pos))
  , Test "prop_occurs_replace" (property prop_occurs_replace)
      (forAll ((,,) <$> smallNat 2 <*> smallNat 2 <*> smallList 4 2) (\(a, b, xs) -> prop_occurs_replace a b xs))
  , Test "prop_occurs_replace_ok" (property prop_occurs_replace_ok)
      (forAll ((,,) <$> smallNat 2 <*> smallNat 2 <*> smallList 4 2) (\(a, b, xs) -> prop_occurs_replace_ok a b (filter (/= b) xs)))
  , Test "prop_plant_mirror" (property prop_plant_mirror) (forAll (smallTree 3) prop_plant_mirror)
  , Test "prop_plant_branch" (property prop_plant_branch)
      (forAll ((,) <$> smallTree 2 <*> smallTree 2) (uncurry prop_plant_branch))
  , Test "prop_inorder_root" (property prop_inorder_root) (forAll (smallNTree 3) prop_inorder_root)
  , Test "prop_hd_last" (property prop_hd_last)
      (forAll ((,) <$> smallList1 4 2 <*> smallNat 2) (uncurry prop_hd_last))
  , Test "prop_drop_takeWhile"
      (property (\(Fn p) n xs -> prop_drop_takeWhile p n xs))
      (forAll ((,,) <$> boolFun <*> smallNat 3 <*> smallList 4 3) (\(BFun _ p, n, xs) -> prop_drop_takeWhile p n xs))
  , Test "prop_transpose_transpose" (property prop_transpose_transpose)
      (forAll (do xs <- resize 4 (listOf (smallList 3 2)); i <- smallNat (max 0 (P.length xs - 1)); return (xs, i))
         (uncurry prop_transpose_transpose))
  , Test "prop_lcm_upt"
      (property (\(Fn f) i n m -> prop_lcm_upt f i n m))
      (forAll (do f <- natFun; m <- smallNat 3; i <- smallNat 3; k <- smallNat 2
                  return (f, i, m + i + 1 + k, m))
         (\(NFun _ f, i, n, m) -> prop_lcm_upt f i n m))
  , Test "prop_nth_sum" (property prop_nth_sum)
      (forAll (do ns <- smallList1 4 2; k <- smallNat (P.length ns - 1); return (ns, k)) (uncurry prop_nth_sum))
  , Test "prop_append_cons" (property prop_append_cons)
      (forAll (do x <- smallNat 2; xs1 <- smallList 2 2; xs <- smallList 2 2
                  return (x : xs1, x, xs1, xs1 ++ xs, xs))
         (\(ys, x, xs1, zs, xs) -> prop_append_cons ys x xs1 zs xs))
  , Test "prop_take_suc1" (property prop_take_suc1)
      (forAll (do xs <- smallList1 4 3; i <- smallNat (P.length xs - 1); return (i, xs)) (uncurry prop_take_suc1))
  , Test "prop_take_suc2" (property prop_take_suc2)
      (forAll (do xs <- smallList1 4 3; i <- smallNat (P.length xs - 1); return (i, xs)) (uncurry prop_take_suc2))
  , Test "prop_sorted_remdups" (property prop_sorted_remdups)
      (forAll (do xs <- descLists; i <- smallNat (P.length xs - 1); return (xs, i)) (uncurry prop_sorted_remdups))
  , Test "prop_sorted_transpose" (property prop_sorted_transpose)
      (forAll (do xs <- descLists; i <- smallNat (P.length xs - 1); return (xs, i)) (uncurry prop_sorted_transpose))
  , Test "prop_splice" (property prop_splice)
      (forAll ((,,) <$> smallList 2 1 <*> smallList 2 1 <*> smallList 2 1) (\(a, b, c) -> prop_splice a b c))
  , Test "prop_forall_nil" (property prop_forall_nil)
      (forAll (smallList 2 2) (\ys -> prop_forall_nil [] ys))
  , Test "prop_forall_nil_cons" (property prop_forall_nil_cons)
      (forAll (smallNat 2) (\y -> prop_forall_nil_cons [] y []))
  , Test "prop_forall_exists" (property prop_forall_exists)
      (forAll ((,) <$> smallList 2 2 <*> smallList 2 2) (uncurry prop_forall_exists))
  , Test "prop_mset_plus" (property prop_mset_plus)
      (forAll ((,,) <$> smallList 2 2 <*> smallList 2 2 <*> smallList 2 2) (\(a, b, c) -> prop_mset_plus a b c))
  , Test "prop_mset_minus" (property prop_mset_minus)
      (forAll ((,,) <$> smallList 2 2 <*> smallList 2 2 <*> smallList 2 2) (\(a, b, c) -> prop_mset_minus a b c))
  , Test "prop_mset_plus_minus" (property prop_mset_plus_minus)
      (forAll ((,) <$> smallList 2 2 <*> smallList 2 2) (uncurry prop_mset_plus_minus))
  , Test "prop_pythagoras" (property prop_pythagoras)
      (forAll ((,,) <$> pos <*> pos <*> pos) (\(x, y, z) -> prop_pythagoras x y z))
  , Test "prop_dlist_remove" (property prop_dlist_remove)
      (forAll ((,) <$> smallNat 4 <*> distinctList) (uncurry prop_dlist_remove))
  , Test "prop_dlist_insert" (property prop_dlist_insert)
      (forAll ((,) <$> smallNat 4 <*> distinctList) (uncurry prop_dlist_insert))
  , Test "prop_record_point" (property prop_record_point)
      (forAll (do x <- smallNat 2; y1 <- smallNat 2; y2 <- smallNat 2; return (Point x y1, Point x y2))
         (uncurry prop_record_point))
  , Test "prop_record_cpoint" (property prop_record_cpoint)
      (forAll (do x <- smallNat 2; y <- smallNat 2; c1 <- arbitrary; c2 <- arbitrary
                  return (CPoint x y c1, CPoint x y c2))
         (uncurry prop_record_cpoint))
  , Test "prop_false" (property prop_false) (property prop_false)
  , Test "prop_hd_nil_neq" (property prop_hd_nil_neq) (forAll (smallNat 2) (\x -> prop_hd_nil_neq [] x))
  , Test "prop_hd_nil_eq" (property prop_hd_nil_eq) (forAll (smallNat 2) (\x -> prop_hd_nil_eq [] x))
  , Test "prop_hd_nil_eq2" (property prop_hd_nil_eq2)
      (forAll ((,) <$> smallNat 2 <*> smallNat 2) (\(x, y) -> prop_hd_nil_eq2 [] x y))
  , Test "prop_eqopt1" (property (\(Fn f) x y -> prop_eqopt1 f x y))
      (forAll ((,) <$> natFun <*> smallNat 2) (\(NFun _ f, x) -> prop_eqopt1 f x (f x)))
  , Test "prop_eqopt2" (property (\(Fn f) x y -> prop_eqopt2 f x y))
      (forAll ((,) <$> natFun <*> smallNat 2) (\(NFun _ f, x) -> prop_eqopt2 f x (f x)))
  , Test "prop_eqopt3" (property (\(Fn f) y zz zzs -> prop_eqopt3 f y zz zzs))
      (forAll (suchThat ((,) <$> listFun <*> smallNat 2) (\(LFun _ f, y) -> not (null (f y))))
         (\(LFun _ f, y) -> let (zz : zzs) = f y in prop_eqopt3 f y zz zzs))
  , Test "prop_eqopt4" (property (\(Fn f) y x x' xs -> prop_eqopt4 f y x x' xs))
      (forAll (suchThat ((,) <$> listFun <*> smallNat 2) (\(LFun _ f, y) -> P.length (f y) >= 2))
         (\(LFun _ f, y) -> let (x : x' : xs) = f y in prop_eqopt4 f y x x' xs))
  , Test "prop_eqopt5" (property (\(Fn f) x -> prop_eqopt5 f x))
      (forAll ((,) <$> natFun <*> smallNat 3) (\(NFun _ f, x) -> prop_eqopt5 f x))
  , Test "prop_eqopt6" (property (\(Fn f) y x xs -> prop_eqopt6 f y x xs))
      (forAll (suchThat ((,) <$> listFun <*> smallNat 2) (\(LFun _ f, y) -> case f y of (a : b : _) -> a == b; _ -> False))
         (\(LFun _ f, y) -> let (x : _ : xs) = f y in prop_eqopt6 f y x xs))
  , Test "prop_map_add" (property (\(Fn m1) (Fn m2) k v -> prop_map_add m1 m2 k v))
      (forAll (suchThat ((,,) <$> maybeFun <*> maybeFun <*> smallNat 2) (\(MFun _ m1, _, k) -> m1 k /= Nothing))
         (\(MFun _ m1, MFun _ m2, k) -> let Just v = m1 k in prop_map_add m1 m2 k v))
  ]
  where pos = toNat . toInteger <$> choose (1, 15 :: Int)

------------------------------------------------------------------------
-- running

data Outcome = Outcome { oKind :: String, oTests :: Int, oDiscarded :: Int, oInput :: [String] }

runOnce :: Int -> Int -> Property -> IO Outcome
runOnce seed n prop = do
  let args = stdArgs { replay = Just (mkQCGen seed, 0), maxSuccess = n, chatty = False }
  r <- timeout (30 * 1000000) (quickCheckWithResult args prop >>= evaluate)
  return $ case r of
    Nothing -> Outcome "timeout" 0 0 []
    Just res@Failure{} -> Outcome (maybe "cex" (const "exception") (theException res))
                                  (numTests res) (numDiscarded res) (failingTestCase res)
    Just res@GaveUp{} -> Outcome "gaveup" (numTests res) (numDiscarded res) []
    Just res@Success{} -> Outcome "pass" (numTests res) (numDiscarded res) []
    Just res -> Outcome "other" (numTests res) (numDiscarded res) []

jstr :: String -> String
jstr s = "\"" ++ concatMap esc s ++ "\""
  where esc '"' = "\\\""
        esc '\\' = "\\\\"
        esc '\n' = "\\n"
        esc c = [c]

main :: IO ()
main = do
  hSetBuffering stdout LineBuffering
  (runsS : nS : only) <- getArgs
  let runs = read runsS :: Int
      n = read nS :: Int
  forM_ [ t | t@(Test name _ _) <- tests, null only || name `elem` only ] $ \(Test name basic custom) ->
    forM_ [("basic", basic), ("custom", custom)] $ \(gname, prop) -> do
      os <- mapM (\s -> runOnce s n prop) [1 .. runs]
      let count k = P.length [ () | o <- os, oKind o == k ]
          firstCex = [ oInput o | o <- os, oKind o == "cex" ]
          testsToCex = [ oTests o | o <- os, oKind o == "cex" ]
      putStrLn $ "{" ++ intercalate ", "
        [ "\"prop\": " ++ jstr name, "\"generator\": " ++ jstr gname
        , "\"maxSuccess\": " ++ show n, "\"runs\": " ++ show runs
        , "\"cex\": " ++ show (count "cex"), "\"exception\": " ++ show (count "exception")
        , "\"gaveup\": " ++ show (count "gaveup"), "\"pass\": " ++ show (count "pass")
        , "\"timeout\": " ++ show (count "timeout")
        , "\"tests_to_cex\": " ++ show testsToCex
        , "\"discarded\": " ++ show (map oDiscarded os)
        , "\"example\": " ++ jstr (case firstCex of (i : _) -> unwords i; [] -> "") ] ++ "}"
