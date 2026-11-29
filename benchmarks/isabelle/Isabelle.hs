-- | Haskell versions of the lemmas in Isabelle2025's
-- HOL/Quickcheck_Examples/Quickcheck_Examples.thy.
--
-- Conventions
--   * Isabelle's type variable 'a and the numeric types nat/int become Nat
--     (Int is kept abstract by hs2fol).
--   * Isabelle's  A ==> B  /  A --> B  become QuickCheck's  A ==> B; several
--     assumptions  [| A; B |] ==> C  /  A ==> B ==> C  become  A ==> B ==> C.
--   * Each property is annotated with
--       -- @expect counterexample | none
--     taken from the theory's  quickcheck[..., expect = ...]  annotations
--     (or, where the theory gives none, from the obvious answer); and
--       -- @isabelle <the original lemma>
--
-- Lemmas that are not about inductive datatypes (sets, relations, rat,
-- real, floor/ceiling, THE, locales with assumptions, unbounded inner
-- quantifiers) are not included; see README.md for the list.
module Isabelle where

import Prelude hiding (length, take, drop, (!!), replicate, splitAt)
import Nat
import Test.QuickCheck ((==>), (===), Property)

------------------------------------------------------------------------
-- Auxiliary definitions (as in Isabelle's List theory / the .thy file)

-- primrec app :: ('a => 'a) list => 'a => 'a
app :: [Nat -> Nat] -> Nat -> Nat
app [] x = x
app (f : fs) x = app fs (f x)

occurs :: Nat -> [Nat] -> Nat
occurs a [] = 0
occurs a (x : xs) = if x == a then Suc (occurs a xs) else occurs a xs

del1 :: Nat -> [Nat] -> [Nat]
del1 a [] = []
del1 a (x : xs) = if x == a then xs else x : del1 a xs

replace :: Nat -> Nat -> [Nat] -> [Nat]
replace a b [] = []
replace a b (x : xs) = if x == a then b : replace a b xs else x : replace a b xs

data Tree = Twig | Leaf Nat | Branch Tree Tree
  deriving (Eq, Show)

leaves :: Tree -> [Nat]
leaves Twig = []
leaves (Leaf a) = [a]
leaves (Branch l r) = leaves l ++ leaves r

plant :: [Nat] -> Tree
plant [] = Twig
plant (x : xs) = Branch (Leaf x) (plant xs)

mirror :: Tree -> Tree
mirror Twig = Twig
mirror (Leaf a) = Leaf a
mirror (Branch l r) = Branch (mirror r) (mirror l)

data NTree = Tip Nat | Node Nat NTree NTree
  deriving (Eq, Show)

inOrder :: NTree -> [Nat]
inOrder (Tip a) = [a]
inOrder (Node f x y) = inOrder x ++ [f] ++ inOrder y

root :: NTree -> Nat
root (Tip a) = a
root (Node f _ _) = f

-- Isabelle's List.transpose (same as Data.List.transpose)
transpose :: [[Nat]] -> [[Nat]]
transpose [] = []
transpose ([] : xss) = transpose xss
transpose ((x : xs) : xss) = (x : [h | (h : _) <- xss]) : transpose (xs : [t | (_ : t) <- xss])

-- [m..<n]
upt :: Nat -> Nat -> [Nat]
upt m n = if m < n then m : upt (Suc m) n else []

modN :: Nat -> Nat -> Nat
modN m n = if n == 0 then m else if m < n then m else modN (m - n) n

divN :: Nat -> Nat -> Nat
divN m n = if n == 0 then 0 else if m < n then 0 else Suc (divN (m - n) n)

gcdN :: Nat -> Nat -> Nat
gcdN m n = if n == 0 then m else gcdN n (modN m n)

lcmN :: Nat -> Nat -> Nat
lcmN m n = if m == 0 || n == 0 then 0 else divN (m * n) (gcdN m n)

sorted :: [Nat] -> Bool
sorted [] = True
sorted [_] = True
sorted (x : y : zs) = x <= y && sorted (y : zs)

-- Isabelle's remdups keeps the last occurrence of each element
remdups :: [Nat] -> [Nat]
remdups [] = []
remdups (x : xs) = if x `elem` xs then remdups xs else x : remdups xs

remdupsL :: [[Nat]] -> [[Nat]]
remdupsL [] = []
remdupsL (x : xs) = if x `elem` xs then remdupsL xs else x : remdupsL xs

splice :: [Nat] -> [Nat] -> [Nat]
splice [] ys = ys
splice (x : xs) ys = x : splice ys xs

-- multisets as lists, compared up to permutation
isPerm :: [Nat] -> [Nat] -> Bool
isPerm [] ys = null ys
isPerm (x : xs) ys = x `elem` ys && isPerm xs (del1 x ys)

-- multiset difference
mdiff :: [Nat] -> [Nat] -> [Nat]
mdiff xs [] = xs
mdiff xs (y : ys) = mdiff (del1 y xs) ys

-- distinct lists (Isabelle's Dlist)
distinct :: [Nat] -> Bool
distinct [] = True
distinct (x : xs) = not (x `elem` xs) && distinct xs

dlInsert :: Nat -> [Nat] -> [Nat]
dlInsert x xs = if x `elem` xs then xs else x : xs

dlRemove :: Nat -> [Nat] -> [Nat]
dlRemove x xs = del1 x xs

data Point = Point { xpos :: Nat, ypos :: Nat }
  deriving (Eq, Show)

data Colour = Red | Green | Blue
  deriving (Eq, Show)

data CPoint = CPoint { cxpos :: Nat, cypos :: Nat, colour :: Colour }
  deriving (Eq, Show)

-- maps  'a => 'b option  and  m1 ++ m2
mapAdd :: (Nat -> Maybe Nat) -> (Nat -> Maybe Nat) -> Nat -> Maybe Nat
mapAdd m1 m2 k = case m2 k of
  Nothing -> m1 k
  Just v -> Just v

------------------------------------------------------------------------
-- Lists

-- @expect none
-- @isabelle map g (map f xs) = map (g o f) xs
prop_map_comp :: (Nat -> Nat) -> (Nat -> Nat) -> [Nat] -> Property
prop_map_comp f g xs = map g (map f xs) === map (g . f) xs

-- @expect counterexample
-- @isabelle map g (map f xs) = map (f o g) xs
prop_map_comp_wrong :: (Nat -> Nat) -> (Nat -> Nat) -> [Nat] -> Property
prop_map_comp_wrong f g xs = map g (map f xs) === map (f . g) xs

-- @expect none
-- @isabelle rev (xs @ ys) = rev ys @ rev xs
prop_rev_app :: [Nat] -> [Nat] -> Property
prop_rev_app xs ys = reverse (xs ++ ys) === reverse ys ++ reverse xs

-- @expect counterexample
-- @isabelle rev (xs @ ys) = rev xs @ rev ys
prop_rev_app_wrong :: [Nat] -> [Nat] -> Property
prop_rev_app_wrong xs ys = reverse (xs ++ ys) === reverse xs ++ reverse ys

-- @expect none
-- @isabelle rev (rev xs) = xs
prop_rev_rev :: [Nat] -> Property
prop_rev_rev xs = reverse (reverse xs) === xs

-- @expect counterexample
-- @isabelle rev xs = xs
prop_rev_id :: [Nat] -> Property
prop_rev_id xs = reverse xs === xs

-- @expect none
-- @isabelle app (fs @ gs) x = app gs (app fs x)
prop_app_append :: [Nat -> Nat] -> [Nat -> Nat] -> Nat -> Property
prop_app_append fs gs x = app (fs ++ gs) x === app gs (app fs x)

-- @expect counterexample
-- @isabelle app (fs @ gs) x = app fs (app gs x)
prop_app_append_wrong :: [Nat -> Nat] -> [Nat -> Nat] -> Nat -> Property
prop_app_append_wrong fs gs x = app (fs ++ gs) x === app fs (app gs x)

-- @expect counterexample
-- @isabelle Suc (occurs a (del1 a xs)) = occurs a xs
prop_occurs_del1 :: Nat -> [Nat] -> Property
prop_occurs_del1 a xs = Suc (occurs a (del1 a xs)) === occurs a xs

-- @expect counterexample
-- @isabelle xs ~= [] --> Suc (occurs a (del1 a xs)) = occurs a xs
prop_occurs_del1_nonempty :: Nat -> [Nat] -> Property
prop_occurs_del1_nonempty a xs = xs /= [] ==> Suc (occurs a (del1 a xs)) === occurs a xs

-- @expect none
-- @isabelle 0 < occurs a xs --> Suc (occurs a (del1 a xs)) = occurs a xs
prop_occurs_del1_pos :: Nat -> [Nat] -> Property
prop_occurs_del1_pos a xs = 0 < occurs a xs ==> Suc (occurs a (del1 a xs)) === occurs a xs

-- @expect counterexample
-- @isabelle occurs a xs = occurs b (replace a b xs)
prop_occurs_replace :: Nat -> Nat -> [Nat] -> Property
prop_occurs_replace a b xs = occurs a xs === occurs b (replace a b xs)

-- @expect none
-- @isabelle occurs b xs = 0 \/ a=b --> occurs a xs = occurs b (replace a b xs)
prop_occurs_replace_ok :: Nat -> Nat -> [Nat] -> Property
prop_occurs_replace_ok a b xs = (occurs b xs == 0 || a == b) ==> occurs a xs === occurs b (replace a b xs)

------------------------------------------------------------------------
-- Trees

-- @expect counterexample
-- @isabelle plant (rev (leaves xt)) = mirror xt
prop_plant_mirror :: Tree -> Property
prop_plant_mirror xt = plant (reverse (leaves xt)) === mirror xt

-- @expect counterexample
-- @isabelle plant ((leaves xt) @ (leaves yt)) = Branch xt yt
prop_plant_branch :: Tree -> Tree -> Property
prop_plant_branch xt yt = plant (leaves xt ++ leaves yt) === Branch xt yt

-- @expect counterexample
-- @isabelle hd (inOrder xt) = root xt
prop_inorder_root :: NTree -> Property
prop_inorder_root xt = head (inOrder xt) === root xt

------------------------------------------------------------------------
-- "Exhaustive testing beats random testing" (mutants from the List theory)

-- @expect counterexample
-- @isabelle [] ~= xs ==> hd xs = last (x # xs)
prop_hd_last :: [Nat] -> Nat -> Property
prop_hd_last xs x = [] /= xs ==> head xs === last (x : xs)

-- @expect counterexample
-- @isabelle assumes "!!i. [| i < n; i < length xs |] ==> P (xs ! i)" "n < length xs ==> ~ P (xs ! n)" shows "drop n xs = takeWhile P xs"
prop_drop_takeWhile :: (Nat -> Bool) -> Nat -> [Nat] -> Property
prop_drop_takeWhile p n xs =
  all p (take n xs) ==> (not (n < length xs) || not (p (xs !! n))) ==> drop n xs === takeWhile p xs

-- @expect counterexample
-- @isabelle i < length (List.transpose (List.transpose xs)) ==> xs ! i = map (%xs. xs ! i) [ys<-xs. i < length ys]
prop_transpose_transpose :: [[Nat]] -> Nat -> Property
prop_transpose_transpose xs i =
  i < length (transpose (transpose xs)) ==> xs !! i === map (\ys -> ys !! i) [ys | ys <- xs, i < length ys]

-- @expect counterexample
-- @isabelle i < n - m ==> f (lcm m i) = map f [m..<n] ! i
prop_lcm_upt :: (Nat -> Nat) -> Nat -> Nat -> Nat -> Property
prop_lcm_upt f i n m = i < n - m ==> f (lcmN m i) === map f (upt m n) !! i

-- @expect counterexample
-- @isabelle ns ! k < length ns ==> k <= sum_list ns
prop_nth_sum :: [Nat] -> Nat -> Property
prop_nth_sum ns k = ns !! k < length ns ==> k <= sum ns

-- @expect counterexample
-- @isabelle [| ys = x # xs1; zs = xs1 @ xs |] ==> ys @ zs = x # xs
prop_append_cons :: [Nat] -> Nat -> [Nat] -> [Nat] -> [Nat] -> Property
prop_append_cons ys x xs1 zs xs = ys == x : xs1 ==> zs == xs1 ++ xs ==> ys ++ zs === x : xs

-- @expect counterexample
-- @isabelle i < length xs ==> take (Suc i) xs = [] @ xs ! i # take i xs
prop_take_suc1 :: Nat -> [Nat] -> Property
prop_take_suc1 i xs = i < length xs ==> take (Suc i) xs === [] ++ (xs !! i : take i xs)

-- @expect counterexample
-- @isabelle i < length xs ==> take (Suc i) xs = (xs ! i # xs) @ take i []
prop_take_suc2 :: Nat -> [Nat] -> Property
prop_take_suc2 i xs = i < length xs ==> take (Suc i) xs === (xs !! i : xs) ++ take i []

-- @expect counterexample
-- @isabelle [| sorted (rev (map length xs)); i < length xs |] ==> xs ! i = map (%ys. ys ! i) [ys<-remdups xs. i < length ys]
prop_sorted_remdups :: [[Nat]] -> Nat -> Property
prop_sorted_remdups xs i =
  sorted (reverse (map length xs)) ==> i < length xs ==> xs !! i === map (\ys -> ys !! i) [ys | ys <- remdupsL xs, i < length ys]

-- @expect counterexample
-- @isabelle [| sorted (rev (map length xs)); i < length xs |] ==> xs ! i = map (%ys. ys ! i) [ys<-List.transpose xs. length ys \<in> {..<i}]
prop_sorted_transpose :: [[Nat]] -> Nat -> Property
prop_sorted_transpose xs i =
  sorted (reverse (map length xs)) ==> i < length xs ==> xs !! i === map (\ys -> ys !! i) [ys | ys <- transpose xs, length ys < i]

-- @expect counterexample
-- @isabelle (ys = zs) = (xs @ ys = splice xs zs)
prop_splice :: [Nat] -> [Nat] -> [Nat] -> Property
prop_splice xs ys zs = (ys == zs) === (xs ++ ys == splice xs zs)

------------------------------------------------------------------------
-- HOL quantifiers (outermost quantifiers become arguments)

-- @expect counterexample
-- @isabelle \<forall> xs ys. xs = [] --> xs = ys
prop_forall_nil :: [Nat] -> [Nat] -> Property
prop_forall_nil xs ys = xs == [] ==> xs === ys

-- @expect counterexample
-- @isabelle ys = [] --> (\<forall>xs. xs = [] --> xs = y # ys)
prop_forall_nil_cons :: [Nat] -> Nat -> [Nat] -> Property
prop_forall_nil_cons ys y xs = ys == [] ==> (xs == [] ==> xs === y : ys)

-- @expect counterexample
-- @isabelle \<forall>xs. (\<exists> ys. ys = []) --> xs = ys      (the inner \<exists> is True)
prop_forall_exists :: [Nat] -> [Nat] -> Property
prop_forall_exists xs ys = xs === ys

------------------------------------------------------------------------
-- Multisets (as lists up to permutation)

-- @expect counterexample
-- @isabelle X + Y = Y + (Z :: 'a multiset)
prop_mset_plus :: [Nat] -> [Nat] -> [Nat] -> Bool
prop_mset_plus x y z = isPerm (x ++ y) (y ++ z)

-- @expect counterexample
-- @isabelle X - Y = Y - (Z :: 'a multiset)
prop_mset_minus :: [Nat] -> [Nat] -> [Nat] -> Bool
prop_mset_minus x y z = isPerm (mdiff x y) (mdiff y z)

-- @expect counterexample
-- @isabelle N + M - N = (N::'a multiset)
prop_mset_plus_minus :: [Nat] -> [Nat] -> Bool
prop_mset_plus_minus n m = isPerm (mdiff (n ++ m) n) n

------------------------------------------------------------------------
-- Numbers (nat; the int version is the same over Nat)

-- @expect counterexample
-- @isabelle (x :: nat) > 0 ==> y > 0 ==> z > 0 ==> x * x + y * y \<noteq> z * z
prop_pythagoras :: Nat -> Nat -> Nat -> Property
prop_pythagoras x y z = x > 0 ==> y > 0 ==> z > 0 ==> x * x + y * y /= z * z

------------------------------------------------------------------------
-- Abstract types: Dlist (distinct lists)

-- @expect counterexample
-- @isabelle Dlist.length (Dlist.remove x xs) = Dlist.length xs - 1
prop_dlist_remove :: Nat -> [Nat] -> Property
prop_dlist_remove x xs = distinct xs ==> length (dlRemove x xs) === length xs - 1

-- @expect counterexample
-- @isabelle Dlist.length (Dlist.insert x xs) = Dlist.length xs + 1
prop_dlist_insert :: Nat -> [Nat] -> Property
prop_dlist_insert x xs = distinct xs ==> length (dlInsert x xs) === length xs + 1

------------------------------------------------------------------------
-- Records

-- @expect counterexample
-- @isabelle xpos r = xpos r' ==> r = r'
prop_record_point :: Point -> Point -> Property
prop_record_point r r' = xpos r == xpos r' ==> r === r'

-- @expect counterexample
-- @isabelle xpos r = xpos r' ==> ypos r = ypos r' ==> (r :: cpoint) = r'
prop_record_cpoint :: CPoint -> CPoint -> Property
prop_record_cpoint r r' = cxpos r == cxpos r' ==> cypos r == cypos r' ==> r === r'

------------------------------------------------------------------------
-- Locales

-- @expect counterexample
-- @isabelle lemma (in Truth) "False"
prop_false :: Bool
prop_false = False

------------------------------------------------------------------------
-- Underspecified / partial functions.  In Haskell  hd []  is an error, so
-- there is no counterexample (QuickCheck reports the exception as a
-- failure; hs2fol has no equation for  head []).

-- @expect none
-- @isabelle xs = [] ==> hd xs \<noteq> x
prop_hd_nil_neq :: [Nat] -> Nat -> Property
prop_hd_nil_neq xs x = xs == [] ==> head xs /= x

-- @expect none
-- @isabelle xs = [] ==> hd xs = x
prop_hd_nil_eq :: [Nat] -> Nat -> Property
prop_hd_nil_eq xs x = xs == [] ==> head xs === x

-- @expect none
-- @isabelle xs = [] ==> hd xs = x ==> x = y
prop_hd_nil_eq2 :: [Nat] -> Nat -> Nat -> Property
prop_hd_nil_eq2 xs x y = xs == [] ==> (head xs == x ==> x === y)

------------------------------------------------------------------------
-- Equality optimisation

-- @expect counterexample
-- @isabelle f x = y ==> y = (0 :: nat)
prop_eqopt1 :: (Nat -> Nat) -> Nat -> Nat -> Property
prop_eqopt1 f x y = f x == y ==> y === 0

-- @expect counterexample
-- @isabelle y = f x ==> y = (0 :: nat)
prop_eqopt2 :: (Nat -> Nat) -> Nat -> Nat -> Property
prop_eqopt2 f x y = y == f x ==> y === 0

-- @expect counterexample
-- @isabelle f y = zz # zzs ==> zz = (0 :: nat) \<and> zzs = []
prop_eqopt3 :: (Nat -> [Nat]) -> Nat -> Nat -> [Nat] -> Property
prop_eqopt3 f y zz zzs = f y == zz : zzs ==> (zz == 0 && zzs == [])

-- @expect counterexample
-- @isabelle f y = x # x' # xs ==> x = (0 :: nat) \<and> x' = 0 \<and> xs = []
prop_eqopt4 :: (Nat -> [Nat]) -> Nat -> Nat -> Nat -> [Nat] -> Property
prop_eqopt4 f y x x' xs = f y == x : x' : xs ==> (x == 0 && x' == 0 && xs == [])

-- @expect counterexample
-- @isabelle x = f x \<Longrightarrow> x = (0 :: nat)
prop_eqopt5 :: (Nat -> Nat) -> Nat -> Property
prop_eqopt5 f x = x == f x ==> x === 0

-- @expect counterexample
-- @isabelle f y = x # x # xs ==> x = (0 :: nat) \<and> xs = []
prop_eqopt6 :: (Nat -> [Nat]) -> Nat -> Nat -> [Nat] -> Property
prop_eqopt6 f y x xs = f y == x : x : xs ==> (x == 0 && xs == [])

-- @expect counterexample
-- @isabelle m1 k = Some v \<Longrightarrow> (m1 ++ m2) k = Some v
prop_map_add :: (Nat -> Maybe Nat) -> (Nat -> Maybe Nat) -> Nat -> Nat -> Property
prop_map_add m1 m2 k v = m1 k == Just v ==> mapAdd m1 m2 k === Just v
