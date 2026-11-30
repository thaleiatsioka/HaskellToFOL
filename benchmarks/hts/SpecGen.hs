-- | GENERATOR STYLE: the properties of Spec.hs, but every tree argument is
-- a list of insertions and the tree is built with  mk  (Gen.hs, the paper's
-- generator with the correct insert), so no  valid t ==>  preconditions are
-- needed.  The equivalence properties keep the precondition  mk t =~= mk t'.
-- Property names are the same as in Spec.hs.
--
-- The properties of John Hughes, "How to Specify It! A Guide to Writing
-- Properties of Pure Functions" (TFP 2019), from BSTSpec.hs in
-- rjmh/how-to-specify-it (commit 4cb45ea), adapted for hs2fol.
--
-- Changes from BSTSpec.hs:
--   * Key and Val are Nat (hs2fol keeps Int/Integer abstract).
--   * The paper only tests trees produced by its generator, which are valid
--     BSTs.  hs2fol has no generator, so every tree argument gets an explicit
--     precondition  valid t ==> ...
--   * The "preservation of equivalence" properties take two trees with the
--     precondition  toList t == toList t'  (the paper's  Equivs  generator
--     produces exactly such pairs; this is the form the paper calls
--     ineffective for QuickCheck because of the precondition).
--   * Data.List.insert / sort / unionBy are the local copies in ListModel.hs.
--   * prop_InsertCompleteFor{Delete,Union} inline prop_InsertComplete (which
--     here has a validity precondition that the derived tree must not need).
--   * Left out: properties about the generator and shrinker
--     (prop_ArbitraryValid, prop_ShrinkValid, prop_Equivs, prop_ShrinkEquivs)
--     and the QuickSpec-discovered prop_qs_*.
module SpecGen where

import Prelude hiding (length, take, drop, (!!), replicate, splitAt)
import Control.Applicative ((<|>))
import Test.QuickCheck ((==>), (===), Property)
import Nat
import BST
import ListModel
import Gen

type Key = Nat
type Val = Nat
type Tree = BST Key Val

-- invariant properties

prop_NilValid :: Bool
prop_NilValid = valid (nil :: Tree)

prop_InsertValid :: Key -> Val -> [(Key, Val)] -> Bool
prop_InsertValid k v t = valid (insert k v (mk t))

prop_DeleteValid :: Key -> [(Key, Val)] -> Bool
prop_DeleteValid k t = valid (delete k (mk t))

prop_UnionValid :: [(Key, Val)] -> [(Key, Val)] -> Bool
prop_UnionValid t t' = valid (union (mk t) (mk t'))

-- postcondition properties

prop_InsertPost :: Key -> Val -> [(Key, Val)] -> Key -> Property
prop_InsertPost k v t k' =
  find k' (insert k v (mk t))
  ===
  if k == k' then Just v else find k' (mk t)

prop_DeletePost :: Key -> [(Key, Val)] -> Key -> Property
prop_DeletePost k t k' =
  find k' (delete k (mk t))
  ===
  if k == k' then Nothing else find k' (mk t)

prop_FindPostPresent :: Key -> Val -> [(Key, Val)] -> Property
prop_FindPostPresent k v t =
  find k (insert k v (mk t)) === Just v

prop_FindPostAbsent :: Key -> [(Key, Val)] -> Property
prop_FindPostAbsent k t =
  find k (delete k (mk t)) === Nothing

prop_InsertDeleteComplete :: Key -> [(Key, Val)] -> Property
prop_InsertDeleteComplete k t =
  case find k (mk t) of
    Nothing -> (mk t) === delete k (mk t)
    Just v  -> (mk t) === insert k v (mk t)

prop_UnionPost :: [(Key, Val)] -> [(Key, Val)] -> Key -> Property
prop_UnionPost t t' k =
  find k (union (mk t) (mk t'))
  ===
  (find k (mk t) <|> find k (mk t'))

-- metamorphic properties

prop_SizeInsert :: Key -> Val -> [(Key, Val)] -> Bool
prop_SizeInsert k v t =
  size (insert k v (mk t)) >= size (mk t)

(=~=) :: BST Key Val -> BST Key Val -> Bool
t1 =~= t2 = toList t1 == toList t2

prop_InsertInsertWeak :: (Key, Val) -> (Key, Val) -> [(Key, Val)] -> Property
prop_InsertInsertWeak (k, v) (k', v') t =
  k /= k' ==>
    insert k v (insert k' v' (mk t))
    =~=
    insert k' v' (insert k v (mk t))

prop_InsertInsert :: (Key, Val) -> (Key, Val) -> [(Key, Val)] -> Bool
prop_InsertInsert (k, v) (k', v') t =
  insert k v (insert k' v' (mk t))
  =~=
  if k == k' then insert k v (mk t) else insert k' v' (insert k v (mk t))

prop_InsertDeleteWeak :: (Key, Val) -> Key -> [(Key, Val)] -> Property
prop_InsertDeleteWeak (k, v) k' t =
  k /= k' ==>
    insert k v (delete k' (mk t))
    =~=
    delete k' (insert k v (mk t))

prop_InsertDelete :: (Key, Val) -> Key -> [(Key, Val)] -> Bool
prop_InsertDelete (k, v) k' t =
  insert k v (delete k' (mk t))
  =~=
  if k == k' then insert k v (mk t) else delete k' (insert k v (mk t))

prop_InsertUnion :: (Key, Val) -> [(Key, Val)] -> [(Key, Val)] -> Bool
prop_InsertUnion (k, v) t t' =
  insert k v (union (mk t) (mk t'))
  =~=
  union (insert k v (mk t)) (mk t')

prop_DeleteNil :: Key -> Property
prop_DeleteNil k =
  delete k nil === (nil :: Tree)

prop_DeleteInsertWeak :: Key -> (Key, Val) -> [(Key, Val)] -> Property
prop_DeleteInsertWeak k (k', v') t =
  k /= k' ==>
    delete k (insert k' v' (mk t))
    =~=
    insert k' v' (delete k (mk t))

prop_DeleteInsert :: Key -> (Key, Val) -> [(Key, Val)] -> Bool
prop_DeleteInsert k (k', v') t =
  delete k (insert k' v' (mk t))
  =~=
  if k == k' then delete k (mk t) else insert k' v' (delete k (mk t))

prop_DeleteDelete :: Key -> Key -> [(Key, Val)] -> Bool
prop_DeleteDelete k k' t =
  delete k (delete k' (mk t))
  =~=
  delete k' (delete k (mk t))

prop_DeleteUnion :: Key -> [(Key, Val)] -> [(Key, Val)] -> Bool
prop_DeleteUnion k t t' =
  delete k (union (mk t) (mk t'))
  =~=
  union (delete k (mk t)) (delete k (mk t'))

prop_UnionInsert :: [(Key, Val)] -> [(Key, Val)] -> (Key, Val) -> Bool
prop_UnionInsert t t' (k, v) =
  union (insert k v (mk t)) (mk t')
  =~=
  insert k v (union (mk t) (mk t'))

prop_UnionNil1 :: [(Key, Val)] -> Property
prop_UnionNil1 t =
  union nil (mk t) === (mk t)

prop_UnionNil2 :: [(Key, Val)] -> Property
prop_UnionNil2 t =
  union (mk t) nil === (mk t)

prop_UnionDeleteInsert :: [(Key, Val)] -> [(Key, Val)] -> (Key, Val) -> Bool
prop_UnionDeleteInsert t t' (k, v) =
  union (delete k (mk t)) (insert k v (mk t'))
  =~=
  insert k v (union (mk t) (mk t'))

-- duplicate of prop_DeleteUnion
prop_UnionDeleteDelete :: [(Key, Val)] -> [(Key, Val)] -> Key -> Bool
prop_UnionDeleteDelete t t' k =
  union (delete k (mk t)) (delete k (mk t'))
  =~=
  delete k (union (mk t) (mk t'))

prop_UnionUnionIdem :: [(Key, Val)] -> Bool
prop_UnionUnionIdem t =
  union (mk t) (mk t) =~= (mk t)

prop_UnionUnionAssoc :: [(Key, Val)] -> [(Key, Val)] -> [(Key, Val)] -> Property
prop_UnionUnionAssoc t1 t2 t3 =
  union (union (mk t1) (mk t2)) (mk t3)
  ===
  union (mk t1) (union (mk t2) (mk t3))

prop_FindNil :: Key -> Property
prop_FindNil k =
  find k (nil :: Tree) === Nothing

prop_FindInsert :: Key -> (Key, Val) -> [(Key, Val)] -> Property
prop_FindInsert k (k', v') t =
  find k (insert k' v' (mk t))
  ===
  if k == k' then Just v' else find k (mk t)

prop_FindDelete :: Key -> Key -> [(Key, Val)] -> Property
prop_FindDelete k k' t =
  find k (delete k' (mk t))
  ===
  if k == k' then Nothing else find k (mk t)

-- duplicate of prop_UnionPost
prop_FindUnion :: Key -> [(Key, Val)] -> [(Key, Val)] -> Property
prop_FindUnion k t t' =
  find k (union (mk t) (mk t'))
  ===
  (find k (mk t) <|> find k (mk t'))

-- preservation of equivalence (the paper generates the equivalent pairs
-- with its Equivs generator; here the equivalence is a precondition)

prop_InsertPreservesEquiv :: Key -> Val -> [(Key, Val)] -> [(Key, Val)] -> Property
prop_InsertPreservesEquiv k v t t' =
  (mk t) =~= (mk t') ==>
  insert k v (mk t) =~= insert k v (mk t')

prop_DeletePreservesEquiv :: Key -> [(Key, Val)] -> [(Key, Val)] -> Property
prop_DeletePreservesEquiv k t t' =
  (mk t) =~= (mk t') ==>
  delete k (mk t) =~= delete k (mk t')

prop_UnionPreservesEquiv :: [(Key, Val)] -> [(Key, Val)] -> [(Key, Val)] -> [(Key, Val)] -> Property
prop_UnionPreservesEquiv t1 t1' t2 t2' =
  (mk t1) =~= (mk t1') ==>
  (mk t2) =~= (mk t2') ==>
  union (mk t1) (mk t2) =~= union (mk t1') (mk t2')

prop_FindPreservesEquiv :: Key -> [(Key, Val)] -> [(Key, Val)] -> Property
prop_FindPreservesEquiv k t t' =
  (mk t) =~= (mk t') ==>
  find k (mk t) === find k (mk t')

-- completeness of insertion

prop_InsertComplete :: [(Key, Val)] -> Property
prop_InsertComplete t =
  (mk t) === foldl (flip (uncurry insert)) nil (insertions (mk t))

prop_InsertCompleteForDelete :: Key -> [(Key, Val)] -> Property
prop_InsertCompleteForDelete k t =
  delete k (mk t) === foldl (flip (uncurry insert)) nil (insertions (delete k (mk t)))

prop_InsertCompleteForUnion :: [(Key, Val)] -> [(Key, Val)] -> Property
prop_InsertCompleteForUnion t t' =
  union (mk t) (mk t') === foldl (flip (uncurry insert)) nil (insertions (union (mk t) (mk t')))

-- model-based properties

prop_NilModel :: Property
prop_NilModel =
  toList (nil :: Tree) === []

prop_InsertModel :: (Key, Val) -> [(Key, Val)] -> Property
prop_InsertModel (k, v) t =
  toList (insert k v (mk t)) === insertL (k, v) (deleteKey k (toList (mk t)))

prop_DeleteModel :: Key -> [(Key, Val)] -> Property
prop_DeleteModel k t =
  toList (delete k (mk t)) === deleteKey k (toList (mk t))

prop_UnionModel :: [(Key, Val)] -> [(Key, Val)] -> Property
prop_UnionModel t t' =
  toList (union (mk t) (mk t')) === sortL (unionByFst (toList (mk t)) (toList (mk t')))

prop_FindModel :: Key -> [(Key, Val)] -> Property
prop_FindModel k t =
  find k (mk t) === lookup k (toList (mk t))
