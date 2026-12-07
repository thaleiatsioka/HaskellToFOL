-- | The properties of John Hughes, "How to Specify It! A Guide to Writing
-- Properties of Pure Functions" (TFP 2019), from BSTSpec.hs in
-- rjmh/how-to-specify-it (commit 4cb45ea), adapted for hs2fol.
--
-- Changes from BSTSpec.hs:
--   * Key and Val are Int, as in the paper (Int is interpreted by Vampire's
--     arithmetic with hs2fol --int-builtin).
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
module Spec where

import Prelude hiding (length)
import Control.Applicative ((<|>))
import Test.QuickCheck ((==>), (===), Property)
import BST
import ListModel

type Key = Int
type Val = Int
type Tree = BST Key Val

-- invariant properties

prop_NilValid :: Bool
prop_NilValid = valid (nil :: Tree)

prop_InsertValid :: Key -> Val -> Tree -> Property
prop_InsertValid k v t = valid t ==> valid (insert k v t)

prop_DeleteValid :: Key -> Tree -> Property
prop_DeleteValid k t = valid t ==> valid (delete k t)

prop_UnionValid :: Tree -> Tree -> Property
prop_UnionValid t t' = valid t ==> valid t' ==> valid (union t t')

-- postcondition properties

prop_InsertPost :: Key -> Val -> Tree -> Key -> Property
prop_InsertPost k v t k' =
  valid t ==>
  find k' (insert k v t)
  ===
  if k == k' then Just v else find k' t

prop_DeletePost :: Key -> Tree -> Key -> Property
prop_DeletePost k t k' =
  valid t ==>
  find k' (delete k t)
  ===
  if k == k' then Nothing else find k' t

prop_FindPostPresent :: Key -> Val -> Tree -> Property
prop_FindPostPresent k v t =
  valid t ==> find k (insert k v t) === Just v

prop_FindPostAbsent :: Key -> Tree -> Property
prop_FindPostAbsent k t =
  valid t ==> find k (delete k t) === Nothing

prop_InsertDeleteComplete :: Key -> Tree -> Property
prop_InsertDeleteComplete k t =
  valid t ==>
  case find k t of
    Nothing -> t === delete k t
    Just v  -> t === insert k v t

prop_UnionPost :: Tree -> Tree -> Key -> Property
prop_UnionPost t t' k =
  valid t ==> valid t' ==>
  find k (union t t')
  ===
  (find k t <|> find k t')

-- metamorphic properties

prop_SizeInsert :: Key -> Val -> Tree -> Property
prop_SizeInsert k v t =
  valid t ==> size (insert k v t) >= size t

(=~=) :: BST Key Val -> BST Key Val -> Bool
t1 =~= t2 = toList t1 == toList t2

prop_InsertInsertWeak :: (Key, Val) -> (Key, Val) -> Tree -> Property
prop_InsertInsertWeak (k, v) (k', v') t =
  valid t ==>
  k /= k' ==>
    insert k v (insert k' v' t)
    =~=
    insert k' v' (insert k v t)

prop_InsertInsert :: (Key, Val) -> (Key, Val) -> Tree -> Property
prop_InsertInsert (k, v) (k', v') t =
  valid t ==>
  insert k v (insert k' v' t)
  =~=
  if k == k' then insert k v t else insert k' v' (insert k v t)

prop_InsertDeleteWeak :: (Key, Val) -> Key -> Tree -> Property
prop_InsertDeleteWeak (k, v) k' t =
  valid t ==>
  k /= k' ==>
    insert k v (delete k' t)
    =~=
    delete k' (insert k v t)

prop_InsertDelete :: (Key, Val) -> Key -> Tree -> Property
prop_InsertDelete (k, v) k' t =
  valid t ==>
  insert k v (delete k' t)
  =~=
  if k == k' then insert k v t else delete k' (insert k v t)

prop_InsertUnion :: (Key, Val) -> Tree -> Tree -> Property
prop_InsertUnion (k, v) t t' =
  valid t ==> valid t' ==>
  insert k v (union t t')
  =~=
  union (insert k v t) t'

prop_DeleteNil :: Key -> Property
prop_DeleteNil k =
  delete k nil === (nil :: Tree)

prop_DeleteInsertWeak :: Key -> (Key, Val) -> Tree -> Property
prop_DeleteInsertWeak k (k', v') t =
  valid t ==>
  k /= k' ==>
    delete k (insert k' v' t)
    =~=
    insert k' v' (delete k t)

prop_DeleteInsert :: Key -> (Key, Val) -> Tree -> Property
prop_DeleteInsert k (k', v') t =
  valid t ==>
  delete k (insert k' v' t)
  =~=
  if k == k' then delete k t else insert k' v' (delete k t)

prop_DeleteDelete :: Key -> Key -> Tree -> Property
prop_DeleteDelete k k' t =
  valid t ==>
  delete k (delete k' t)
  =~=
  delete k' (delete k t)

prop_DeleteUnion :: Key -> Tree -> Tree -> Property
prop_DeleteUnion k t t' =
  valid t ==> valid t' ==>
  delete k (union t t')
  =~=
  union (delete k t) (delete k t')

prop_UnionInsert :: Tree -> Tree -> (Key, Val) -> Property
prop_UnionInsert t t' (k, v) =
  valid t ==> valid t' ==>
  union (insert k v t) t'
  =~=
  insert k v (union t t')

prop_UnionNil1 :: Tree -> Property
prop_UnionNil1 t =
  valid t ==> union nil t === t

prop_UnionNil2 :: Tree -> Property
prop_UnionNil2 t =
  valid t ==> union t nil === t

prop_UnionDeleteInsert :: Tree -> Tree -> (Key, Val) -> Property
prop_UnionDeleteInsert t t' (k, v) =
  valid t ==> valid t' ==>
  union (delete k t) (insert k v t')
  =~=
  insert k v (union t t')

-- duplicate of prop_DeleteUnion
prop_UnionDeleteDelete :: Tree -> Tree -> Key -> Property
prop_UnionDeleteDelete t t' k =
  valid t ==> valid t' ==>
  union (delete k t) (delete k t')
  =~=
  delete k (union t t')

prop_UnionUnionIdem :: Tree -> Property
prop_UnionUnionIdem t =
  valid t ==> union t t =~= t

prop_UnionUnionAssoc :: Tree -> Tree -> Tree -> Property
prop_UnionUnionAssoc t1 t2 t3 =
  valid t1 ==> valid t2 ==> valid t3 ==>
  union (union t1 t2) t3
  ===
  union t1 (union t2 t3)

prop_FindNil :: Key -> Property
prop_FindNil k =
  find k (nil :: Tree) === Nothing

prop_FindInsert :: Key -> (Key, Val) -> Tree -> Property
prop_FindInsert k (k', v') t =
  valid t ==>
  find k (insert k' v' t)
  ===
  if k == k' then Just v' else find k t

prop_FindDelete :: Key -> Key -> Tree -> Property
prop_FindDelete k k' t =
  valid t ==>
  find k (delete k' t)
  ===
  if k == k' then Nothing else find k t

-- duplicate of prop_UnionPost
prop_FindUnion :: Key -> Tree -> Tree -> Property
prop_FindUnion k t t' =
  valid t ==> valid t' ==>
  find k (union t t')
  ===
  (find k t <|> find k t')

-- preservation of equivalence (the paper generates the equivalent pairs
-- with its Equivs generator; here the equivalence is a precondition)

prop_InsertPreservesEquiv :: Key -> Val -> Tree -> Tree -> Property
prop_InsertPreservesEquiv k v t t' =
  valid t ==> valid t' ==> t =~= t' ==>
  insert k v t =~= insert k v t'

prop_DeletePreservesEquiv :: Key -> Tree -> Tree -> Property
prop_DeletePreservesEquiv k t t' =
  valid t ==> valid t' ==> t =~= t' ==>
  delete k t =~= delete k t'

prop_UnionPreservesEquiv :: Tree -> Tree -> Tree -> Tree -> Property
prop_UnionPreservesEquiv t1 t1' t2 t2' =
  valid t1 ==> valid t1' ==> t1 =~= t1' ==>
  valid t2 ==> valid t2' ==> t2 =~= t2' ==>
  union t1 t2 =~= union t1' t2'

prop_FindPreservesEquiv :: Key -> Tree -> Tree -> Property
prop_FindPreservesEquiv k t t' =
  valid t ==> valid t' ==> t =~= t' ==>
  find k t === find k t'

-- completeness of insertion

prop_InsertComplete :: Tree -> Property
prop_InsertComplete t =
  valid t ==> t === foldl (flip (uncurry insert)) nil (insertions t)

prop_InsertCompleteForDelete :: Key -> Tree -> Property
prop_InsertCompleteForDelete k t =
  valid t ==>
  delete k t === foldl (flip (uncurry insert)) nil (insertions (delete k t))

prop_InsertCompleteForUnion :: Tree -> Tree -> Property
prop_InsertCompleteForUnion t t' =
  valid t ==> valid t' ==>
  union t t' === foldl (flip (uncurry insert)) nil (insertions (union t t'))

-- model-based properties

prop_NilModel :: Property
prop_NilModel =
  toList (nil :: Tree) === []

prop_InsertModel :: (Key, Val) -> Tree -> Property
prop_InsertModel (k, v) t =
  valid t ==> toList (insert k v t) === insertL (k, v) (deleteKey k (toList t))

prop_DeleteModel :: Key -> Tree -> Property
prop_DeleteModel k t =
  valid t ==> toList (delete k t) === deleteKey k (toList t)

prop_UnionModel :: Tree -> Tree -> Property
prop_UnionModel t t' =
  valid t ==> valid t' ==>
  toList (union t t') === sortL (unionByFst (toList t) (toList t'))

prop_FindModel :: Key -> Tree -> Property
prop_FindModel k t =
  valid t ==> find k t === lookup k (toList t)
