-- | The paper's generator, as a function: a tree is built by inserting a
-- list of key/value pairs into the empty tree.  genInsert is a copy of the
-- *correct* insert (v0/BST.hs), so the trees are valid BSTs whichever bug
-- the variant has (as with the QuickCheck custom generator in QC.hs).
module Gen (mk) where

import BST

mk :: Ord k => [(k, v)] -> BST k v
mk = foldr (uncurry genInsert) Leaf

genInsert :: Ord k => k -> v -> BST k v -> BST k v
genInsert k v Leaf = Branch Leaf k v Leaf
genInsert k v (Branch l k' v' r)
  | k < k' = Branch (genInsert k v l) k' v' r
  | k > k' = Branch l k' v' (genInsert k v r)
  | otherwise = Branch l k' v r
