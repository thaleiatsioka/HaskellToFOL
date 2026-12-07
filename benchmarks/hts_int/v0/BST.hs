-- BST.hs from rjmh/how-to-specify-it (commit 4cb45ea), the correct implementation.
-- Changes: module name, Key/Val Int (as in the paper), local length :: [a] -> Int, the Arbitrary instance moved to QC.hs.

module BST where

import Prelude hiding (length)

data BST k v = Leaf | Branch (BST k v) k v (BST k v)
  deriving (Eq, Show)

-- the operations under test
find   :: Ord k => k ->       BST k v -> Maybe v
nil    ::                                BST k v
insert :: Ord k => k -> v ->  BST k v -> BST k v
delete :: Ord k => k      ->  BST k v -> BST k v
union  :: Ord k => BST k v -> BST k v -> BST k v

-- auxiliary operations
toList :: BST k v -> [(k, v)]
keys   :: BST k v -> [k]
size   :: BST k v -> Int


valid :: Ord k => BST k v -> Bool
valid Leaf = True
valid (Branch l k _v r) =
  valid l && valid r &&
  all (<k) (keys l) && all (>k) (keys r)

keys t = map fst (toList t)

nil = Leaf

find _k Leaf = Nothing
find k (Branch l k' v r)
  | k < k'    = find k l
  | k > k'    = find k r
  | otherwise = Just v

size t = length (keys t)

insert k v Leaf = Branch Leaf k v Leaf
insert k v (Branch l k' v' r)
  | k < k'    = Branch (insert k v l) k' v' r
  | k > k'    = Branch l k' v' (insert k v r)
  | otherwise = Branch l k' v r

delete _k Leaf = Leaf
delete k (Branch l k' v' r)
  | k < k'    = Branch (delete k l) k' v' r
  | k > k'    = Branch l k' v' (delete k r)
  | otherwise = join l r

join :: BST k v -> BST k v -> BST k v
join Leaf r = r
join l Leaf = l
join (Branch l k v r) (Branch l' k' v' r') =
  Branch l k v (Branch (join r l') k' v' r')

union Leaf r = r
union l Leaf = l
union (Branch l k v r) t =
  Branch (union l (below k t)) k v (union r (above k t))

below :: Ord k => k -> BST k v -> BST k v
below _k Leaf = Leaf
below k (Branch l k' v r)
  | k <= k'   = below k l
  | otherwise = Branch l k' v (below k r)

above :: Ord k => k -> BST k v -> BST k v
above _k Leaf = Leaf
above k (Branch l k' v r)
  | k >= k'   = above k r
  | otherwise = Branch (above k l) k' v r

toList Leaf = []
toList (Branch l k v r) =
  toList l ++ [(k,v)] ++ toList r

insertions :: BST k v -> [(k, v)]
insertions Leaf = []
insertions (Branch l k v r) =
  (k,v):insertions l++insertions r

-- length at Int (hs2fol's Prelude has no length)
length :: [a] -> Int
length [] = 0
length (_:xs) = 1 + length xs
