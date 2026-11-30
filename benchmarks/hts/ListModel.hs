-- | The Data.List functions used by the model-based properties of
-- "How to Specify It!", written out (with the definitions from base) so
-- that hs2fol can translate them:
--   insertL    = Data.List.insert
--   sortL      = Data.List.sort       (on a total order any sort gives the same list)
--   unionByFst = Data.List.unionBy ((==) `on` fst)
module ListModel (deleteKey, insertL, sortL, unionByFst) where

deleteKey :: Eq k => k -> [(k, v)] -> [(k, v)]
deleteKey k = filter ((/= k) . fst)

insertL :: Ord a => a -> [a] -> [a]
insertL x [] = [x]
insertL x (y : ys) = if x <= y then x : y : ys else y : insertL x ys

sortL :: Ord a => [a] -> [a]
sortL [] = []
sortL (x : xs) = insertL x (sortL xs)

-- unionBy eq xs ys = xs ++ foldl (flip (deleteBy eq)) (nubBy eq ys) xs
unionByFst :: Eq k => [(k, v)] -> [(k, v)] -> [(k, v)]
unionByFst xs ys = xs ++ foldl (flip deleteByFst) (nubByFst ys) xs

deleteByFst :: Eq k => (k, v) -> [(k, v)] -> [(k, v)]
deleteByFst _ [] = []
deleteByFst x (y : ys) = if fst x == fst y then ys else y : deleteByFst x ys

nubByFst :: Eq k => [(k, v)] -> [(k, v)]
nubByFst [] = []
nubByFst (x : xs) = x : nubByFst (filter (\y -> fst y /= fst x) xs)
