-- From tip-org/benchmarks original/false/Mergesort.hs, cut after prop_merge_comm
-- (the rest uses CPP macros and is not part of the Int false properties).
module Mergesort where

import Tip

count :: Int -> [Int] -> Int
count n [] = 0
count n (x:xs)
  | x == n = succ (count n xs)
  | otherwise = count n xs

-- FLAGS: cmsort
msort :: [Int] -> [Int]
msort []  = []
msort [x] = [x]
--msort xs  = merge (msort (evens xs)) (msort (odds xs))
msort xs  = merge (msort ys) (msort zs)
  where
    (ys,zs) = splitAt (length xs `div` 2) xs

evens :: [a] -> [a]
evens [] = []
evens [x] = [x]
evens (x:_:xs) = x:evens xs

odds :: [a] -> [a]
odds [] = []
odds [_] = []
odds (_:y:xs) = y:odds xs

-- FLAGS: cmerge
merge :: [Int] -> [Int] -> [Int]
merge (x:xs) (y:ys)
    | x <= y    = x:(merge xs (y:ys))
    | otherwise = y:(merge (x:xs) ys)
merge (x:xs) [] = x:xs
merge []     [] = []
merge [] ys = ys

prop_merge_comm xs ys zs =
  merge xs ys === merge ys xs ==>
  merge xs zs === merge zs xs ==>
  merge ys zs === merge zs ys

