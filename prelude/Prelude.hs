-- The hs2fol Prelude.
--
-- This file is read by hs2fol only (it is embedded in the executable); GHC
-- uses its own Prelude.  Every definition here must agree with the
-- standard Haskell Prelude (or Test.QuickCheck), so that what the provers
-- compute is what GHC computes.  Int is primitive: its operations are the
-- prim* functions below, which have no equations; with --int-builtin they
-- are interpreted by Vampire's integer arithmetic, otherwise they stay
-- uninterpreted.  Nat (lib/Nat.hs) is the inductive alternative.
module Prelude where

infixr 0 ==>
infix 4 ===

data Bool = False | True deriving (Eq, Ord)
data Ordering = LT | EQ | GT deriving (Eq, Ord)
data Maybe a = Nothing | Just a deriving (Eq, Ord)
data Either a b = Left a | Right b deriving (Eq, Ord)

-- QuickCheck's Property: for hs2fol a property is just a Bool.
type Property = Bool

------------------------------------------------------------------------
-- Classes

class Eq a where
  (==), (/=) :: a -> a -> Bool
  x /= y = not (x == y)

class Ord a where
  compare :: a -> a -> Ordering
  (<), (<=), (>), (>=) :: a -> a -> Bool
  max, min :: a -> a -> a
  compare x y = if x == y then EQ else if x <= y then LT else GT
  x <= y = case compare x y of { GT -> False; _ -> True }
  x < y = case compare x y of { LT -> True; _ -> False }
  x > y = y < x
  x >= y = y <= x
  max x y = if x <= y then y else x
  min x y = if x <= y then x else y

class Num a where
  (+), (-), (*) :: a -> a -> a

instance Eq a => Eq [a] where
  [] == [] = True
  (x:xs) == (y:ys) = x == y && xs == ys
  _ == _ = False

instance Ord a => Ord [a] where
  compare [] [] = EQ
  compare [] (_:_) = LT
  compare (_:_) [] = GT
  compare (x:xs) (y:ys) = thenCmp (compare x y) (compare xs ys)

instance Eq () where
  () == () = True

instance (Eq a, Eq b) => Eq (a, b) where
  (a, b) == (c, d) = a == c && b == d

instance (Ord a, Ord b) => Ord (a, b) where
  compare (a, b) (c, d) = thenCmp (compare a c) (compare b d)

instance (Eq a, Eq b, Eq c) => Eq (a, b, c) where
  (a, b, c) == (d, e, f) = a == d && b == e && c == f

thenCmp :: Ordering -> Ordering -> Ordering
thenCmp EQ o = o
thenCmp LT _ = LT
thenCmp GT _ = GT

------------------------------------------------------------------------
-- Booleans and QuickCheck connectives

not :: Bool -> Bool
not True = False
not False = True

(&&) :: Bool -> Bool -> Bool
True && x = x
False && _ = False

(||) :: Bool -> Bool -> Bool
True || _ = True
False || x = x

-- QuickCheck's (==>): a false antecedent makes the test case "discarded";
-- for counterexample search this is implication.
(==>) :: Bool -> Bool -> Bool
False ==> _ = True
True ==> p = p

(===) :: Eq a => a -> a -> Bool
x === y = x == y

------------------------------------------------------------------------
-- Functions

id :: a -> a
id x = x

const :: a -> b -> a
const x _ = x

(.) :: (b -> c) -> (a -> b) -> a -> c
(.) f g x = f (g x)

flip :: (a -> b -> c) -> b -> a -> c
flip f x y = f y x

fst :: (a, b) -> a
fst (x, _) = x

snd :: (a, b) -> b
snd (_, y) = y

curry :: ((a, b) -> c) -> a -> b -> c
curry f x y = f (x, y)

uncurry :: (a -> b -> c) -> (a, b) -> c
uncurry f (x, y) = f x y

maybe :: b -> (a -> b) -> Maybe a -> b
maybe d _ Nothing = d
maybe _ f (Just x) = f x

-- (<|>) from Control.Applicative, at type Maybe
infixl 3 <|>
(<|>) :: Maybe a -> Maybe a -> Maybe a
Nothing <|> r = r
Just x <|> _ = Just x

fromMaybe :: a -> Maybe a -> a
fromMaybe d Nothing = d
fromMaybe _ (Just x) = x

either :: (a -> c) -> (b -> c) -> Either a b -> c
either f _ (Left x) = f x
either _ g (Right y) = g y

------------------------------------------------------------------------
-- Lists

map :: (a -> b) -> [a] -> [b]
map f [] = []
map f (x:xs) = f x : map f xs

filter :: (a -> Bool) -> [a] -> [a]
filter p [] = []
filter p (x:xs) = if p x then x : filter p xs else filter p xs

(++) :: [a] -> [a] -> [a]
[] ++ ys = ys
(x:xs) ++ ys = x : (xs ++ ys)

foldr :: (a -> b -> b) -> b -> [a] -> b
foldr f z [] = z
foldr f z (x:xs) = f x (foldr f z xs)

foldl :: (b -> a -> b) -> b -> [a] -> b
foldl f z [] = z
foldl f z (x:xs) = foldl f (f z x) xs

reverse :: [a] -> [a]
reverse [] = []
reverse (x:xs) = reverse xs ++ [x]

concat :: [[a]] -> [a]
concat [] = []
concat (xs:xss) = xs ++ concat xss

concatMap :: (a -> [b]) -> [a] -> [b]
concatMap f [] = []
concatMap f (x:xs) = f x ++ concatMap f xs

and :: [Bool] -> Bool
and [] = True
and (b:bs) = b && and bs

or :: [Bool] -> Bool
or [] = False
or (b:bs) = b || or bs

any :: (a -> Bool) -> [a] -> Bool
any p [] = False
any p (x:xs) = p x || any p xs

all :: (a -> Bool) -> [a] -> Bool
all p [] = True
all p (x:xs) = p x && all p xs

elem :: Eq a => a -> [a] -> Bool
elem x [] = False
elem x (y:ys) = x == y || elem x ys

notElem :: Eq a => a -> [a] -> Bool
notElem x ys = not (elem x ys)

null :: [a] -> Bool
null [] = True
null (_:_) = False

head :: [a] -> a
head (x:_) = x

tail :: [a] -> [a]
tail (_:xs) = xs

last :: [a] -> a
last [x] = x
last (_:xs) = last xs

init :: [a] -> [a]
init [x] = []
init (x:xs) = x : init xs

zip :: [a] -> [b] -> [(a, b)]
zip [] _ = []
zip (_:_) [] = []
zip (x:xs) (y:ys) = (x, y) : zip xs ys

zipWith :: (a -> b -> c) -> [a] -> [b] -> [c]
zipWith f [] _ = []
zipWith f (_:_) [] = []
zipWith f (x:xs) (y:ys) = f x y : zipWith f xs ys

unzip :: [(a, b)] -> ([a], [b])
unzip [] = ([], [])
unzip ((a, b):ps) = (a : fst (unzip ps), b : snd (unzip ps))

lookup :: Eq a => a -> [(a, b)] -> Maybe b
lookup _ [] = Nothing
lookup k ((k', v):ps) = if k == k' then Just v else lookup k ps

takeWhile :: (a -> Bool) -> [a] -> [a]
takeWhile p [] = []
takeWhile p (x:xs) = if p x then x : takeWhile p xs else []

dropWhile :: (a -> Bool) -> [a] -> [a]
dropWhile p [] = []
dropWhile p (x:xs) = if p x then dropWhile p xs else x : xs

sum :: Num a => [a] -> a
sum [] = 0
sum (x:xs) = x + sum xs

product :: Num a => [a] -> a
product [] = 1
product (x:xs) = x * product xs

maximum :: Ord a => [a] -> a
maximum [x] = x
maximum (x:xs) = max x (maximum xs)

minimum :: Ord a => [a] -> a
minimum [x] = x
minimum (x:xs) = min x (minimum xs)

------------------------------------------------------------------------
-- Int (primitive)

data Int

primEqInt, primLtInt, primLeInt :: Int -> Int -> Bool
primPlusInt, primMinusInt, primTimesInt, primDivInt, primModInt :: Int -> Int -> Int
primNegateInt :: Int -> Int

instance Eq Int where
  x == y = primEqInt x y

instance Ord Int where
  x < y = primLtInt x y
  x <= y = primLeInt x y
  compare x y = if primEqInt x y then EQ else if primLtInt x y then LT else GT

instance Num Int where
  x + y = primPlusInt x y
  x - y = primMinusInt x y
  x * y = primTimesInt x y

negate :: Int -> Int
negate x = primNegateInt x

abs :: Int -> Int
abs x = if primLtInt x 0 then primNegateInt x else x

div, mod :: Int -> Int -> Int
div x y = primDivInt x y
mod x y = primModInt x y

even, odd :: Int -> Bool
even x = primEqInt (primModInt x 2) 0
odd x = not (even x)

succ, pred :: Int -> Int
succ x = x + 1
pred x = x - 1

enumFromTo :: Int -> Int -> [Int]
enumFromTo a b = if b < a then [] else a : enumFromTo (a + 1) b

-- list functions at Int (lib/Nat.hs defines the Nat versions, which take
-- precedence when a program defines them)
length :: [a] -> Int
length [] = 0
length (_:xs) = 1 + length xs

take :: Int -> [a] -> [a]
take n xs = if n <= 0 then [] else case xs of { [] -> []; (y:ys) -> y : take (n - 1) ys }

drop :: Int -> [a] -> [a]
drop n xs = if n <= 0 then xs else case xs of { [] -> []; (_:ys) -> drop (n - 1) ys }

(!!) :: [a] -> Int -> a
(x:xs) !! n = if n == 0 then x else xs !! (n - 1)

replicate :: Int -> a -> [a]
replicate n x = if n <= 0 then [] else x : replicate (n - 1) x

splitAt :: Int -> [a] -> ([a], [a])
splitAt n xs = (take n xs, drop n xs)
