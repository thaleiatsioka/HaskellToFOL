-- | A minimal property whose prover answers are ill typed in the untyped
-- encoding (see "Ill-typed answers and the ⊥ trick" in the README).
module Null where

import Nat

-- False as soon as f y is a non-empty list.
prop_null :: (Nat -> [Nat]) -> Nat -> Bool
prop_null f y = null (f y)
