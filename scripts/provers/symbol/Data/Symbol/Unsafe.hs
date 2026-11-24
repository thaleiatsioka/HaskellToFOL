module Data.Symbol.Unsafe (Symbol(..), intern, unintern) where
import Data.IORef
import qualified Data.Map.Strict as M
import System.IO.Unsafe (unsafePerformIO)
import Control.DeepSeq
import Data.Hashable
import Data.String (IsString(..))

data Symbol = Symbol { symbolId :: {-# UNPACK #-} !Int, symbolString :: String }

instance Eq Symbol where a == b = symbolId a == symbolId b
instance Ord Symbol where compare a b = compare (symbolId a) (symbolId b)
instance Show Symbol where show = show . symbolString
instance IsString Symbol where fromString = intern
instance NFData Symbol where rnf (Symbol _ s) = rnf s
instance Hashable Symbol where hashWithSalt s = hashWithSalt s . symbolId

{-# NOINLINE table #-}
table :: IORef (M.Map String Symbol, Int)
table = unsafePerformIO (newIORef (M.empty, 0))

intern :: String -> Symbol
intern s = s `deepseq` unsafePerformIO (atomicModifyIORef' table $ \(m, n) ->
  case M.lookup s m of
    Just sym -> ((m, n), sym)
    Nothing  -> let sym = Symbol n s in ((M.insert s sym m, n+1), sym))
{-# NOINLINE intern #-}

unintern :: Symbol -> String
unintern = symbolString
