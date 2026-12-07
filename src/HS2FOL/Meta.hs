-- | Metadata written into every generated TPTP file (as a comment), so
-- that prover answers can be mapped back to Haskell values.
module HS2FOL.Meta where

import HS2FOL.Syntax

-- | What a FOL function symbol stands for.
data SymInfo
  = SICon Name Int                 -- ^ data constructor (Haskell name, arity)
  | SIFun Name Int                 -- ^ (specialised) top-level function (Haskell name, arity)
  | SIClosure Name Int Int Bool    -- ^ partial application: name, arity, #args given, is constructor
  | SILam String [Name]            -- ^ lambda closure: source text, free variables
  | SIConst                        -- ^ untyped builder: const
  | SIId                           -- ^ untyped builder: id
  | SIInt                          -- ^ int(N): the Int with value N (an integer numeral)
  | SICase Name                    -- ^ untyped builder: case analysis
  | SIFunCode Type                 -- ^ fn_T(C): the function of type T coded by C
  | SICodeConst                    -- ^ code: const v
  | SICodeId                       -- ^ code: id
  | SICodeCase Name                -- ^ code: case analysis on the given datatype
  | SICodeCon Name                 -- ^ code: a unary constructor
  | SIAux                          -- ^ auxiliary function (case / if)
  | SIUndef                        -- ^ undefined value
  | SIApp                          -- ^ application
  deriving (Show, Read, Eq)

data Meta = Meta
  { metaProp    :: Name
  , metaModule  :: String
  , metaSource  :: FilePath
  , metaParams  :: [(Name, Type)]     -- ^ property parameters (in conjecture order)
  , metaVars    :: [String]           -- ^ conjecture variable names (TPTP)
  , metaSyms    :: [(String, SymInfo)]
  , metaTypes   :: [(String, Type)]   -- ^ types of function / closure symbols
  , metaArgs    :: [FTerm]            -- ^ the conjecture's argument terms (over metaVars)
  , metaData    :: [DataDecl]
  }
  deriving (Show, Read)

-- | First-order terms (shared by the generator and the back-mapper).
data FTerm = FVar String | FApp String [FTerm]
  deriving (Eq, Show, Read)

metaPrefix :: String
metaPrefix = "% HS2FOL-META "
