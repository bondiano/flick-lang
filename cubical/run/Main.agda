{-# OPTIONS --erased-cubical --erasure #-}
module Main where

open import Agda.Builtin.IO
open import Agda.Builtin.String
open import Agda.Builtin.Unit
open import Flick.Erased

postulate putStrLn : String → IO ⊤
{-# FOREIGN GHC import qualified Data.Text.IO as Text #-}
{-# COMPILE GHC putStrLn = Text.putStrLn #-}

say : Bool → String
say true = "true"
say false = "false"

main : IO ⊤
main = putStrLn (say (to negate true))
