-- The chart `Editor` of `tests/run/machine/editor.fl`, run by the rules of a
-- chart, and a flat table that has the same turns.
module Flick.Chart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.List
open import Cubical.Data.Maybe
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary
open import Flick.Protocol

data Leaf : Type where
  dirty closed : Leaf

data Ask : Type where
  close : Bool → Ask
  refresh : Ask

data Internal : Type where
  save notify : Internal

data Command : Type where
  stop flush start saved notified : Command

-- A state between two microsteps: what was raised waits in its order.

Config : Type
Config = Leaf × List Internal

-- One microstep: the next leaf, what it raises and what it sends, or a
-- refusal.

Move : Type
Move = Maybe (Leaf × List Internal × List Command)

-- What is done on entering and on leaving a leaf

entry exit : Leaf → List Command
entry dirty = start ∷ []
entry closed = []
exit dirty = stop ∷ []
exit closed = []

-- From one leaf to another: leave, do the work of the rule, enter.

across : Leaf → Leaf → List Command → Move
across from to work = just (to , [] , exit from ++ work ++ entry to)

-- A rule of the leaf, and the rule around it when the leaf has none

inner outer : Leaf → Ask → Move
inner dirty (close true) = across dirty closed []
inner dirty (close false) = nothing
inner dirty refresh = across dirty dirty (flush ∷ [])
inner closed _ = nothing
outer dirty (close _) = just (dirty , save ∷ notify ∷ [] , [])
outer dirty refresh = nothing
outer closed _ = nothing

either : Move → Move → Move
either (just m) _ = just m
either nothing n = n

external : Leaf → Ask → Move
external leaf ask = either (inner leaf ask) (outer leaf ask)

internal : Leaf → Internal → Move
internal dirty save = just (dirty , [] , saved ∷ [])
internal dirty notify = just (dirty , [] , notified ∷ [])
internal closed _ = nothing

-- Everything that was raised is done before the next turn. Two internal events
-- are the most here, so two rounds are enough.

settle : ℕ → Config → List Command → Maybe (Leaf × List Command)
settle _ (leaf , []) sent = just (leaf , sent)
settle zero (_ , _ ∷ _) _ = nothing
settle (suc n) (leaf , event ∷ rest) sent = on (internal leaf event)
  where
  on : Move → Maybe (Leaf × List Command)
  on (just (next , raised , more)) = settle n (next , rest ++ raised) (sent ++ more)
  on nothing = nothing

data Refusal : Type where
  unhandled : Refusal

turn : Leaf → Ask → Decision Leaf Command Refusal
turn leaf ask = on (external leaf ask)
  where
  done : Maybe (Leaf × List Command) → Decision Leaf Command Refusal
  done (just (next , sent)) = accepted next sent
  done nothing = rejected unhandled
  on : Move → Decision Leaf Command Refusal
  on (just (next , raised , sent)) = done (settle 2 (next , raised) sent)
  on nothing = rejected unhandled

open Over Ask Command Refusal Leaf public

ended : Leaf → Bool
ended dirty = false
ended closed = true

chart : Protocol Leaf
initial chart = dirty
step chart = turn
observe chart = λ leaf → leaf
terminal chart = ended

-- The flat table, with a bit for the leaf

flat-step : Bool → Ask → Decision Bool Command Refusal
flat-step true (close false) = accepted true (saved ∷ notified ∷ [])
flat-step true (close true) = accepted false (stop ∷ [])
flat-step true refresh = accepted true (stop ∷ flush ∷ start ∷ [])
flat-step false _ = rejected unhandled

leaf-of : Bool → Leaf
leaf-of true = dirty
leaf-of false = closed

flat : Protocol Bool
initial flat = true
step flat = flat-step
observe flat = leaf-of
terminal flat = not

bits : Leaf ≃ Bool
bits = isoToEquiv (iso (λ { dirty → true ; closed → false }) leaf-of
  (λ { true → refl ; false → refl }) (λ { dirty → refl ; closed → refl }))

same-turn : (leaf : Leaf) (ask : Ask) →
  onto (equivFun bits) (turn leaf ask) ≡ flat-step (equivFun bits leaf) ask
same-turn dirty (close false) = refl
same-turn dirty (close true) = refl
same-turn dirty refresh = refl
same-turn closed (close false) = refl
same-turn closed (close true) = refl
same-turn closed refresh = refl

flat-keeps : Preserves (equivFun bits) chart flat
on-initial flat-keeps = refl
on-step flat-keeps = same-turn
on-observe flat-keeps = λ { dirty → refl ; closed → refl }
on-terminal flat-keeps = λ { dirty → refl ; closed → refl }

-- A law of the chart holds of the table: a stop is sent before its start.

stops-first : List Command → Bool
stops-first (start ∷ _) = false
stops-first (stop ∷ _) = true
stops-first (_ ∷ rest) = stops-first rest
stops-first [] = true

NeverStartsTwice : Law
NeverStartsTwice {S} P = (s : S) (ask : Ask) → stops-first (commands (step P s ask)) ≡ true

never-twice : NeverStartsTwice chart
never-twice dirty (close false) = refl
never-twice dirty (close true) = refl
never-twice dirty refresh = refl
never-twice closed (close false) = refl
never-twice closed (close true) = refl
never-twice closed refresh = refl

never-twice-flat : NeverStartsTwice flat
never-twice-flat = transfer NeverStartsTwice bits flat-keeps never-twice

-- The commands of a run, as the test of the compiler prints them

run : {S : Type} → Protocol S → S → List Ask → List (List Command)
run P s [] = []
run P s (ask ∷ rest) = commands (step P s ask) ∷ run P (next (step P s ask)) rest
  where
  next : Decision _ Command Refusal → _
  next (accepted t _) = t
  next (rejected _) = s

printed : run chart dirty (close false ∷ refresh ∷ close true ∷ refresh ∷ [])
  ≡ (saved ∷ notified ∷ []) ∷ (stop ∷ flush ∷ start ∷ []) ∷ (stop ∷ []) ∷ [] ∷ []
printed = refl

printed-flat : run flat true (close false ∷ refresh ∷ close true ∷ refresh ∷ [])
  ≡ run chart dirty (close false ∷ refresh ∷ close true ∷ refresh ∷ [])
printed-flat = refl
