import Formal.Simulation

/-!
# The uploader of `examples/traced-upload` and its machine

`Ideal` is the machine `Shop.Upload` with what surrounds it: how many renames
it asked for, whether the disk did one and whether the program is over.
`World` is `Shop.Model`: the uploader and its disk, with any number of bytes
asked for and any number of renames. `Related` is the relation that
`Formal/Simulation/Upload.lean` proves of the two.
-/

namespace Flick.Simulation.Upload

/-! ## The machine and its surroundings -/

inductive Phase where
  | writing | sealed | publishing | uncertain | published
  deriving DecidableEq, Repr

inductive Command where
  | audit
  | commit (bytes : Nat)
  deriving DecidableEq, Repr

inductive Ask where
  | append (count : Nat)
  | seal
  | publish
  deriving DecidableEq, Repr

/-- What others see of a step. A rename is known by its number. -/
inductive Seen where
  /-- The program asked, and was taken or refused, with these commands. -/
  | asked (a : Ask) (taken : Bool) (commands : List Command)
  /-- An answer to the rename `origin` is taken for one to `named`. -/
  | heard (origin named : Nat) (renamed : Bool)
  | gaveUp (attempt : Nat)
  | found (attempt : Nat) (there : Bool)
  /-- The disk did this rename. -/
  | stored (attempt : Nat)
  | removed
  deriving DecidableEq, Repr

structure Ideal where
  phase : Phase := .writing
  bytes : Nat := 0
  asked : Nat := 0
  stored : Bool := false
  over : Bool := false
  deriving DecidableEq, Repr

/-- `Upload.step`: the next phase and bytes with the commands, or a refusal. -/
def decide? (t : Ideal) : Ask → Option (Ideal × List Command)
  | .append n =>
    if t.phase = .writing ∧ 0 < n ∧ n ≤ 4 - t.bytes then some ({ t with bytes := t.bytes + n }, [])
    else none
  | .seal => if t.phase = .writing ∧ 0 < t.bytes then some ({ t with phase := .sealed }, []) else none
  | .publish =>
    if t.phase = .sealed then
      some ({ t with phase := .publishing, asked := t.asked + 1 }, [.audit, .commit t.bytes])
    else none

/-- The phase after the rename it waits for took place or did not. -/
def settled (renamed : Bool) : Phase := if renamed then .published else .sealed

/-- The step of the machine that shows `o`, if it has one. -/
def Ideal.follow (t : Ideal) : Seen → Option Ideal
  | .asked a taken commands =>
    match decide? t a with
    | some (t', wanted) => if taken ∧ commands = wanted then some t' else none
    | none => if ¬ taken ∧ commands = [] then some t else none
  | .heard origin named renamed =>
    if origin = named ∧ named = t.asked ∧ renamed = t.stored ∧ t.phase = .publishing then
      some { t with phase := settled renamed }
    else none
  | .gaveUp attempt =>
    if attempt = t.asked ∧ t.phase = .publishing then some { t with phase := .uncertain } else none
  | .found attempt there =>
    if attempt = t.asked ∧ there = t.stored ∧ t.phase = .uncertain then
      some { t with phase := settled there }
    else none
  | .stored attempt =>
    if attempt = t.asked ∧ ¬ t.stored ∧ (t.phase = .publishing ∨ t.phase = .uncertain) then
      some { t with stored := true }
    else none
  | .removed => if t.over then none else some { t with over := true }

def machine : Model Ideal Seen where
  init t := t = {}
  step t o t' := t.follow o = some t'

/-! ## The uploader and its disk -/

/-- What became of a rename that was asked for. -/
inductive Place where
  /-- Stored that it asks, and not asked yet. -/
  | intended
  | hanging
  | moved
  | missed
  | answered
  deriving DecidableEq, Repr

inductive Stage where
  | open_ | closed | waiting | lost | done
  deriving DecidableEq, Repr

structure World where
  stage : Stage := .open_
  written : Nat := 0
  /-- The renames, the last one first. -/
  places : List Place := []
  stored : Bool := false
  removed : Nat := 0
  deriving DecidableEq, Repr

inductive Action where
  | ask (a : Ask)
  /-- Of the rename `i` places before the last one. -/
  | start (i : Nat)
  | move (i : Nat)
  | miss (i : Nat)
  | answer (i : Nat)
  | timeout
  | look
  | leave
  deriving DecidableEq, Repr

inductive Code where
  | right | anyAnswer | wrongName | hastyCommand | twoEnds | silentRetry
  deriving DecidableEq, Repr

inductive Disk where
  /-- A rename that was looked for and not found never takes place. -/
  | fencing
  /-- It may still take place. -/
  | plain
  /-- It says of a rename that it took place, and did not do it. -/
  | eager
  deriving DecidableEq, Repr

/-- The number of the rename `i` places before the last one. -/
def World.number (s : World) (i : Nat) : Nat := s.places.length - i

def World.put (s : World) (i : Nat) (p : Place) : World := { s with places := s.places.set i p }

/-- A rename that the disk may still do. -/
def Place.live (p : Place) : Bool := p = .intended ∨ p = .hanging

def World.asks (s : World) : List Command := [.audit, .commit s.written]

def over (renamed : Bool) : Stage := if renamed then .done else .closed

/-- The program asks for something, and the uploader decides. -/
def ask (c : Code) (s : World) : Ask → Option Seen × World
  | .append n =>
    if s.stage = .open_ ∧ 0 < n ∧ s.written + n ≤ 4 then
      (some (.asked (.append n) true []), { s with written := s.written + n })
    else (some (.asked (.append n) false []), s)
  | .seal =>
    if s.stage = .open_ ∧ 0 < s.written then
      (some (.asked .seal true []), { s with stage := .closed })
    else (some (.asked .seal false []), s)
  | .publish =>
    if s.stage = .closed then
      (some (.asked .publish true s.asks),
        { s with stage := .waiting, places := .intended :: s.places })
    else (some (.asked .publish false (if c = .hastyCommand ∧ s.stage = .lost then s.asks else [])), s)

/-- The rename that an answer to the one `i` places back is taken for. -/
def taken (c : Code) (s : World) (i : Nat) : Option Nat :=
  if i = 0 ∧ s.stage = .waiting then
    some (if c = .wrongName then s.number 0 + 1 else s.number 0)
  else if c = .anyAnswer ∧ (s.stage = .waiting ∨ s.stage = .lost) then some (s.number 0)
  else none

def answer (c : Code) (s : World) (i : Nat) (renamed : Bool) : Option Seen × World :=
  match taken c s i with
  | some named =>
    (some (.heard (s.number i) named renamed), { s.put i .answered with stage := over renamed })
  | none => (none, s.put i .answered)

/-- What the disk does when the uploader looks for the last rename. -/
def World.fence (s : World) (d : Disk) : World :=
  if d ≠ .plain ∧ ∃ p ∈ s.places.head?, p.live then s.put 0 .missed else s

/-- The step with what is seen of it, or `none` where it cannot happen. -/
def World.act (c : Code) (d : Disk) (s : World) : Action → Option (Option Seen × World)
  | .leave =>
    if (s.stage ≠ .waiting ∧ s.stage ≠ .lost) ∧
        (s.removed = 0 ∨ (c = .twoEnds ∧ s.removed = 1)) then
      some (some .removed, { s with removed := s.removed + 1 })
    else none
  | .ask a => if s.removed = 0 then some (ask c s a) else none
  | .start i =>
    if s.removed = 0 ∧ s.places[i]? = some .intended then some (none, s.put i .hanging) else none
  | .move i =>
    if s.removed = 0 ∧ s.places[i]? = some .hanging ∧ ¬ s.stored then
      some (some (.stored (s.number i)), { s.put i .moved with stored := true })
    else none
  | .miss i =>
    if s.removed = 0 ∧ s.places[i]? = some .hanging then some (none, s.put i .missed) else none
  | .answer i =>
    if s.removed = 0 ∧ s.places[i]? = some .moved then some (answer c s i true)
    else if s.removed = 0 ∧ s.places[i]? = some .hanging ∧ d = .eager then
      some (answer c s i true)
    else if s.removed = 0 ∧ s.places[i]? = some .missed then some (answer c s i false)
    else none
  | .timeout =>
    if s.removed = 0 ∧ s.stage = .waiting then
      if c = .silentRetry then
        some (none, if s.places[0]? = some .hanging then s.put 0 .intended else s)
      else some (some (.gaveUp (s.number 0)), { s with stage := .lost })
    else none
  | .look =>
    if s.removed = 0 ∧ s.stage = .lost then
      some (some (.found (s.number 0) s.stored),
        if s.stored then { s with stage := .done } else { s.fence d with stage := .closed })
    else none

def uploader (c : Code) (d : Disk) : Machine World Seen where
  init s := s = {}
  step s o s' := ∃ a, s.act c d a = some (o, s')

/-! ## The relation -/

/-- The uploader as the machine sees it. -/
def Stage.phase : Stage → Phase
  | .open_ => .writing
  | .closed => .sealed
  | .waiting => .publishing
  | .lost => .uncertain
  | .done => .published

@[simp] theorem Stage.writing {s : Stage} : s.phase = .writing ↔ s = .open_ := by
  cases s <;> simp [Stage.phase]

@[simp] theorem Stage.sealed {s : Stage} : s.phase = .sealed ↔ s = .closed := by
  cases s <;> simp [Stage.phase]

@[simp] theorem Stage.publishing {s : Stage} : s.phase = .publishing ↔ s = .waiting := by
  cases s <;> simp [Stage.phase]

@[simp] theorem Stage.uncertain {s : Stage} : s.phase = .uncertain ↔ s = .lost := by
  cases s <;> simp [Stage.phase]

def World.project (s : World) : Ideal where
  phase := s.stage.phase
  bytes := s.written
  asked := s.places.length
  stored := s.stored
  over := s.removed != 0

/-- What the uploader keeps to, which the machine does not say: only the last
rename may still take place, and only while nobody knows; and the file is there
just when the disk said so. -/
structure World.Ok (s : World) : Prop where
  one : ∀ i p, s.places[i]? = some p → p.live → i = 0 ∧ (s.stage = .waiting ∨ s.stage = .lost)
  waiting : s.stage = .waiting →
    (s.places[0]? = some .moved ∧ s.stored) ∨
      (∃ p, s.places[0]? = some p ∧ p ≠ .moved ∧ p ≠ .answered ∧ ¬ s.stored)
  before : s.stage = .open_ ∨ s.stage = .closed → ¬ s.stored
  live : ∀ p, s.places[0]? = some p → p.live → ¬ s.stored

/-- The uploader and the machine are at the same place. -/
def Related (s : World) (t : Ideal) : Prop := t = s.project ∧ s.Ok

end Flick.Simulation.Upload
