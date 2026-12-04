/-! Scoped state effects and the reachability condition for local results. -/
namespace Flick.LocalState

inductive Effect where
  | state (region : Nat)
  | runtime
  deriving DecidableEq

def discharge (s : Nat) (effects : List Effect) : List Effect :=
  effects.filter (· != .state s)

theorem mem_discharge (s : Nat) (e : Effect) (effects : List Effect) :
    e ∈ discharge s effects ↔ e ∈ effects ∧ e ≠ .state s := by
  simp [discharge]

inductive Value where
  | scalar
  | handle (region : Nat)
  | aggregate (first rest : Value)
  | closure (captures : Value)
  | polymorphic (payload : Value)

def footprint : Value → List Nat
  | .scalar => []
  | .handle r => [r]
  | .aggregate v w => footprint v ++ footprint w
  | .closure v | .polymorphic v => footprint v

inductive Reaches (r : Nat) : Value → Prop where
  | handle : Reaches r (.handle r)
  | left : Reaches r v → Reaches r (.aggregate v w)
  | right : Reaches r w → Reaches r (.aggregate v w)
  | closure : Reaches r v → Reaches r (.closure v)
  | polymorphic : Reaches r v → Reaches r (.polymorphic v)

theorem reaches_iff (r : Nat) (v : Value) : Reaches r v ↔ r ∈ footprint v := by
  constructor
  · intro reaches
    induction reaches <;> simp_all [footprint]
  · induction v with
    | scalar => simp [footprint]
    | handle s =>
      simp only [footprint, List.mem_singleton]
      rintro rfl
      exact .handle
    | aggregate v w hv hw =>
      simp only [footprint, List.mem_append]
      exact fun both => both.elim (fun h => .left (hv h)) (fun h => .right (hw h))
    | closure v ih => exact fun h => .closure (ih h)
    | polymorphic v ih => exact fun h => .polymorphic (ih h)

/-- Every value crossing a region boundary, including writes into older
storage, must have a footprint disjoint from the closing region. -/
def canExport (r : Nat) (v : Value) : Bool := !((footprint v).contains r)

theorem export_safe (r : Nat) (v : Value) :
    canExport r v = true ↔ ¬Reaches r v := by simp [canExport, reaches_iff]

/-- A one-slot counter program. Addresses below next are already allocated. -/
structure Heap where
  next : Nat
  read : Nat → Nat

def Heap.write (h : Heap) (addr value : Nat) : Heap :=
  { h with read := fun n => if n = addr then value else h.read n }

def runCounter (h : Heap) (initial : Nat) : Nat × Heap :=
  let addr := h.next
  let h := { h with next := addr + 1 }.write addr initial
  let h := h.write addr (h.read addr + 1)
  let h := h.write addr (h.read addr + 1)
  (h.read addr, h)

theorem counter_fresh (h : Heap) (initial : Nat) :
    (runCounter h initial).1 = initial + 2 ∧
    (runCounter h initial).2.next = h.next + 1 ∧
    ∀ addr < h.next, (runCounter h initial).2.read addr = h.read addr := by
  refine ⟨by simp [runCounter, Heap.write], rfl, ?_⟩
  intro addr older
  simp [runCounter, Heap.write, Nat.ne_of_lt older]

example (h : Heap) :
    let first := runCounter h 40
    (first.1, (runCounter first.2 40).1) = (42, 42) := by
  simp [runCounter, Heap.write]

end Flick.LocalState
