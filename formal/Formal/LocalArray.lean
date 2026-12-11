import Formal.LocalState

/-!
Local arrays: fixed-length storage of a `mut` block. `get` and `set` check
their index and fail with `IndexError` outside the array, and a failed `set`
leaves every element as it was. Each call allocates an array of its own, so
two calls cannot see each other's writes, and a handle cannot leave its block.
-/
namespace Flick.LocalArray

open Flick.LocalState (canExport footprint)

/-- The elements of one array: its length, fixed when it is made, and its slots. -/
structure Array (α : Type) where
  length : Nat
  slot : Nat → α

/-- `make n x`: `n` slots of `x`, none for `n` below 1. -/
def make (n : Int) (x : α) : Array α := ⟨n.toNat, fun _ => x⟩

/-- `initialize n f`: the slots `f 0`, …, `f (n - 1)`, none for `n` below 1. -/
def init (n : Int) (f : Int → α) : Array α := ⟨n.toNat, fun i => f i⟩

inductive Result (α : Type) where
  | ok (value : α)
  | indexError (index : Int) (length : Nat)
  deriving DecidableEq

def inBounds (a : Array α) (i : Int) : Prop := 0 ≤ i ∧ i < a.length

instance (a : Array α) (i : Int) : Decidable (inBounds a i) := by
  unfold inBounds; infer_instance

def get (a : Array α) (i : Int) : Result α :=
  if inBounds a i then .ok (a.slot i.toNat) else .indexError i a.length

def set (a : Array α) (i : Int) (x : α) : Result Unit × Array α :=
  if inBounds a i then
    (.ok (), { a with slot := fun j => if j = i.toNat then x else a.slot j })
  else (.indexError i a.length, a)

def toList (a : Array α) : List α := (List.range a.length).map a.slot

theorem make_length (n : Int) (x : α) : (make n x).length = n.toNat := rfl

theorem make_empty {n : Int} (h : n ≤ 0) (x : α) : (make n x).length = 0 :=
  Int.toNat_eq_zero.mpr h

theorem set_length (a : Array α) (i : Int) (x : α) : (set a i x).2.length = a.length := by
  unfold set; split <;> rfl

theorem get_set_same (a : Array α) (i : Int) (x : α) (h : inBounds a i) :
    get (set a i x).2 i = .ok x := by
  obtain ⟨low, high⟩ := h
  simp [get, set, inBounds, low, high]

theorem get_set_other (a : Array α) (i j : Int) (x : α) (hi : inBounds a i) (hj : 0 ≤ j)
    (ne : i ≠ j) : get (set a i x).2 j = get a j := by
  obtain ⟨low, high⟩ := hi
  have : j.toNat ≠ i.toNat := by omega
  simp [get, set, inBounds, low, high, this]

/-- Outside the array `set` fails with the index and the length, and every
element stays as it was. -/
theorem set_outside (a : Array α) (i : Int) (x : α) (h : ¬inBounds a i) :
    set a i x = (.indexError i a.length, a) := by
  simp [set, h]

theorem get_outside (a : Array α) (i : Int) (h : ¬inBounds a i) :
    get a i = .indexError i a.length := by
  simp [get, h]

/-- The first invalid index below the array and the first above it. -/
theorem first_invalid (a : Array α) (x : α) :
    set a (-1) x = (.indexError (-1) a.length, a) ∧
    set a a.length x = (.indexError a.length a.length, a) := by
  constructor <;> apply set_outside <;> simp [inBounds]

/-- `make` puts its one value in every slot: with two slots a `linear` or
`affine` element would be used twice, so arrays hold unrestricted ones. -/
theorem make_shares (x : α) {n : Int} (two : 2 ≤ n) :
    get (make n x) 0 = .ok x ∧ get (make n x) 1 = .ok x := by
  simp [get, make, inBounds]
  omega

/-- An array's handle reaches its block's region, so it cannot leave it. -/
theorem handle_stays (r : Nat) : canExport r (.handle r) = false := by
  simp [canExport, footprint]

/-- Arrays allocated so far; addresses below `next` are taken. -/
structure Store (α : Type) where
  next : Nat
  arrays : Nat → Array α

def Store.alloc (h : Store α) (a : Array α) : Nat × Store α :=
  (h.next, { next := h.next + 1, arrays := fun n => if n = h.next then a else h.arrays n })

def Store.update (h : Store α) (addr : Nat) (f : Array α → Array α) : Store α :=
  { h with arrays := fun n => if n = addr then f (h.arrays n) else h.arrays n }

/-- A pure function's block: four slots of 1, two writes, then the sum. -/
def runSummed (h : Store Int) : Int × Store Int :=
  let (addr, h) := h.alloc (make 4 1)
  let h := h.update addr (fun a => (set a 1 20).2)
  let h := h.update addr (fun a => (set a 3 21).2)
  ((toList (h.arrays addr)).sum, h)

theorem summed_fresh (h : Store Int) :
    (runSummed h).1 = 43 ∧ (runSummed h).2.next = h.next + 1 ∧
    ∀ addr < h.next, (runSummed h).2.arrays addr = h.arrays addr := by
  refine ⟨?_, rfl, ?_⟩
  · simp [runSummed, Store.alloc, Store.update, set, make, inBounds, toList, List.range_succ]
  · intro addr older
    simp [runSummed, Store.alloc, Store.update, Nat.ne_of_lt older]

/-- Two calls in a row: each sees only its own writes, and the second leaves
the first one's array as it was. -/
theorem summed_independent (h : Store Int) :
    let first := runSummed h
    (first.1, (runSummed first.2).1) = (43, 43) ∧
    (runSummed first.2).2.arrays h.next = first.2.arrays h.next := by
  refine ⟨?_, ?_⟩
  · simp [(summed_fresh h).1, (summed_fresh (runSummed h).2).1]
  · exact (summed_fresh (runSummed h).2).2.2 h.next (by simp [(summed_fresh h).2.1])

end Flick.LocalArray
