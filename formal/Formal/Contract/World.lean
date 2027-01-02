import Formal.Contract.Check

/-!
# What a symbolic value stands for

A `World` gives each unknown of a path its value: an integer to a variable of the facts, a value
to a symbol. It counts them, and grows as the checker makes new ones (`World.le`): what a value
stood for it still stands for.

`Den W k v val` reads: in the world `W` the symbolic value `v` stands for `val`. The kind `k` says
what is known besides. `ranged`: each integer in it is an `Int`, which the body of a function
shows for all it computes and a clause does not. `strict`: a function in it that is no helper
computes over the integers, which is so of all a clause makes and not of what a body does.
-/

namespace Flick.Contract

open Flick.Omega Flick.FixedWidth

structure World where
  vars : Nat
  syms : Nat
  int : Nat → Int
  val : Nat → Val

/-- The unknown `Bool`s. -/
def World.bool (W : World) (id : Nat) : Bool :=
  match W.val id with
  | .bool b => b
  | _ => false

structure World.le (W V : World) : Prop where
  vars : W.vars ≤ V.vars
  syms : W.syms ≤ V.syms
  int : ∀ x < W.vars, V.int x = W.int x
  val : ∀ i < W.syms, V.val i = W.val i

theorem World.le.refl (W : World) : W.le W := ⟨Nat.le_refl _, Nat.le_refl _, by simp, by simp⟩

theorem World.le.trans {U V W : World} (h : U.le V) (h' : V.le W) : U.le W where
  vars := Nat.le_trans h.vars h'.vars
  syms := Nat.le_trans h.syms h'.syms
  int x hx := (h'.int x (Nat.lt_of_lt_of_le hx h.vars)).trans (h.int x hx)
  val i hi := (h'.val i (Nat.lt_of_lt_of_le hi h.syms)).trans (h.val i hi)

/-- The form has one value whatever unknowns are added. -/
def World.Fix (W : World) (f : Linear) : Prop := ∀ V, W.le V → f.eval V.int = f.eval W.int

theorem World.Fix.mono {W V : World} {f : Linear} (h : W.Fix f) (hle : W.le V) : V.Fix f :=
  fun U hU => (h U (hle.trans hU)).trans (h V hle).symm

/-! ## Conditions -/

def Formula.eval (W : World) : Formula → Bool
  | .tt => true
  | .ff => false
  | .atom id => W.bool id
  | .ge f => decide (0 ≤ f.eval W.int)
  | .eq f => decide (f.eval W.int = 0)
  | .not a => !a.eval W
  | .and a b => a.eval W && b.eval W
  | .or a b => a.eval W || b.eval W

def Formula.Fix (W : World) : Formula → Prop
  | .tt | .ff => True
  | .atom id => id < W.syms
  | .ge f | .eq f => W.Fix f
  | .not a => a.Fix W
  | .and a b | .or a b => a.Fix W ∧ b.Fix W

theorem Formula.Fix.mono {W V : World} (hle : W.le V) : {f : Formula} → f.Fix W → f.Fix V
  | .tt, _ | .ff, _ => trivial
  | .atom _, h => Nat.lt_of_lt_of_le h hle.syms
  | .ge _, h | .eq _, h => World.Fix.mono h hle
  | .not a, h => Formula.Fix.mono (f := a) hle h
  | .and _ _, h | .or _ _, h => ⟨h.1.mono hle, h.2.mono hle⟩

theorem Formula.eval_mono {W V : World} (hle : W.le V) :
    {f : Formula} → f.Fix W → f.eval V = f.eval W
  | .tt, _ | .ff, _ => rfl
  | .atom _, h => by simp only [Formula.eval, World.bool, hle.val _ h]
  | .ge _, h | .eq _, h => by simp only [Formula.eval, h V hle]
  | .not a, h => by simp only [Formula.eval, Formula.eval_mono (f := a) hle h]
  | .and _ _, h | .or _ _, h => by
    simp only [Formula.eval, Formula.eval_mono hle h.1, Formula.eval_mono hle h.2]

/-- The condition has the value `b`, and keeps it. -/
def Formula.Is (W : World) (f : Formula) (b : Bool) : Prop := f.eval W = b ∧ f.Fix W

theorem Formula.Is.mono {W V : World} {f : Formula} {b : Bool} (h : f.Is W b) (hle : W.le V) :
    f.Is V b := ⟨(Formula.eval_mono hle h.2).trans h.1, h.2.mono hle⟩

section
variable {W : World} {f g : Formula} {a b : Bool}

theorem Formula.Is.mkNot (h : f.Is W b) : f.mkNot.Is W (!b) := by
  obtain ⟨rfl, hf⟩ := h
  unfold Formula.mkNot
  split <;> simp_all [Formula.Is, Formula.eval, Formula.Fix]

theorem Formula.Is.mkAnd (hf : f.Is W a) (hg : g.Is W b) : (f.mkAnd g).Is W (a && b) := by
  obtain ⟨rfl, hf⟩ := hf
  obtain ⟨rfl, hg⟩ := hg
  unfold Formula.mkAnd
  split <;> simp_all [Formula.Is, Formula.eval, Formula.Fix]

theorem Formula.Is.mkOr (hf : f.Is W a) (hg : g.Is W b) : (f.mkOr g).Is W (a || b) := by
  obtain ⟨rfl, hf⟩ := hf
  obtain ⟨rfl, hg⟩ := hg
  unfold Formula.mkOr
  split <;> simp_all [Formula.Is, Formula.eval, Formula.Fix]

theorem Formula.Is.mkEq {e : Bool} (hf : f.Is W a) (hg : g.Is W b) :
    (Formula.mkEq e f g).Is W ((a == b) == e) := by
  have hnf := hf.mkNot
  have hng := hg.mkNot
  unfold Formula.mkEq
  split
  · obtain ⟨rfl, -⟩ := hf; cases e <;> cases b <;> simp_all [Formula.eval]
  · obtain ⟨rfl, -⟩ := hg; cases e <;> cases a <;> simp_all [Formula.eval]
  · obtain ⟨rfl, -⟩ := hf; cases e <;> cases b <;> simp_all [Formula.eval]
  · obtain ⟨rfl, -⟩ := hg; cases e <;> cases a <;> simp_all [Formula.eval]
  · split
    · have := (hf.mkAnd hg).mkOr (hnf.mkAnd hng)
      cases a <;> cases b <;> simp_all
    · have := (hf.mkAnd hng).mkOr (hnf.mkAnd hg)
      cases a <;> cases b <;> simp_all

end

/-! ## Values -/

structure Kind where
  ranged : Bool
  strict : Bool

/-- What a body computes. -/
abbrev Kind.body : Kind := ⟨true, false⟩
/-- What a clause computes. -/
abbrev Kind.clause : Kind := ⟨false, true⟩
/-- What both may use: an argument, a result, a field of a refined value. -/
abbrev Kind.data : Kind := ⟨true, true⟩

variable (P : Program)

mutual
def Den (W : World) (k : Kind) : Sym → Val → Prop
  | .int f, .int n => f.eval W.int = n ∧ W.Fix f ∧ (k.ranged = true → inRange 32 true n)
  | .bool b, .bool c => c = b
  | .expr f, .bool b => f.Is W b
  | .unit, .unit => True
  | .con c vs, .con d us => d = c ∧ Dens W k vs us
  | .clo h env x t, .clo a venv y s =>
    y = x ∧ s = t ∧ (k.strict = true → h = false → a = .exact) ∧
      (k.ranged = true → a.codes) ∧ DenEnv W k env venv
  | .fn f vs, .fn g us => g = f ∧ Dens W k vs us
  | .sym id ty, v => id < W.syms ∧ W.val id = v ∧ HasTy P v ty
  | _, _ => False
def Dens (W : World) (k : Kind) : List Sym → List Val → Prop
  | [], [] => True
  | v :: vs, u :: us => Den W k v u ∧ Dens W k vs us
  | _, _ => False
def DenEnv (W : World) (k : Kind) : List (Name × Sym) → List (Name × Val) → Prop
  | [], [] => True
  | (x, v) :: env, (y, u) :: venv => y = x ∧ Den W k v u ∧ DenEnv W k env venv
  | _, _ => False
end

end Flick.Contract
