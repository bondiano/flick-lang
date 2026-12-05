import Formal.Elab.SugarBase

/-!
# Sections elaborate to ordinary functions (elaboration.md §1.4)

A section is the function its body spells with holes for parameters: `(_2 - _1)` is
`fun a b -> b - a`, `(_.price * 0.9)` is `fun p -> p.price * 0.9`, an operator section
`(/ 10)` is `fun x -> x / 10` and `(10 /)` is `fun x -> 10 / x`. Terms here are de Bruijn, so
elaborating a section is filling its holes with variables under `n` lambdas (`elabSec`), and
two functions that differ only in the names of their parameters are one term.

`fill n d` reads a body under `d` binders of its own (the fields an arm of a `match` binds):
- the hole `_i` is the `i`-th parameter counted from the outside, `var (d + n - i)`, so a
  repeated index is one binder and different indices are different ones (`fill_hole_inj`);
- a variable of the scope around the section moves past the `n` parameters, and one the body
  binds stays (`fill_var`);
- a nested section owns its own holes, and a barrier (`fun`, `let`, `task`, `lazy`, `scope`,
  `provide`) owns none of the section's: neither refers to a parameter of this owner
  (`fill_free`), so no source name is captured and no hole escapes.

`elab_section` types a section as the function it is, with every arrow but the last pure: a
section runs nothing when it is made (`elab_section_lam`), so an operand of an operator section
and every effect, error and capture of its body stay in the body, as in its `fun`.
-/

namespace Flick.Elab

/-- The body of a section: a term of the source with the holes of one owner. A term that
binds variables of the source and is no barrier (`match`) keeps them; a barrier or a term
without holes is `plain`. -/
inductive HExp where
  | var (x : Nat)
  | meth (m : Nat)
  | const (c : Nat)
  | con (K : Nat)
  | app (f a : HExp)
  | ite (c a b : HExp)
  /-- `match e with None → n | Some y → s` -/
  | caseOpt (e n s : HExp)
  /-- `match e with K y₁ … yₖ → b | _ → r` -/
  | caseK (e : HExp) (K k : Nat) (b r : HExp)
  /-- `_i`, counted from 1; the anonymous `_` is `_1` of a section of one parameter -/
  | hole (i : Nat)
  /-- a nested section of `m` parameters, an owner of its own holes -/
  | sec (m : Nat) (b : HExp)
  /-- a barrier, or a term without holes -/
  | plain (e : Exp)

mutual
/-- The body `h` of a section of `n` parameters under `d` binders of its own. -/
def HExp.fill (n : Nat) : Nat → HExp → Exp
  | d, .var x => .var (if x < d then x else x + n)
  | _, .meth m => .meth m
  | _, .const c => .const c
  | _, .con K => .con K
  | d, .app f a => .app (f.fill n d) (a.fill n d)
  | d, .ite c a b => .ite (c.fill n d) (a.fill n d) (b.fill n d)
  | d, .caseOpt e no s => .caseOpt (e.fill n d) (no.fill n d) (s.fill n (d + 1))
  | d, .caseK e K k b r => .caseK (e.fill n d) K k (b.fill n (d + k)) (r.fill n d)
  | d, .hole i => .var (d + n - i)
  | d, .sec m b => (elabSec m b).rename (liftRn d (· + n))
  | d, .plain e => e.rename (liftRn d (· + n))

/-- The section of `n` parameters whose body is `b`: `λ_1 … λ_n. b`. -/
def elabSec (n : Nat) (b : HExp) : Exp := lams n (b.fill n 0)
end

/-- The holes of this owner in `h`. -/
def HExp.HasHole : HExp → Nat → Prop
  | .hole i, j => i = j
  | .app f a, j => f.HasHole j ∨ a.HasHole j
  | .ite c a b, j => c.HasHole j ∨ a.HasHole j ∨ b.HasHole j
  | .caseOpt e no s, j => e.HasHole j ∨ no.HasHole j ∨ s.HasHole j
  | .caseK e _ _ b r, j => e.HasHole j ∨ b.HasHole j ∨ r.HasHole j
  | _, _ => False

/-- `(op)`: `λa b. a op b` -/
def bareSec (op : HExp) : Exp := elabSec 2 (.app (.app op (.hole 1)) (.hole 2))

/-- `(op e)`: `λx. x op e`, its operand in the body -/
def rightSec (op : HExp) (e : Exp) : Exp := elabSec 1 (.app (.app op (.hole 1)) (.plain e))

/-- `(e op)`: `λx. e op x`, its operand in the body -/
def leftSec (op : HExp) (e : Exp) : Exp := elabSec 1 (.app (.app op (.plain e)) (.hole 1))

/-! ## Binding -/

theorem liftRn_add (n : Nat) : ∀ (d x : Nat),
    liftRn d (· + n) x = if x < d then x else x + n
  | 0, x => by simp [liftRn]
  | d + 1, 0 => by simp [liftRn, liftR]
  | d + 1, x + 1 => by
    simp only [liftRn, liftR, liftRn_add n d x]
    by_cases h : x < d
    · simp [h]
    · simp [h]; omega

theorem liftRn_liftRn (ρ : Nat → Nat) : ∀ (a b : Nat), liftRn a (liftRn b ρ) = liftRn (a + b) ρ
  | 0, b => by simp [liftRn]
  | a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [liftRn, liftRn_liftRn ρ a b]

/-- `_i` is the parameter `i` from the outside. -/
theorem fill_hole (n d i : Nat) : (HExp.hole i).fill n d = .var (d + n - i) := by
  simp [HExp.fill]

/-- **A repeated index is one binder; different indices are different binders.** -/
theorem fill_hole_inj {n d i j : Nat} (hi : 1 ≤ i ∧ i ≤ n) (hj : 1 ≤ j ∧ j ≤ n) :
    (HExp.hole i).fill n d = (HExp.hole j).fill n d ↔ i = j := by
  simp only [fill_hole, Exp.var.injEq]; omega

/-- A variable the body binds stays; one of the scope around moves past the parameters. -/
theorem fill_var (n d x : Nat) :
    (HExp.var x).fill n d = .var (if x < d then x else x + n) := by
  simp [HExp.fill]

/-- A renaming past `n` binders at depth `d` refers to none of them. -/
theorem free_rename_skip {n : Nat} : ∀ {e : Exp} {d z : Nat},
    (e.rename (liftRn d (· + n))).Free z → z < d ∨ d + n ≤ z := by
  intro e
  induction e with
  | var x =>
    intro d z h
    simp only [Exp.rename, Exp.Free, liftRn_add] at h
    split at h <;> omega
  | meth | const | con => intro d z h; simp [Exp.rename, Exp.Free] at h
  | app f a ihf iha =>
    intro d z h
    simp only [Exp.rename, Exp.Free] at h
    exact h.elim ihf iha
  | lam b ih =>
    intro d z h
    simp only [Exp.rename, Exp.Free] at h
    have := ih (d := d + 1) (by simpa [liftRn] using h); omega
  | let_ e b ihe ihb =>
    intro d z h
    simp only [Exp.rename, Exp.Free] at h
    rcases h with h | h
    · exact ihe h
    · have := ihb (d := d + 1) (by simpa [liftRn] using h); omega
  | letSig σ e b ihe ihb =>
    intro d z h
    simp only [Exp.rename, Exp.Free] at h
    rcases h with h | h
    · exact ihe h
    · have := ihb (d := d + 1) (by simpa [liftRn] using h); omega
  | ite c a b ihc iha ihb =>
    intro d z h
    simp only [Exp.rename, Exp.Free] at h
    rcases h with h | h | h
    · exact ihc h
    · exact iha h
    · exact ihb h
  | caseOpt e no s ihe ihn ihs =>
    intro d z h
    simp only [Exp.rename, Exp.Free] at h
    rcases h with h | h | h
    · exact ihe h
    · exact ihn h
    · have := ihs (d := d + 1) (by simpa [liftRn] using h); omega
  | caseK e K k b r ihe ihb ihr =>
    intro d z h
    simp only [Exp.rename, Exp.Free] at h
    rcases h with h | h | h
    · exact ihe h
    · rw [liftRn_liftRn] at h
      have := ihb (d := k + d) h; omega
    · exact ihr h

/-- **A parameter a filled body refers to is a hole of this owner**: what the body binds stays
below `d`, the scope around moves past the parameters, and a nested section or a barrier refers
to none of them. -/
theorem fill_free {n : Nat} : ∀ {h : HExp} {d z : Nat}, (h.fill n d).Free z →
    z < d ∨ d + n ≤ z ∨ ∃ i, h.HasHole i ∧ z = d + n - i := by
  intro h
  induction h with
  | var x =>
    intro d z hz
    simp only [HExp.fill, Exp.Free] at hz
    split at hz <;> omega
  | meth | const | con => intro d z hz; simp [HExp.fill, Exp.Free] at hz
  | app f a ihf iha =>
    intro d z hz
    simp only [HExp.fill, Exp.Free] at hz
    rcases hz with hz | hz
    · rcases ihf hz with h | h | ⟨i, hi, rfl⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨i, .inl hi, rfl⟩)
    · rcases iha hz with h | h | ⟨i, hi, rfl⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨i, .inr hi, rfl⟩)
  | ite c a b ihc iha ihb =>
    intro d z hz
    simp only [HExp.fill, Exp.Free] at hz
    rcases hz with hz | hz | hz
    · rcases ihc hz with h | h | ⟨i, hi, rfl⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨i, .inl hi, rfl⟩)
    · rcases iha hz with h | h | ⟨i, hi, rfl⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨i, .inr (.inl hi), rfl⟩)
    · rcases ihb hz with h | h | ⟨i, hi, rfl⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨i, .inr (.inr hi), rfl⟩)
  | caseOpt e no s ihe ihn ihs =>
    intro d z hz
    simp only [HExp.fill, Exp.Free] at hz
    rcases hz with hz | hz | hz
    · rcases ihe hz with h | h | ⟨i, hi, rfl⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨i, .inl hi, rfl⟩)
    · rcases ihn hz with h | h | ⟨i, hi, rfl⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨i, .inr (.inl hi), rfl⟩)
    · rcases ihs hz with h | h | ⟨i, hi, he⟩
      · exact .inl (by omega)
      · exact .inr (.inl (by omega))
      · exact .inr (.inr ⟨i, .inr (.inr hi), by omega⟩)
  | caseK e K k b r ihe ihb ihr =>
    intro d z hz
    simp only [HExp.fill, Exp.Free] at hz
    rcases hz with hz | hz | hz
    · rcases ihe hz with h | h | ⟨i, hi, rfl⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨i, .inl hi, rfl⟩)
    · rcases ihb hz with h | h | ⟨i, hi, he⟩
      · exact .inl (by omega)
      · exact .inr (.inl (by omega))
      · exact .inr (.inr ⟨i, .inr (.inl hi), by omega⟩)
    · rcases ihr hz with h | h | ⟨i, hi, rfl⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨i, .inr (.inr hi), rfl⟩)
  | hole i => intro d z hz; simp only [HExp.fill, Exp.Free] at hz; exact .inr (.inr ⟨i, rfl, hz.symm⟩)
  | sec m b _ => intro d z hz; simp only [HExp.fill] at hz; exact (free_rename_skip hz).imp_right .inl
  | plain e => intro d z hz; simp only [HExp.fill] at hz; exact (free_rename_skip hz).imp_right .inl

/-- **A nested section owns its holes**: it refers to no parameter of the section around it. -/
theorem fill_sec_free {n m d z : Nat} {b : HExp} (h : ((HExp.sec m b).fill n d).Free z) :
    z < d ∨ d + n ≤ z := by
  simp only [HExp.fill] at h; exact free_rename_skip h

/-- **A barrier owns no hole of the section around it.** -/
theorem fill_plain_free {n d z : Nat} {e : Exp} (h : ((HExp.plain e).fill n d).Free z) :
    z < d ∨ d + n ≤ z := by
  simp only [HExp.fill] at h; exact free_rename_skip h

/-- A section of `n` parameters as the parser accepts it: its holes are `_1 … _n`, each
written at least once (FLICK-S024 otherwise), so its arity is its largest index. -/
def HExp.WellFormed (n : Nat) (h : HExp) : Prop :=
  0 < n ∧ (∀ i, h.HasHole i → 1 ≤ i ∧ i ≤ n) ∧ ∀ i, 1 ≤ i → i ≤ n → h.HasHole i

theorem HExp.WellFormed.arity {n : Nat} {h : HExp} (hw : h.WellFormed n) :
    h.HasHole n ∧ ∀ i, h.HasHole i → i ≤ n :=
  ⟨hw.2.2 n hw.1 (Nat.le_refl n), fun i hi => (hw.2.1 i hi).2⟩

/-! ## Typing and stages -/

/-- `a₁ →P … →P aₙ →φ r`: the arrows before the last are pure, the last has the stage of the
body. -/
def curryAt (q : Ty) (φ : Stage) : List Ty → Ty → Ty
  | [], r => r
  | [a], r => .arr φ a r q
  | a :: a' :: as, r => .arr .P a (curryAt q φ (a' :: as) r) q

variable {P : Prog}

/-- `λp₁ … pₙ. b` at `a₁ →P … →P aₙ →φ r` where `b` is at `r` and `φ`. -/
theorem elab_lams_at {Δ r b b' q φ} : ∀ {as : List Ty} {Γ : List Scheme} {ψ : Stage},
    as ≠ [] → Elab P (as.reverse.map Scheme.mono ++ Γ) Δ b r φ b' →
    ∃ e', Elab P Γ Δ (lams as.length b) (curryAt q φ as r) ψ e'
  | [], _, _, h, _ => absurd rfl h
  | [a], Γ, ψ, _, hb => ⟨_, .lam (φ := φ) hb⟩
  | a :: a' :: as, Γ, ψ, _, hb => by
    obtain ⟨e', he⟩ := elab_lams_at (as := a' :: as) (Γ := Scheme.mono a :: Γ) (ψ := .P)
      (List.cons_ne_nil _ _) (by simpa using hb)
    exact ⟨_, .lam (φ := .P) he⟩

/-- **A section is typed as its function**: its body at `r` and `φ` under its parameters, the
section at `a₁ →P … →P aₙ →φ r` with any qualifier. -/
theorem elab_section {Γ Δ r φ q ψ b'} {as : List Ty} {b : HExp} (hne : as ≠ [])
    (hb : Elab P (as.reverse.map Scheme.mono ++ Γ) Δ (b.fill as.length 0) r φ b') :
    ∃ e', Elab P Γ Δ (elabSec as.length b) (curryAt q φ as r) ψ e' := by
  rw [elabSec]; exact elab_lams_at hne hb

/-- **Making a section runs nothing**: it elaborates to a λ, a value, whose body holds its
operands and every effect of its body. -/
theorem elab_section_lam {Γ Δ τ φ e'} {n : Nat} {b : HExp}
    (h : Elab P Γ Δ (elabSec (n + 1) b) τ φ e') : ∃ b'', e' = .lam b'' := by
  simp only [elabSec, lams] at h
  cases h with
  | allLam _ => exact ⟨_, rfl⟩
  | lam _ => exact ⟨_, rfl⟩

/-! ## Operator sections are their functions -/

theorem bareSec_eq (c : Nat) :
    bareSec (.const c) = .lam (.lam (.app (.app (.const c) (.var 1)) (.var 0))) := by
  simp [bareSec, elabSec, lams, HExp.fill]

theorem rightSec_eq (c : Nat) (e : Exp) :
    rightSec (.const c) e = .lam (.app (.app (.const c) (.var 0)) (e.rename Nat.succ)) := by
  simp [rightSec, elabSec, lams, HExp.fill, liftRn]

theorem leftSec_eq (c : Nat) (e : Exp) :
    leftSec (.const c) e = .lam (.app (.app (.const c) (e.rename Nat.succ)) (.var 0)) := by
  simp [leftSec, elabSec, lams, HExp.fill, liftRn]

end Flick.Elab
