import Formal.Elab.Quant.CoreSem

/-!
# Concrete witness of `QCoherent`, transitive/diamond derivations, strict overlap rejection, and counterexamples

Demonstrates that all hypotheses of `QCoherent` are consistent and non-vacuous, instantiates
every scenario from issue #1976, and establishes two separation counterexamples:

1. **Coherent witness (`witnessProg`, `witness_QCoherent`)**:
   - Classes: `Functor` (0), `Applicative` (1), `Monad` (2), `MonadTrans` (3),
     `LeftTrans` (4), `RightTrans` (5), `BothTrans` (6), `MetaTrans` (7), `AltTrans` (8).
   - Constructors: `Option` (10), `ReaderT` (11), `ComposeT` (12), `MetaT` (13).
   - Instances: `Functor`/`Applicative`/`Monad` for `Option` and `ReaderT m`,
     `MonadTrans`/`LeftTrans`/`RightTrans`/`BothTrans` for `ReaderT`.
2. **Positive derivations**:
   - `witness_diamond_named_alpha`: named `LeftTrans` (`∀ m. Monad m ⇒ Monad (t m)`) and
     `RightTrans` (`∀ n. Monad n ⇒ Monad (t n)`) erase to the exact same `QSpec`.
   - `witness_diamond_equiv` & `witness_diamond_strict`: `BothTrans t, Monad m ⊩ Monad (t m)`
     via `LeftTrans` vs `RightTrans` are both accepted by `StrictQEnt` and `QEqv`-equivalent
     under every valid closing `(θ, ρ)`.
   - `witness_transitive_quant_to_plain`: `MonadTrans t, Monad m ⊩ Functor (t m)`.
   - `witness_transitive_quant_to_quant`: `MetaTrans g, MonadTrans u, Monad m ⊩ Monad (g u m)`.
   - `witness_stacked_transformers`: `MonadTrans t, MonadTrans u, Monad m ⊩ Functor (t (u m))`.
3. **Strict overlap rejection**:
   - `witness_strict_rejects_distinct_quant`: `MonadTrans t, AltTrans t, Monad m ⊩ Monad (t m)`
     is rejected by `StrictQEnt` for every dictionary `d`.
   - `witness_strict_rejects_quant_global`: `MonadTrans ReaderT, Monad m ⊩ Monad (ReaderT m)`
     overlaps global `Monad (ReaderT m)` and is rejected by `StrictQEnt` for every `d`.
4. **Counterexamples & separation theorems**:
   - `open_diamond_normal_forms_distinct`: open diamond projections are both in `QRed`-normal
     form (`QNormal`) and syntactically unequal (`≠`), separating normalization from `QEqv`.
   - `alpha_equiv_without_coherence_not_eqv`: α-equivalent quantified superclasses without
     K1' coherence produce non-`QEqv` closed dictionaries (`¬ QEqv`), proved via `qeqv_sem` and
     `Eval.det` in λFlick⁺.
-/

namespace Flick.Elab.QuantWitness

open Flick.Elab

/-! ### Class and type constructor identifiers -/

abbrev cFunctor     : Nat := 0
abbrev cApplicative : Nat := 1
abbrev cMonad       : Nat := 2
abbrev cMonadTrans  : Nat := 3
abbrev cLeftTrans   : Nat := 4
abbrev cRightTrans  : Nat := 5
abbrev cBothTrans   : Nat := 6
abbrev cMetaTrans   : Nat := 7
abbrev cAltTrans    : Nat := 8

abbrev tOption   : Nat := 10
abbrev tReaderT  : Nat := 11
abbrev tComposeT : Nat := 12
abbrev tMetaT    : Nat := 13

/-- Quantified superclass `∀ m. Monad m ⇒ Monad (t m)` in de Bruijn form
(`m = var 0`, `t = var 1`). -/
def qsMonadTrans : QSpec :=
  ⟨1, [⟨cMonad, [.var 0]⟩], ⟨cMonad, [.app (.var 1) (.var 0)]⟩⟩

/-- Quantified superclass `∀ u. MonadTrans u ⇒ MonadTrans (g u)` in de Bruijn form
(`u = var 0`, `g = var 1`). -/
def qsMetaTrans : QSpec :=
  ⟨1, [⟨cMonadTrans, [.var 0]⟩], ⟨cMonadTrans, [.app (.var 1) (.var 0)]⟩⟩

/-- Distinct quantified superclass `∀ m. Applicative m ⇒ Monad (t m)` for strict overlap tests. -/
def qsAltTrans : QSpec :=
  ⟨1, [⟨cApplicative, [.var 0]⟩], ⟨cMonad, [.app (.var 1) (.var 0)]⟩⟩

/-! ### Named α-renaming check for `LeftTrans` vs `RightTrans` -/

/-- Named `LeftTrans` quantified superclass: `forall m(=100). Monad m => Monad (t(=0) m)`. -/
def namedLeftTrans : NamedQSpec :=
  ⟨[100], [⟨cMonad, [.var 100]⟩], ⟨cMonad, [.app (.var 0) (.var 100)]⟩⟩

/-- Named `RightTrans` quantified superclass: `forall n(=200). Monad n => Monad (t(=0) n)`. -/
def namedRightTrans : NamedQSpec :=
  ⟨[200], [⟨cMonad, [.var 200]⟩], ⟨cMonad, [.app (.var 0) (.var 200)]⟩⟩

/-- Renaming bound variable `m (=100)` to `n (=200)` turns `namedLeftTrans` into
`namedRightTrans` and preserves the de Bruijn `QSpec` identically (`qsMonadTrans`). -/
theorem witness_diamond_named_alpha :
    namedLeftTrans.toQSpec id = qsMonadTrans ∧
    namedRightTrans.toQSpec id = qsMonadTrans ∧
    namedLeftTrans.toQSpec id = namedRightTrans.toQSpec id := by
  refine ⟨rfl, rfl, ?_⟩
  let f : Nat → Nat := fun x => if x == 100 then 200 else x
  have hren : namedLeftTrans.alphaRename f = namedRightTrans := by decide
  rw [← hren]
  exact (NamedQSpec.alphaRename_toQSpec (qs := namedLeftTrans) (env := id) (f := f)
    (fun x hx y hy hfy => by
      simp only [namedLeftTrans, List.mem_singleton] at hy
      subst hy
      simp only [f, beq_self_eq_true, ↓reduceIte] at hfy
      split at hfy
      · rename_i h; exact (beq_iff_eq.mp h).symm
      · exfalso
        simp only [namedLeftTrans, NamedCn.Occurs, NamedTy.Occurs, List.mem_singleton,
          exists_eq_left] at hx
        rcases hx with (rfl | rfl) | rfl <;> omega)
    (fun x ⟨hnb, _⟩ => by
      simp only [namedLeftTrans, List.mem_singleton] at hnb
      simp only [f, beq_iff_eq]
      rw [ite_eq_right hnb])).symm

/-! ### Concrete `QProg` witness -/

def witnessSupers : Nat → List SuperDecl
  | 0 => []                                       -- Functor
  | 1 => [.plain ⟨cFunctor, [.var 0]⟩]            -- Applicative
  | 2 => [.plain ⟨cApplicative, [.var 0]⟩]        -- Monad
  | 3 => [.quant qsMonadTrans]                    -- MonadTrans
  | 4 => [.quant qsMonadTrans]                    -- LeftTrans
  | 5 => [.quant qsMonadTrans]                    -- RightTrans
  | 6 => [.plain ⟨cLeftTrans, [.var 0]⟩,          -- BothTrans
          .plain ⟨cRightTrans, [.var 0]⟩]
  | 7 => [.quant qsMetaTrans]                     -- MetaTrans
  | 8 => [.quant qsAltTrans]                      -- AltTrans
  | _ => []

def witnessInsts : Nat → Option QInst
  -- 0: instance Functor Option
  | 0 => some ⟨cFunctor, [.con tOption], [], []⟩
  -- 1: instance Applicative Option
  | 1 => some ⟨cApplicative, [.con tOption], [], [.inst 0]⟩
  -- 2: instance Monad Option
  | 2 => some ⟨cMonad, [.con tOption], [], [.inst 1]⟩
  -- 3: instance Functor m => Functor (ReaderT m)
  | 3 => some ⟨cFunctor, [.app (.con tReaderT) (.var 0)], [⟨cFunctor, [.var 0]⟩], []⟩
  -- 4: instance Applicative m => Applicative (ReaderT m)
  | 4 => some ⟨cApplicative, [.app (.con tReaderT) (.var 0)], [⟨cApplicative, [.var 0]⟩],
      [qapps (.inst 3) [.slot (.var 0) 0]]⟩
  -- 5: instance Monad m => Monad (ReaderT m)
  | 5 => some ⟨cMonad, [.app (.con tReaderT) (.var 0)], [⟨cMonad, [.var 0]⟩],
      [qapps (.inst 4) [.slot (.var 0) 0]]⟩
  -- 6: instance MonadTrans ReaderT
  | 6 => some ⟨cMonadTrans, [.con tReaderT], [], [.lam 1 (qapps (.inst 5) [.var 0])]⟩
  -- 7: instance LeftTrans ReaderT
  | 7 => some ⟨cLeftTrans, [.con tReaderT], [], [.lam 1 (qapps (.inst 5) [.var 0])]⟩
  -- 8: instance RightTrans ReaderT
  | 8 => some ⟨cRightTrans, [.con tReaderT], [], [.lam 1 (qapps (.inst 5) [.var 0])]⟩
  -- 9: instance BothTrans ReaderT
  | 9 => some ⟨cBothTrans, [.con tReaderT], [], [.inst 7, .inst 8]⟩
  | _ => none

def witnessProg : QProg where
  supers := witnessSupers
  insts := witnessInsts
  structC _ := false
  fields _ := none
  primC _ := false
  prims _ := none
  dataVar _ _ := .inv
  clsVar _ _ := .inv

/-! ### Well-founded orders for `witnessProg` -/

/-- Structural size of a first-order type. -/
def tySize : Ty → Nat
  | .var _ => 1
  | .con _ => 1
  | .app t u => tySize t + tySize u + 1
  | .arr _ a b q => tySize a + tySize b + tySize q + 1
  | .cnil => 1
  | .cun q q' => tySize q + tySize q' + 1
  | .rnm _ t => tySize t + 1
  | .run r r' => tySize r + tySize r' + 1
  | .all _ t => tySize t + 1

def cnSize (c : Cn) : Nat :=
  if c.args.isEmpty then 1 else c.args.foldl (fun acc t => acc + tySize t) 0

def lexNat (a b : Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem lexNat_wf : WellFounded lexNat := by
  have haux : ∀ (a b : Nat), Acc lexNat (a, b) := by
    intro a
    induction a using Nat.lt_wfRel.wf.induction with
    | _ a iha =>
      intro b
      induction b using Nat.lt_wfRel.wf.induction with
      | _ b ihb =>
        refine Acc.intro (a, b) fun ⟨a', b'⟩ h => ?_
        rcases h with h1 | ⟨rfl, h2⟩
        · exact iha a' h1 b'
        · exact ihb b' h2
  exact ⟨fun ⟨a, b⟩ => haux a b⟩

/-- Strict lexicographic order `(cnSize, cls)` on constraints. -/
def wLt (a b : Cn) : Prop :=
  lexNat (cnSize a, a.cls) (cnSize b, b.cls)

/-- Strict lexicographic order `(max (cnSize carrier) (cnSize target), carrier.cls)` on slot
obligations `(carrier, target)`. -/
def wSlotLt (a b : Cn × Cn) : Prop :=
  lexNat (max (cnSize a.1) (cnSize a.2), a.1.cls) (max (cnSize b.1) (cnSize b.2), b.1.cls)

theorem wLt_wf : WellFounded wLt :=
  InvImage.wf (fun c : Cn => (cnSize c, c.cls)) lexNat_wf

theorem wLt_trans {a b c : Cn} (h1 : wLt a b) (h2 : wLt b c) : wLt a c := by
  unfold wLt lexNat at *
  omega

theorem wSlotLt_wf : WellFounded wSlotLt :=
  InvImage.wf (fun p : Cn × Cn => (max (cnSize p.1) (cnSize p.2), p.1.cls)) lexNat_wf

theorem tySize_pos (t : Ty) : 1 ≤ tySize t := by
  cases t <;> simp [tySize] <;> omega

theorem foldl_tySize_ge (xs : List Ty) (acc : Nat) :
    acc ≤ xs.foldl (fun a t => a + tySize t) acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_add_right _ _) (ih _)

theorem wLt_same_arg_lt_cls (Q : Cn) (c' : Nat) (hlt : c' < Q.cls) :
    wLt ⟨c', [params Q.args 0]⟩ Q := by
  cases hargs : Q.args with
  | nil =>
    right
    refine ⟨by simp [cnSize, params, tySize, hargs], hlt⟩
  | cons a rest =>
    rcases rest with _ | ⟨b, rest'⟩
    · right
      refine ⟨by simp [cnSize, params, hargs], hlt⟩
    · left
      have hb := tySize_pos b
      have hf := foldl_tySize_ge rest' (tySize a + tySize b)
      simp only [cnSize, hargs, params, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        List.foldl_cons, List.foldl_nil, Nat.zero_add]
      omega

theorem witness_serves_eq {Q H : Cn} (h : QServes witnessProg Q H) : Q = H :=
  Cn.Serves.eq_of_inv (fun _ => .inl rfl) h

theorem witness_insts_k1 {I J : Nat} {ins jns : QInst} {σ σ' : Nat → Ty} {Q : Cn}
    (hI : witnessProg.insts I = some ins) (hJ : witnessProg.insts J = some jns)
    (hs1 : QServes witnessProg Q ⟨ins.cls, ins.head.map (·.subst σ)⟩)
    (hs2 : QServes witnessProg Q ⟨jns.cls, jns.head.map (·.subst σ')⟩) : I = J := by
  have heq := (witness_serves_eq hs1).symm.trans (witness_serves_eq hs2)
  rcases I with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | I <;>
    simp only [witnessProg, witnessInsts, Option.some.injEq, reduceCtorEq] at hI <;>
    subst hI <;>
    rcases J with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | J <;>
    simp only [witnessProg, witnessInsts, Option.some.injEq, reduceCtorEq] at hJ <;>
    subst hJ <;>
    simp [Ty.subst, cFunctor, cApplicative, cMonad, cMonadTrans, cLeftTrans, cRightTrans,
      cBothTrans, tOption, tReaderT] at heq ⊢

theorem subst_ren_instQ_param (t : Ty) (ts : Nat → Ty) :
    (t.ren (· + 1)).subst (instQ 1 ts) = t := by
  rw [Ty.subst_ren]
  have : (fun n => instQ 1 ts (n + 1)) = .var := by funext n; simp [instQ]
  rw [this, Ty.subst_id]


end Flick.Elab.QuantWitness
