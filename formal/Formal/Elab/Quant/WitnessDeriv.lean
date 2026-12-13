import Formal.Elab.Quant.WitnessCoherent

/-!
# Positive diamond, transitive quant-to-plain/quant-to-quant, and stacked transformer derivations
-/

namespace Flick.Elab.QuantWitness

open Flick.Elab

/-! ### Positive diamond, transitive quant-to-plain, quant-to-quant, and stacked evidence -/

/-- `BothTrans t, Monad m` context (`t = var 0`, `m = var 1`). -/
def diamondΔ : List Cn :=
  [⟨cBothTrans, [.var 0]⟩, ⟨cMonad, [.var 1]⟩]

/-- Left diamond path: `((δ₀.$LeftTrans).$Monad) δ₁`. -/
def leftDiamondDict : QDict :=
  qapps (.slot (.slot (.var 0) 0) 0) [.var 1]

/-- Right diamond path: `((δ₀.$RightTrans).$Monad) δ₁`. -/
def rightDiamondDict : QDict :=
  qapps (.slot (.slot (.var 0) 1) 0) [.var 1]

theorem leftDiamond_qcloQ :
    QCloQ witnessProg diamondΔ (.base (.slot (.var 0) 0) 0 1) qsMonadTrans := by
  have h1 : QClo witnessProg diamondΔ (.slot (.var 0) 0) ⟨cLeftTrans, [.var 0]⟩ :=
    .super (.given rfl) (by simp [QProg.plainSuper, witnessProg, witnessSupers, Cn.subst, params, Ty.subst])
  have h2 : witnessProg.quantSuper ⟨cLeftTrans, [.var 0]⟩ 0 = some qsMonadTrans := by
    simp [QProg.quantSuper, witnessProg, witnessSupers, QSpec.subst, qsMonadTrans,
      Cn.subst, liftTy, params, Ty.subst, Ty.ren]
  exact .ofPlain h1 h2

theorem rightDiamond_qcloQ :
    QCloQ witnessProg diamondΔ (.base (.slot (.var 0) 1) 0 1) qsMonadTrans := by
  have h1 : QClo witnessProg diamondΔ (.slot (.var 0) 1) ⟨cRightTrans, [.var 0]⟩ :=
    .super (.given rfl) (by simp [QProg.plainSuper, witnessProg, witnessSupers, Cn.subst, params, Ty.subst])
  have h2 : witnessProg.quantSuper ⟨cRightTrans, [.var 0]⟩ 0 = some qsMonadTrans := by
    simp [QProg.quantSuper, witnessProg, witnessSupers, QSpec.subst, qsMonadTrans,
      Cn.subst, liftTy, params, Ty.subst, Ty.ren]
  exact .ofPlain h1 h2

/-- **Positive diamond equivalence**: in `BothTrans t, Monad m`, deriving `Monad (t m)` via
`LeftTrans` vs `RightTrans` yields `QEqv`-equivalent dictionaries under every valid closing
`(θ, ρ)` (dynamic givens included). -/
theorem witness_diamond_equiv {θ : Nat → Ty} {ρ : Nat → QDict}
    (hρ : QCloses witnessProg diamondΔ θ ρ) :
    QEqv witnessProg (leftDiamondDict.subst ρ) (rightDiamondDict.subst ρ) := by
  let Q : Cn := ⟨cMonad, [.app (.var 0) (.var 1)]⟩
  have hts : QServes witnessProg Q (qsMonadTrans.instHead (fun _ => .var 1)) := by
    rw [show qsMonadTrans.instHead (fun _ => .var 1) = Q by
      simp [QSpec.instHead, qsMonadTrans, Cn.subst, Ty.subst, instQ, Q]]
    exact .refl _
  have hm : QEnt witnessProg diamondΔ (qsMonadTrans.instPremises (fun _ => .var 1)) [.var 1] := by
    rw [show qsMonadTrans.instPremises (fun _ => .var 1) = [⟨cMonad, [.var 1]⟩] by
      simp [QSpec.instPremises, qsMonadTrans, Cn.subst, Ty.subst, instQ]]
    exact .given (.given rfl) (.refl _)
  exact qdiamond_equiv witness_QCoherent hρ
    leftDiamond_qcloQ hts hm rightDiamond_qcloQ hts hm

/-- Both diamond paths in `BothTrans t, Monad m ⊩ Monad (t m)` are accepted by `StrictQEnt`
(because `LeftTrans` and `RightTrans` carry α-equivalent quantified superclasses, and no global
or structural instance overlaps `Monad (t m)` when `t` is abstract). -/
theorem witness_diamond_strict :
    StrictQEnt witnessProg diamondΔ [⟨cMonad, [.app (.var 0) (.var 1)]⟩] [leftDiamondDict] ∧
    StrictQEnt witnessProg diamondΔ [⟨cMonad, [.app (.var 0) (.var 1)]⟩] [rightDiamondDict] := by
  let Q : Cn := ⟨cMonad, [.app (.var 0) (.var 1)]⟩
  have hts : QServes witnessProg Q (qsMonadTrans.instHead (fun _ => .var 1)) := by
    rw [show qsMonadTrans.instHead (fun _ => .var 1) = Q by
      simp [QSpec.instHead, qsMonadTrans, Cn.subst, Ty.subst, instQ, Q]]
    exact .refl _
  have hclo_shape : ∀ d H, QClo witnessProg diamondΔ d H →
      (H.cls = cBothTrans ∧ H.args = [.var 0]) ∨
      (H.cls = cLeftTrans ∧ H.args = [.var 0]) ∨
      (H.cls = cRightTrans ∧ H.args = [.var 0]) ∨
      (H.cls ≤ cMonad ∧ H.args = [.var 1]) := by
    intro d H h
    induction h with
    | @given k _ hk =>
      rcases k with _ | _ | k <;> simp [diamondΔ] at hk
      · subst hk; left; exact ⟨rfl, rfl⟩
      · subst hk; right; right; right; exact ⟨by decide, rfl⟩
    | @super _ H' i S _ hs ih =>
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases i with _ | _ | i <;>
          simp [QProg.plainSuper, witnessProg, witnessSupers, h1, h2, Cn.subst, params, Ty.subst] at hs
        · subst hs; right; left; exact ⟨rfl, rfl⟩
        · subst hs; right; right; left; exact ⟨rfl, rfl⟩
      · cases i <;> simp [QProg.plainSuper, witnessProg, witnessSupers, h1] at hs
      · cases i <;> simp [QProg.plainSuper, witnessProg, witnessSupers, h1] at hs
      · rcases hcl : H'.cls with _ | _ | _ | c
        · simp [QProg.plainSuper, witnessProg, witnessSupers, hcl] at hs
        · cases i <;> simp [QProg.plainSuper, witnessProg, witnessSupers, hcl, h2,
            Cn.subst, params, Ty.subst] at hs
          subst hs; right; right; right; exact ⟨by decide, rfl⟩
        · cases i <;> simp [QProg.plainSuper, witnessProg, witnessSupers, hcl, h2,
            Cn.subst, params, Ty.subst] at hs
          subst hs; right; right; right; exact ⟨by decide, rfl⟩
        · simp only [cMonad] at h1; omega
  have hcloQ_shape : ∀ p qs, QCloQ witnessProg diamondΔ p qs →
      qs.k = 1 ∧ qs.premises = [⟨cMonad, [.var 0]⟩] ∧
      qs.head.cls ≤ cMonad ∧ qs.head.args = [.app (.var 1) (.var 0)] := by
    intro p qs h
    induction h with
    | @ofPlain d H i qs' hc hq =>
      rcases hclo_shape d H hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases i with _ | _ | i <;> simp [QProg.quantSuper, witnessProg, witnessSupers, h1] at hq
      · cases i <;> simp [QProg.quantSuper, witnessProg, witnessSupers, h1, h2,
          QSpec.subst, qsMonadTrans, Cn.subst, liftTy, params, Ty.subst, Ty.ren] at hq
        subst hq; exact ⟨rfl, rfl, by decide, rfl⟩
      · cases i <;> simp [QProg.quantSuper, witnessProg, witnessSupers, h1, h2,
          QSpec.subst, qsMonadTrans, Cn.subst, liftTy, params, Ty.subst, Ty.ren] at hq
        subst hq; exact ⟨rfl, rfl, by decide, rfl⟩
      · rcases hcl : H.cls with _ | _ | _ | c
        · simp [QProg.quantSuper, witnessProg, witnessSupers, hcl] at hq
        · cases i <;> simp [QProg.quantSuper, witnessProg, witnessSupers, hcl] at hq
        · cases i <;> simp [QProg.quantSuper, witnessProg, witnessSupers, hcl] at hq
        · simp only [cMonad] at h1; omega
    | @plainSuper p' qs' i S _ hs ih =>
      obtain ⟨hn, hp, hcl, hargs⟩ := ih
      rcases hcl' : qs'.head.cls with _ | _ | _ | c
      · simp [QProg.plainSuper, witnessProg, witnessSupers, hcl'] at hs
      · cases i <;> simp [QProg.plainSuper, witnessProg, witnessSupers, hcl', hargs,
          Cn.subst, params, Ty.subst] at hs
        subst hs; exact ⟨hn, hp, by simp only [cFunctor, cMonad]; omega, rfl⟩
      · cases i <;> simp [QProg.plainSuper, witnessProg, witnessSupers, hcl', hargs,
          Cn.subst, params, Ty.subst] at hs
        subst hs; exact ⟨hn, hp, by simp only [cApplicative, cMonad]; omega, rfl⟩
      · simp only [cMonad] at hcl; omega
    | @quantSuper p' qs' i qs₂ _ hq ih =>
      obtain ⟨_, _, hcl, _⟩ := ih
      rcases hcl' : qs'.head.cls with _ | _ | _ | c
      · simp [QProg.quantSuper, witnessProg, witnessSupers, hcl'] at hq
      · cases i <;> simp [QProg.quantSuper, witnessProg, witnessSupers, hcl'] at hq
      · cases i <;> simp [QProg.quantSuper, witnessProg, witnessSupers, hcl'] at hq
      · simp only [cMonad] at hcl; omega
  have hnoAtomic : ∀ d H, QClo witnessProg diamondΔ d H → ¬ QServes witnessProg Q H := by
    intro d H hc hs
    obtain rfl := witness_serves_eq hs
    rcases hclo_shape d Q hc with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [Q] at h2
  have hstrict : StrictQuantOk witnessProg diamondΔ Q := by
    refine ⟨?_, ?_, ?_⟩
    · intro p₁ qs₁ ts₁ p₂ qs₂ ts₂ ⟨hcq₁, hs₁⟩ ⟨hcq₂, hs₂⟩
      have hmk : ∀ p' qs' ts', QCloQ witnessProg diamondΔ p' qs' →
          QServes witnessProg Q (qs'.instHead ts') → qs' = qsMonadTrans := by
        intro p' qs' ts' hcq' hs'
        obtain ⟨hn, hp, _, hargs⟩ := hcloQ_shape p' qs' hcq'
        have hhead_cls : qs'.head.cls = cMonad := by
          have := congrArg Cn.cls (witness_serves_eq hs')
          simpa [QSpec.instHead, Cn.subst, Q] using this.symm
        cases qs' with
        | mk nv pr hd =>
          cases hd with
          | mk hc ha =>
            simp only at hn hp hhead_cls hargs
            subst hn hp hhead_cls hargs
            rfl
      rw [hmk _ _ _ hcq₁ hs₁, hmk _ _ _ hcq₂ hs₂]
      exact QSpec.AlphaEquiv.refl _
    · intro _ _ _ I ins σ _ ⟨hI, hs⟩
      have heq := witness_serves_eq hs
      rcases I with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | I <;>
        simp only [witnessProg, witnessInsts, Option.some.injEq, reduceCtorEq] at hI <;>
        subst hI <;>
        simp [Q, Ty.subst] at heq
    · intro _ _ _ _ ⟨_, _, _, _, hC, _⟩
      simp [witnessProg] at hC
  have hm : StrictQEnt witnessProg diamondΔ (qsMonadTrans.instPremises (fun _ => .var 1)) [.var 1] := by
    rw [show qsMonadTrans.instPremises (fun _ => .var 1) = [⟨cMonad, [.var 1]⟩] by
      simp [QSpec.instPremises, qsMonadTrans, Cn.subst, Ty.subst, instQ]]
    exact .given (.given rfl) (.refl _)
  exact ⟨.qgiven hnoAtomic rfl hstrict leftDiamond_qcloQ hts hm,
         .qgiven hnoAtomic rfl hstrict rightDiamond_qcloQ hts hm⟩

/-- **Transitive quantified-to-plain projection**: from `MonadTrans t, Monad m`, derive
`Functor (t m)` via `MonadTrans → Monad → Applicative → Functor` (`QCloQ.plainSuper`). -/
theorem witness_transitive_quant_to_plain :
    QEnt witnessProg [⟨cMonadTrans, [.var 0]⟩, ⟨cMonad, [.var 1]⟩]
      [⟨cFunctor, [.app (.var 0) (.var 1)]⟩]
      [.slot (.slot (qapps (.slot (.var 0) 0) [.var 1]) 0) 0] := by
  let Δ : List Cn := [⟨cMonadTrans, [.var 0]⟩, ⟨cMonad, [.var 1]⟩]
  let qsF : QSpec := ⟨1, [⟨cMonad, [.var 0]⟩], ⟨cFunctor, [.app (.var 1) (.var 0)]⟩⟩
  have hq0 : witnessProg.quantSuper ⟨cMonadTrans, [.var 0]⟩ 0 = some qsMonadTrans := by
    simp [QProg.quantSuper, witnessProg, witnessSupers, QSpec.subst, qsMonadTrans,
      Cn.subst, liftTy, params, Ty.subst, Ty.ren]
  have h0 : QCloQ witnessProg Δ (.base (.var 0) 0 1) qsMonadTrans :=
    .ofPlain (.given rfl) hq0
  have h1 : QCloQ witnessProg Δ (.super (.base (.var 0) 0 1) 0)
      ⟨1, [⟨cMonad, [.var 0]⟩], ⟨cApplicative, [.app (.var 1) (.var 0)]⟩⟩ :=
    .plainSuper h0 (by
      simp [QProg.plainSuper, witnessProg, witnessSupers, qsMonadTrans, Cn.subst, params, Ty.subst])
  have h2 : QCloQ witnessProg Δ (.super (.super (.base (.var 0) 0 1) 0) 0) qsF :=
    .plainSuper h1 (by
      simp [QProg.plainSuper, witnessProg, witnessSupers, Cn.subst, params, Ty.subst])
  have hhead : QServes witnessProg ⟨cFunctor, [.app (.var 0) (.var 1)]⟩
      (qsF.instHead (fun _ => .var 1)) := by
    rw [show qsF.instHead (fun _ => .var 1) = ⟨cFunctor, [.app (.var 0) (.var 1)]⟩ by
      simp [QSpec.instHead, qsF, Cn.subst, Ty.subst, instQ]]
    exact .refl _
  have hprem : QEnt witnessProg Δ (qsF.instPremises (fun _ => .var 1)) [.var 1] := by
    rw [show qsF.instPremises (fun _ => .var 1) = [⟨cMonad, [.var 1]⟩] by
      simp [QSpec.instPremises, qsF, Cn.subst, Ty.subst, instQ]]
    exact .given (.given rfl) (.refl _)
  exact .qgiven h2 hhead hprem

/-- **Transitive quantified-to-quantified projection**: from `MetaTrans g, MonadTrans u, Monad m`,
derive `Monad (g u m)` via `QCloQ.quantSuper` (`MetaTrans → MonadTrans → Monad`). -/
theorem witness_transitive_quant_to_quant :
    QEnt witnessProg [⟨cMetaTrans, [.var 0]⟩, ⟨cMonadTrans, [.var 1]⟩, ⟨cMonad, [.var 2]⟩]
      [⟨cMonad, [.app (.app (.var 0) (.var 1)) (.var 2)]⟩]
      [qapps (.slot (qapps (.slot (.var 0) 0) [.var 1]) 0) [.var 2]] := by
  let Δ : List Cn := [⟨cMetaTrans, [.var 0]⟩, ⟨cMonadTrans, [.var 1]⟩, ⟨cMonad, [.var 2]⟩]
  have hq1 : witnessProg.quantSuper ⟨cMetaTrans, [.var 0]⟩ 0 = some qsMetaTrans := by
    simp [QProg.quantSuper, witnessProg, witnessSupers, QSpec.subst, qsMetaTrans,
      Cn.subst, liftTy, params, Ty.subst, Ty.ren]
  have h1 : QCloQ witnessProg Δ (.base (.var 0) 0 1) qsMetaTrans :=
    .ofPlain (.given rfl) hq1
  let qs₂ : QSpec := ⟨1, [⟨cMonad, [.var 0]⟩], ⟨cMonad, [.app (.app (.var 2) (.var 1)) (.var 0)]⟩⟩
  have hq2 : witnessProg.quantSuper qsMetaTrans.head 0 = some qs₂ := by
    simp [QProg.quantSuper, witnessProg, witnessSupers, qsMetaTrans, qsMonadTrans, qs₂,
      QSpec.subst, Cn.subst, liftTy, params, Ty.subst, Ty.ren]
  have h2 := QCloQ.quantSuper h1 hq2
  let ts : Nat → Ty := fun n => match n with | 0 => .var 2 | _ => .var 1
  have hhead : QServes witnessProg ⟨cMonad, [.app (.app (.var 0) (.var 1)) (.var 2)]⟩
      ((qsMetaTrans.compose qs₂).instHead ts) := by
    rw [show (qsMetaTrans.compose qs₂).instHead ts =
        ⟨cMonad, [.app (.app (.var 0) (.var 1)) (.var 2)]⟩ by
      simp [QSpec.compose, QSpec.instHead, qsMetaTrans, qs₂, Cn.subst, Ty.subst, instQ, ts]]
    exact .refl _
  have hprem : QEnt witnessProg Δ ((qsMetaTrans.compose qs₂).instPremises ts) [.var 1, .var 2] := by
    rw [show (qsMetaTrans.compose qs₂).instPremises ts =
        [⟨cMonadTrans, [.var 1]⟩, ⟨cMonad, [.var 2]⟩] by
      simp [QSpec.compose, QSpec.instPremises, qsMetaTrans, qs₂, Cn.ren, Cn.subst,
        Ty.subst, Ty.ren, instQ, ts]]
    exact .cons (.given (.given rfl) (.refl _)) (.given (.given rfl) (.refl _))
  exact .qgiven h2 hhead hprem

/-- **Stacked transformer evidence**: from `MonadTrans t, MonadTrans u, Monad m`, derive
`Functor (t (u m))` via chained quantified elimination + transitive plain superclass projection. -/
theorem witness_stacked_transformers :
    QEnt witnessProg [⟨cMonadTrans, [.var 0]⟩, ⟨cMonadTrans, [.var 1]⟩, ⟨cMonad, [.var 2]⟩]
      [⟨cFunctor, [.app (.var 0) (.app (.var 1) (.var 2))]⟩]
      [.slot (.slot (qapps (.slot (.var 0) 0) [qapps (.slot (.var 1) 0) [.var 2]]) 0) 0] := by
  let Δ : List Cn := [⟨cMonadTrans, [.var 0]⟩, ⟨cMonadTrans, [.var 1]⟩, ⟨cMonad, [.var 2]⟩]
  let qsU : QSpec := ⟨1, [⟨cMonad, [.var 0]⟩], ⟨cMonad, [.app (.var 2) (.var 0)]⟩⟩
  have hqu : witnessProg.quantSuper ⟨cMonadTrans, [.var 1]⟩ 0 = some qsU := by
    simp [QProg.quantSuper, witnessProg, witnessSupers, QSpec.subst, qsMonadTrans, qsU,
      Cn.subst, liftTy, params, Ty.subst, Ty.ren]
  have h_u : QCloQ witnessProg Δ (.base (.var 1) 0 1) qsU :=
    .ofPlain (.given rfl) hqu
  have h_um : QEnt witnessProg Δ [⟨cMonad, [.app (.var 1) (.var 2)]⟩]
      [qapps (.slot (.var 1) 0) [.var 2]] := by
    have hh : QServes witnessProg ⟨cMonad, [.app (.var 1) (.var 2)]⟩
        (qsU.instHead (fun _ => .var 2)) := by
      rw [show qsU.instHead (fun _ => .var 2) = ⟨cMonad, [.app (.var 1) (.var 2)]⟩ by
        simp [QSpec.instHead, qsU, Cn.subst, Ty.subst, instQ]]
      exact .refl _
    have hp : QEnt witnessProg Δ (qsU.instPremises (fun _ => .var 2)) [.var 2] := by
      rw [show qsU.instPremises (fun _ => .var 2) = [⟨cMonad, [.var 2]⟩] by
        simp [QSpec.instPremises, qsU, Cn.subst, Ty.subst, instQ]]
      exact .given (.given rfl) (.refl _)
    exact .qgiven h_u hh hp
  let qsF : QSpec := ⟨1, [⟨cMonad, [.var 0]⟩], ⟨cFunctor, [.app (.var 1) (.var 0)]⟩⟩
  have hqt0 : witnessProg.quantSuper ⟨cMonadTrans, [.var 0]⟩ 0 = some qsMonadTrans := by
    simp [QProg.quantSuper, witnessProg, witnessSupers, QSpec.subst, qsMonadTrans,
      Cn.subst, liftTy, params, Ty.subst, Ty.ren]
  have h_t0 : QCloQ witnessProg Δ (.base (.var 0) 0 1) qsMonadTrans :=
    .ofPlain (.given rfl) hqt0
  have h_t1 : QCloQ witnessProg Δ (.super (.base (.var 0) 0 1) 0)
      ⟨1, [⟨cMonad, [.var 0]⟩], ⟨cApplicative, [.app (.var 1) (.var 0)]⟩⟩ :=
    .plainSuper h_t0 (by
      simp [QProg.plainSuper, witnessProg, witnessSupers, qsMonadTrans, Cn.subst, params, Ty.subst])
  have h_t2 : QCloQ witnessProg Δ (.super (.super (.base (.var 0) 0 1) 0) 0) qsF :=
    .plainSuper h_t1 (by
      simp [QProg.plainSuper, witnessProg, witnessSupers, Cn.subst, params, Ty.subst])
  have hh2 : QServes witnessProg ⟨cFunctor, [.app (.var 0) (.app (.var 1) (.var 2))]⟩
      (qsF.instHead (fun _ => .app (.var 1) (.var 2))) := by
    rw [show qsF.instHead (fun _ => .app (.var 1) (.var 2)) =
        ⟨cFunctor, [.app (.var 0) (.app (.var 1) (.var 2))]⟩ by
      simp [QSpec.instHead, qsF, Cn.subst, Ty.subst, instQ]]
    exact .refl _
  have hp2 : QEnt witnessProg Δ (qsF.instPremises (fun _ => .app (.var 1) (.var 2)))
      [qapps (.slot (.var 1) 0) [.var 2]] := by
    rw [show qsF.instPremises (fun _ => .app (.var 1) (.var 2)) =
        [⟨cMonad, [.app (.var 1) (.var 2)]⟩] by
      simp [QSpec.instPremises, qsF, Cn.subst, Ty.subst, instQ]]
    exact h_um
  exact .qgiven h_t2 hh2 hp2


end Flick.Elab.QuantWitness
