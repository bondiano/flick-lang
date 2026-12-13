import Formal.Elab.Quant.WitnessDeriv

/-!
# Strict overlap rejections, normalization-vs-equivalence separation, and incoherence counterexample
-/

namespace Flick.Elab.QuantWitness

open Flick.Elab

/-! ### Strict overlap rejection witnesses -/

/-- **Strict rejection of distinct overlapping quantified givens**:
`MonadTrans t` (`∀ m. Monad m ⇒ Monad (t m)`) and `AltTrans t` (`∀ m. Applicative m ⇒ Monad (t m)`)
both match `Monad (t m)`, are NOT α-equivalent, and are rejected by `StrictQEnt`. -/
theorem witness_strict_rejects_distinct_quant :
    ∀ d, ¬ StrictQEnt witnessProg
      [⟨cMonadTrans, [.var 0]⟩, ⟨cAltTrans, [.var 0]⟩, ⟨cMonad, [.var 1]⟩]
      [⟨cMonad, [.app (.var 0) (.var 1)]⟩] [d] := by
  let Δ : List Cn := [⟨cMonadTrans, [.var 0]⟩, ⟨cAltTrans, [.var 0]⟩, ⟨cMonad, [.var 1]⟩]
  let Q : Cn := ⟨cMonad, [.app (.var 0) (.var 1)]⟩
  have hnoAtomic : ∀ d H, QClo witnessProg Δ d H → ¬ QServes witnessProg Q H := by
    intro d H hc hs
    obtain rfl := witness_serves_eq hs
    have hbound : ∀ d₀ H₀, QClo witnessProg Δ d₀ H₀ →
        H₀.cls = cMonadTrans ∨ H₀.cls = cAltTrans ∨
        (H₀.cls ≤ cMonad ∧ H₀.args = [.var 1]) := by
      intro d₀ H₀ h
      induction h with
      | @given k _ hk =>
        rcases k with _ | _ | _ | k <;> simp [Δ] at hk <;> (subst hk; simp)
      | @super _ H' i _ _ hs_step ih =>
        rcases ih with h1 | h1 | ⟨h1, h2⟩
        · cases i <;> simp [QProg.plainSuper, witnessProg, witnessSupers, h1] at hs_step
        · cases i <;> simp [QProg.plainSuper, witnessProg, witnessSupers, h1] at hs_step
        · rcases hcl : H'.cls with _ | _ | _ | c
          · simp [QProg.plainSuper, witnessProg, witnessSupers, hcl] at hs_step
          · cases i <;> simp [QProg.plainSuper, witnessProg, witnessSupers, hcl,
              Cn.subst, params, Ty.subst, h2] at hs_step
            subst hs_step; right; right; exact ⟨by decide, rfl⟩
          · cases i <;> simp [QProg.plainSuper, witnessProg, witnessSupers, hcl,
              Cn.subst, params, Ty.subst, h2] at hs_step
            subst hs_step; right; right; exact ⟨by decide, rfl⟩
          · simp only [cMonad] at h1; omega
    rcases hbound d Q hc with h1 | h1 | ⟨_, h2⟩
    · simp [Q, cMonad, cMonadTrans] at h1
    · simp [Q, cMonad, cAltTrans] at h1
    · simp [Q] at h2
  have hq1 : witnessProg.quantSuper ⟨cMonadTrans, [.var 0]⟩ 0 = some qsMonadTrans := by
    simp [QProg.quantSuper, witnessProg, witnessSupers, QSpec.subst, qsMonadTrans,
      Cn.subst, liftTy, params, Ty.subst, Ty.ren]
  have hm1 : QuantMatch witnessProg Δ Q (.base (.var 0) 0 1) qsMonadTrans (fun _ => .var 1) := by
    refine ⟨.ofPlain (.given rfl) hq1, ?_⟩
    rw [show qsMonadTrans.instHead (fun _ => .var 1) = Q by
      simp [QSpec.instHead, qsMonadTrans, Cn.subst, Ty.subst, instQ, Q]]
    exact .refl _
  have hq2 : witnessProg.quantSuper ⟨cAltTrans, [.var 0]⟩ 0 = some qsAltTrans := by
    simp [QProg.quantSuper, witnessProg, witnessSupers, QSpec.subst, qsAltTrans,
      Cn.subst, liftTy, params, Ty.subst, Ty.ren]
  have hm2 : QuantMatch witnessProg Δ Q (.base (.var 1) 0 1) qsAltTrans (fun _ => .var 1) := by
    refine ⟨.ofPlain (.given rfl) hq2, ?_⟩
    rw [show qsAltTrans.instHead (fun _ => .var 1) = Q by
      simp [QSpec.instHead, qsAltTrans, Cn.subst, Ty.subst, instQ, Q]]
    exact .refl _
  have hne : ¬ qsMonadTrans.AlphaEquiv qsAltTrans := by
    rintro ⟨_, π, _, _, _, _, _, _, _, hps, _⟩
    simp [qsMonadTrans, qsAltTrans, Cn.ren] at hps
  exact strict_rejects_distinct_quant_overlap hnoAtomic rfl hm1 hm2 hne

/-- **Strict rejection of quantified-vs-global overlap**:
`MonadTrans ReaderT` overlaps global instance `5` (`Monad m => Monad (ReaderT m)`), so
`StrictQEnt` rejects `Monad (ReaderT m)` for every dictionary `d`. -/
theorem witness_strict_rejects_quant_global :
    ∀ d, ¬ StrictQEnt witnessProg
      [⟨cMonadTrans, [.con tReaderT]⟩, ⟨cMonad, [.var 0]⟩]
      [⟨cMonad, [.app (.con tReaderT) (.var 0)]⟩] [d] := by
  let Δ : List Cn := [⟨cMonadTrans, [.con tReaderT]⟩, ⟨cMonad, [.var 0]⟩]
  let Q : Cn := ⟨cMonad, [.app (.con tReaderT) (.var 0)]⟩
  have hnoAtomic : ∀ d H, QClo witnessProg Δ d H → ¬ QServes witnessProg Q H := by
    intro d H hc hs
    obtain rfl := witness_serves_eq hs
    have hbound : ∀ d₀ H₀, QClo witnessProg Δ d₀ H₀ →
        H₀.cls = cMonadTrans ∨ (H₀.cls ≤ cMonad ∧ H₀.args = [.var 0]) := by
      intro d₀ H₀ h
      induction h with
      | @given k _ hk =>
        rcases k with _ | _ | k <;> simp [Δ] at hk <;> (subst hk; simp)
      | @super _ H' i _ _ hs_step ih =>
        rcases ih with h1 | ⟨h1, h2⟩
        · cases i <;> simp [QProg.plainSuper, witnessProg, witnessSupers, h1] at hs_step
        · rcases hcl : H'.cls with _ | _ | _ | c
          · simp [QProg.plainSuper, witnessProg, witnessSupers, hcl] at hs_step
          · cases i <;> simp [QProg.plainSuper, witnessProg, witnessSupers, hcl,
              Cn.subst, params, Ty.subst, h2] at hs_step
            subst hs_step; right; exact ⟨by decide, rfl⟩
          · cases i <;> simp [QProg.plainSuper, witnessProg, witnessSupers, hcl,
              Cn.subst, params, Ty.subst, h2] at hs_step
            subst hs_step; right; exact ⟨by decide, rfl⟩
          · simp only [cMonad] at h1; omega
    rcases hbound d Q hc with h1 | ⟨_, h2⟩
    · simp [Q, cMonad, cMonadTrans] at h1
    · simp [Q] at h2
  let qsRT : QSpec := ⟨1, [⟨cMonad, [.var 0]⟩], ⟨cMonad, [.app (.con tReaderT) (.var 0)]⟩⟩
  have hqrt : witnessProg.quantSuper ⟨cMonadTrans, [.con tReaderT]⟩ 0 = some qsRT := by
    simp [QProg.quantSuper, witnessProg, witnessSupers, QSpec.subst, qsMonadTrans, qsRT,
      Cn.subst, liftTy, params, Ty.subst, Ty.ren]
  have hmq : QuantMatch witnessProg Δ Q (.base (.var 0) 0 1) qsRT (fun _ => .var 0) := by
    refine ⟨.ofPlain (.given rfl) hqrt, ?_⟩
    rw [show qsRT.instHead (fun _ => .var 0) = Q by
      simp [QSpec.instHead, qsRT, Cn.subst, Ty.subst, instQ, Q]]
    exact .refl _
  have hmi : InstMatch witnessProg Q 5
      ⟨cMonad, [.app (.con tReaderT) (.var 0)], [⟨cMonad, [.var 0]⟩],
        [qapps (.inst 4) [.slot (.var 0) 0]]⟩ .var := by
    refine ⟨rfl, ?_⟩
    rw [show (⟨cMonad, [Ty.app (Ty.con tReaderT) (Ty.var 0)].map (·.subst .var)⟩ : Cn) = Q by
      simp [Ty.subst, Q]]
    exact .refl _
  exact strict_rejects_quant_global_overlap hnoAtomic rfl hmq hmi

/-! ### Counterexamples and separation theorems -/

/-- Head spine of a `QDict` (peeling off all outer `.ap` applications). -/
def qhead : QDict → QDict
  | .ap f _ => qhead f
  | d => d

theorem qhead_qapps (f : QDict) (es : List QDict) : qhead (qapps f es) = qhead f := by
  induction es generalizing f with
  | nil => rfl
  | cons e es ih => exact ih (.ap f e)

theorem qred_var_false (P : QProg) (k : Nat) (d' : QDict) (h : QRed P (.var k) d') : False := by
  generalize hx : QDict.var k = x at h
  cases h with
  | beta _ _ _ =>
    have := congrArg qhead hx; simp [qhead_qapps, qhead] at this
  | instSlot _ _ _ _ => cases hx
  | quantInstSlot _ _ _ _ _ _ =>
    have := congrArg qhead hx; simp [qhead_qapps, qhead] at this
  | strctSlot _ _ _ _ => cases hx
  | slot _ => cases hx
  | apL _ => cases hx
  | apR _ => cases hx

/-- **Normalization ≠ dictionary equivalence**: the two open diamond derivations
`leftDiamondDict = ((δ₀.$0).$0) δ₁` and `rightDiamondDict = ((δ₀.$1).$0) δ₁` are BOTH
already in `QRed`-normal form (`QNormal`) and syntactically unequal (`≠`), yet become
`QEqv`-equivalent after any valid closing substitution `QCloses` (`witness_diamond_equiv`). -/
theorem open_diamond_normal_forms_distinct :
    QNormal witnessProg leftDiamondDict ∧
    QNormal witnessProg rightDiamondDict ∧
    leftDiamondDict ≠ rightDiamondDict := by
  have hslot_var : ∀ (i : Nat), QNormal witnessProg (.slot (.var 0) i) := by
    intro i d' h
    generalize hx : QDict.slot (.var 0) i = x at h
    cases h with
    | beta _ _ _ =>
      have := congrArg qhead hx; simp [qhead_qapps, qhead] at this
    | instSlot _ _ _ _ =>
      have h1 : QDict.var 0 = qapps _ _ := (QDict.slot.inj hx).1
      have := congrArg qhead h1; simp [qhead_qapps, qhead] at this
    | quantInstSlot _ _ _ _ _ _ =>
      have := congrArg qhead hx; simp [qhead_qapps, qhead] at this
      have := congrArg qhead this.1; simp [qhead_qapps, qhead] at this
    | strctSlot hC _ _ _ => simp [witnessProg] at hC
    | slot hr => cases hx; exact qred_var_false _ _ _ hr
    | apL _ => cases hx
    | apR _ => cases hx
  have hslot2 : ∀ (i : Nat), QNormal witnessProg (.slot (.slot (.var 0) i) 0) := by
    intro i d' h
    generalize hx : QDict.slot (.slot (.var 0) i) 0 = x at h
    cases h with
    | beta _ _ _ =>
      have := congrArg qhead hx; simp [qhead_qapps, qhead] at this
    | instSlot _ _ _ _ =>
      have h1 : QDict.slot (.var 0) i = qapps _ _ := (QDict.slot.inj hx).1
      have := congrArg qhead h1; simp [qhead_qapps, qhead] at this
    | quantInstSlot _ _ _ _ _ _ =>
      have := congrArg qhead hx; simp [qhead_qapps, qhead] at this
      have := congrArg qhead this.1; simp [qhead_qapps, qhead] at this
    | strctSlot hC _ _ _ => simp [witnessProg] at hC
    | slot hr => cases hx; exact hslot_var i _ hr
    | apL _ => cases hx
    | apR _ => cases hx
  have happ : ∀ (i : Nat), QNormal witnessProg (qapps (.slot (.slot (.var 0) i) 0) [.var 1]) := by
    intro i d' h
    dsimp [qapps] at h
    generalize hx : QDict.ap (.slot (.slot (.var 0) i) 0) (.var 1) = x at h
    cases h with
    | beta _ _ _ =>
      have := congrArg qhead hx; simp [qhead_qapps, qhead] at this
    | instSlot _ _ _ _ => cases hx
    | quantInstSlot _ _ _ _ _ _ =>
      have := congrArg qhead hx; simp [qhead_qapps, qhead] at this
      have := congrArg qhead this.1; simp [qhead_qapps, qhead] at this
    | strctSlot _ _ _ _ => cases hx
    | slot _ => cases hx
    | apL hr => cases hx; exact hslot2 i _ hr
    | apR hr => cases hx; exact qred_var_false _ _ _ hr
  refine ⟨happ 0, happ 1, ?_⟩
  decide

/-! ### Counterexample: α-equivalent quantified superclasses WITHOUT K1' coherence are NOT `QEqv` -/

/-- Counterexample program where `LeftTrans` and `RightTrans` have α-equivalent (in fact
identical) quantified superclasses `∀ m. Monad m ⇒ Monad (t m)`, yet K1' is violated:
instances `1` and `2` are TWO DISTINCT overlapping `Monad (ReaderT m)` instances, and
`LeftTrans ReaderT` selects instance `1` while `RightTrans ReaderT` selects instance `2`. -/
def incoherentInsts : Nat → Option QInst
  | 0 => some ⟨cMonad, [.con tOption], [], []⟩
  | 1 => some ⟨cMonad, [.app (.con tReaderT) (.var 0)], [⟨cMonad, [.var 0]⟩], []⟩
  | 2 => some ⟨cMonad, [.app (.con tReaderT) (.var 0)], [⟨cMonad, [.var 0]⟩], []⟩
  | 3 => some ⟨cLeftTrans, [.con tReaderT], [], [.lam 1 (qapps (.inst 1) [.var 0])]⟩
  | 4 => some ⟨cRightTrans, [.con tReaderT], [], [.lam 1 (qapps (.inst 2) [.var 0])]⟩
  | 5 => some ⟨cBothTrans, [.con tReaderT], [], [.inst 3, .inst 4]⟩
  | _ => none

def incoherentProg : QProg where
  supers := witnessSupers
  insts := incoherentInsts
  structC _ := false
  fields _ := none
  primC _ := false
  prims _ := none

/-- Concrete `Names` for realizing `incoherentProg` in λFlick⁺. -/
def incNames : Names where
  con n := s!"T{n}"
  cls c _ := c
  meth n := s!"m{n}"
  slot n := s!"s{n}"
  inst := id
  const := id
  strct _ _ := 0
  prim _ _ := 0
  some := "Some"
  ctor n := s!"C{n}"
  errors := "Errors"

/-- Concrete λFlick⁺ `Roots` realizing `incoherentProg`:
instance `1` carries method tag `.ctor "C1"` on label `"m"`, while overlapping instance `2`
carries method tag `.ctor "C2"` on label `"m"`. -/
def incRoot : Roots where
  svc _ := none
  glob
    | 0 => some (.drec cMonad .rnil)
    | 1 => some (lamsC 1 (.drec cMonad (.rcons "m" (.ctor "C1") .rnil)))
    | 2 => some (lamsC 1 (.drec cMonad (.rcons "m" (.ctor "C2") .rnil)))
    | 3 => some (.drec cLeftTrans
        (.rcons "s0" (lamsC 1 (.app (.glob 1) (.var 0))) .rnil))
    | 4 => some (.drec cRightTrans
        (.rcons "s0" (lamsC 1 (.app (.glob 2) (.var 0))) .rnil))
    | 5 => some (.drec cBothTrans
        (.rcons "s0" (.glob 3) (.rcons "s1" (.glob 4) .rnil)))
    | _ => none

theorem incRealRun : QRealRun incoherentProg incNames incRoot where
  inst {I ins} hI := by
    rcases I with _ | _ | _ | _ | _ | _ | I <;>
      simp only [incoherentProg, incoherentInsts, Option.some.injEq, reduceCtorEq] at hI <;>
      subst hI
    · exact ⟨.rnil, rfl, fun i s hs => by simp at hs⟩
    · exact ⟨.rcons "m" (.ctor "C1") .rnil, rfl, fun i s hs => by simp at hs⟩
    · exact ⟨.rcons "m" (.ctor "C2") .rnil, rfl, fun i s hs => by simp at hs⟩
    · refine ⟨.rcons "s0" (lamsC 1 (.app (.glob 1) (.var 0))) .rnil, rfl, fun i s hs => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs; subst hs
        rfl
      | succ _ => simp at hs
    · refine ⟨.rcons "s0" (lamsC 1 (.app (.glob 2) (.var 0))) .rnil, rfl, fun i s hs => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs; subst hs
        rfl
      | succ _ => simp at hs
    · refine ⟨.rcons "s0" (.glob 3) (.rcons "s1" (.glob 4) .rnil), rfl, fun i s hs => ?_⟩
      rcases i with _ | _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hs; subst hs; rfl
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hs
        subst hs; rfl
      · simp at hs
  strct hC _ := by simp [incoherentProg] at hC
  strctSub hC _ := by simp [incoherentProg] at hC
  strctLe hC _ _ _ := by simp [incoherentProg] at hC
  prim hp _ := by simp [incoherentProg] at hp
  primSub hp _ := by simp [incoherentProg] at hp

/-- **Counterexample — α-equivalence without coherence does NOT imply `QEqv`**:
in `incoherentProg`, `LeftTrans` and `RightTrans` have identical (α-equivalent) quantified
superclasses `∀ m. Monad m ⇒ Monad (t m)`, yet because K1' fails (instances `1` and `2` both
match `Monad (ReaderT m)` with distinct method implementations `.ctor "C1"` vs `.ctor "C2"`),
closing `leftDiamondDict` and `rightDiamondDict` with `BothTrans ReaderT` (`inst 5`) and
`Monad Option` (`inst 0`) yields dictionaries that are **not** `QEqv`-equivalent (and evaluate
to distinct dictionary records in λFlick⁺). -/
theorem alpha_equiv_without_coherence_not_eqv :
    let ρ_inc : Nat → QDict := fun k => match k with | 0 => .inst 5 | _ => .inst 0
    let θ_inc : Nat → Ty := fun k => match k with | 0 => .con tReaderT | _ => .con tOption
    qsMonadTrans.AlphaEquiv qsMonadTrans ∧
    QCloses incoherentProg diamondΔ θ_inc ρ_inc ∧
    ¬ QEqv incoherentProg (leftDiamondDict.subst ρ_inc) (rightDiamondDict.subst ρ_inc) := by
  let ρ_inc : Nat → QDict := fun k => match k with | 0 => .inst 5 | _ => .inst 0
  let θ_inc : Nat → Ty := fun k => match k with | 0 => .con tReaderT | _ => .con tOption
  refine ⟨QSpec.AlphaEquiv.refl _, ?_, ?_⟩
  · intro k c hk
    rcases k with _ | _ | k <;> simp [diamondΔ] at hk <;> subst hk
    · exact QEnt.inst (I := 5) (ins := ⟨cBothTrans, [.con tReaderT], [], [.inst 3, .inst 4]⟩)
        (σ := .var) rfl (by simp [Cn.subst, Ty.subst]; exact .refl _) .nil
    · exact QEnt.inst (I := 0) (ins := ⟨cMonad, [.con tOption], [], []⟩)
        (σ := .var) rfl (by simp [Cn.subst, Ty.subst]; exact .refl _) .nil
  · intro heqv
    have h0 : QEnt incoherentProg [] [⟨cMonad, [.con tOption]⟩] [.inst 0] :=
      .inst (I := 0) (ins := ⟨cMonad, [.con tOption], [], []⟩) (σ := .var) rfl (.refl _) .nil
    have hL1 : QEqv incoherentProg (.slot (.inst 5) 0) (.inst 3) :=
      .instSlot (I := 5) (ins := ⟨cBothTrans, [.con tReaderT], [], [.inst 3, .inst 4]⟩)
        (i := 0) (s := .inst 3) (σ := .var) (ds := []) rfl rfl trivial .nil
    have hL2 : QEqv incoherentProg (qapps (.slot (.inst 3) 0) [.inst 0])
        (qapps (.inst 1) [.inst 0]) :=
      .quantInstSlot (I := 3)
        (ins := ⟨cLeftTrans, [.con tReaderT], [], [.lam 1 (qapps (.inst 1) [.var 0])]⟩)
        (i := 0) (n := 1) (s := qapps (.inst 1) [.var 0]) (σ := .var) (ds := [])
        (pqs := [⟨cMonad, [.con tOption]⟩]) (es := [.inst 0]) rfl rfl ⟨trivial, trivial⟩ .nil rfl h0
    have hL : QEqv incoherentProg (leftDiamondDict.subst ρ_inc) (qapps (.inst 1) [.inst 0]) :=
      QEqv.trans (.ap (QEqv.slot (i := 0) hL1) .refl) hL2
    have hR1 : QEqv incoherentProg (.slot (.inst 5) 1) (.inst 4) :=
      .instSlot (I := 5) (ins := ⟨cBothTrans, [.con tReaderT], [], [.inst 3, .inst 4]⟩)
        (i := 1) (s := .inst 4) (σ := .var) (ds := []) rfl rfl trivial .nil
    have hR2 : QEqv incoherentProg (qapps (.slot (.inst 4) 0) [.inst 0])
        (qapps (.inst 2) [.inst 0]) :=
      .quantInstSlot (I := 4)
        (ins := ⟨cRightTrans, [.con tReaderT], [], [.lam 1 (qapps (.inst 2) [.var 0])]⟩)
        (i := 0) (n := 1) (s := qapps (.inst 2) [.var 0]) (σ := .var) (ds := [])
        (pqs := [⟨cMonad, [.con tOption]⟩]) (es := [.inst 0]) rfl rfl ⟨trivial, trivial⟩ .nil rfl h0
    have hR : QEqv incoherentProg (rightDiamondDict.subst ρ_inc) (qapps (.inst 2) [.inst 0]) :=
      QEqv.trans (.ap (QEqv.slot (i := 0) hR1) .refl) hR2
    have h12 : QEqv incoherentProg (qapps (.inst 1) [.inst 0]) (qapps (.inst 2) [.inst 0]) :=
      hL.symm.trans (heqv.trans hR)
    have hsem := qeqv_sem incRealRun h12
    have hev0 : Eval incRoot (.glob 0) (.drec cMonad .rnil) :=
      ⟨.step (.glob1 rfl) .refl, .drec⟩
    have hev1 : Eval incRoot (trQDt incNames id (qapps (.inst 1) [.inst 0]))
        (.drec cMonad (.rcons "m" (.ctor "C1") .rnil)) := by
      have hg : incRoot.glob 1 = some (lamsC 1 (.drec cMonad (.rcons "m" (.ctor "C1") .rnil))) := rfl
      have h := eval_body (root := incRoot) hg (All2.cons hev0 .nil) rfl
      simpa [trQDt, qapps, appsC, incNames, Flick.Tm.subst] using h
    have hev2 : Eval incRoot (trQDt incNames id (qapps (.inst 2) [.inst 0]))
        (.drec cMonad (.rcons "m" (.ctor "C2") .rnil)) := by
      have hg : incRoot.glob 2 = some (lamsC 1 (.drec cMonad (.rcons "m" (.ctor "C2") .rnil))) := rfl
      have h := eval_body (root := incRoot) hg (All2.cons hev0 .nil) rfl
      simpa [trQDt, qapps, appsC, incNames, Flick.Tm.subst] using h
    have heq := Eval.det ((hsem _).mp hev1) hev2
    simp at heq

end Flick.Elab.QuantWitness
