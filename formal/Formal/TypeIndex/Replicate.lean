import Formal.TypeIndex.Replicate.NatBoundary

namespace Flick.Replicate

open Flick

/-! ## Concrete `SNat` / `Vec` Signature and `replicate` Typing -/

/-- Polymorphic scheme `∀ n a. SNat n ->P a ->P Vec n a` (`0 = n`, `1 = a`). -/
def replicateScheme : Scheme :=
  ⟨2, Facts.none,
    .arrow (snatTy (.tvar 0)) .pure
      (.arrow (.tvar 1) .pure (vecTy (.tvar 0) (.tvar 1)) Caps.none)
      Caps.none⟩

theorem replicateScheme_closed : replicateScheme.Closed 2 := by
  intro σ σ' h
  have h0 : σ (.v 0) = σ' (.v 0) := h 0 (by omega)
  have h1 : σ (.v 1) = σ' (.v 1) := h 1 (by omega)
  refine ⟨?_, by simp [replicateScheme]⟩
  simp [replicateScheme, snatTy, vecTy, Ty.tcon, Ty.substT, Caps.none_substT, h0, h1]

def vecCtor : Name → Option (Nat × List Ty × Name)
  | "SZero" => some (0, [], "SNat")
  | "SSucc" => some (1, [snatTy (.tvar 0)], "SNat")
  | "VNil" => some (1, [], "Vec")
  | "VCons" => some (2, [.tvar 1, vecTy (.tvar 0) (.tvar 1)], "Vec")
  | _ => none

def vecRes : Name → List Ty
  | "SZero" => [zeroTy]
  | "SSucc" => [succTy (.tvar 0)]
  | "VNil" => [zeroTy, .tvar 0]
  | "VCons" => [succTy (.tvar 0), .tvar 1]
  | _ => []

/-- Concrete λFlick signature declaring `SNat`, `Vec`, and global `0 = replicate`. -/
def vecSig : Sig where
  ctor := vecCtor
  impl := fun _ => .rnil
  ctor_closed := by
    intro K k ts T σ hK hσ
    unfold vecCtor at hK
    split at hK
    · injection hK with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩; rfl
    · injection hK with hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      simp [snatTy, Ty.tcon, Ty.substT, hσ 0 (by omega)]
    · injection hK with hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      rfl
    · injection hK with hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      simp [vecTy, Ty.tcon, Ty.substT, hσ 0 (by omega), hσ 1 (by omega)]
    · cases hK
  ctor_reach := by
    intro K k ts T hK t ht a ha
    refine .inr ?_
    unfold vecCtor at hK
    split at hK
    · injection hK with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩; cases ht
    · injection hK with hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      simp only [List.mem_singleton] at ht
      subst ht
      simp only [snatTy, Ty.tcon, List.foldl, Ty.reach, Caps.none, false_or] at ha
      exact ⟨0, by omega, ha⟩
    · injection hK with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩; cases ht
    · injection hK with hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      rcases List.mem_cons.mp ht with rfl | ht'
      · simp only [Ty.reach] at ha
        exact ⟨1, by omega, ha⟩
      · simp only [List.mem_singleton] at ht'
        subst ht'
        simp only [vecTy, Ty.tcon, List.foldl, Ty.reach, Caps.none, false_or] at ha
        rcases ha with ha0 | ha1
        · exact ⟨0, by omega, ha0⟩
        · exact ⟨1, by omega, ha1⟩
    · cases hK
  lease_free := by
    intro K k ts T hK
    unfold vecCtor at hK
    split at hK <;> cases hK <;> simp [Ty.leaseName]
  res := vecRes
  res_closed := by
    intro K k ts T σ hK hσ
    unfold vecCtor at hK
    split at hK
    · injection hK with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩; rfl
    · injection hK with hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      simp [vecRes, succTy, Ty.substT, hσ 0 (by omega)]
    · injection hK with hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      simp [vecRes, zeroTy, Ty.substT, hσ 0 (by omega)]
    · injection hK with hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      simp [vecRes, succTy, Ty.substT, hσ 0 (by omega), hσ 1 (by omega)]
    · cases hK
  impl_closed := fun _ _ _ => rfl
  dict := fun _ => none
  glob := fun g => if g == 0 then some replicateScheme else none
  op := fun _ _ => none
  op_closed := fun _ _ _ _ _ _ h => by cases h
  op_impl := fun _ _ _ _ _ h => by cases h
  op_field := fun _ _ _ _ h => by cases h
  dict_closed := fun _ _ _ h => by cases h
  glob_closed := by
    intro g s h
    by_cases hg : g = 0
    · subst hg
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact replicateScheme_closed
    · have hne : (g == 0) = false := beq_false_of_ne hg
      simp [hne] at h

private theorem vecSig_shp_false :
    ∀ {b : Bool} {U : Ty} {v : Tm}, Shp vecSig b U v → b = false →
      (U = snatTy zeroTy ∧ v = .ctor "SZero") ∨
      (U = .arrow (snatTy (.tvar 0)) .pure (snatTy (succTy (.tvar 0))) Caps.none ∧
        v = .ctor "SSucc") ∨
      (∃ e, U = snatTy (succTy (.tvar 0)) ∧ v = .app (.ctor "SSucc") e) ∨
      (U = vecTy zeroTy (.tvar 0)) ∨
      (∃ x y, U = .arrow x .pure (.arrow y .pure (vecTy (succTy (.tvar 0)) (.tvar 1))
        Caps.none) Caps.none) ∨
      (∃ y, U = .arrow y .pure (vecTy (succTy (.tvar 0)) (.tvar 1)) Caps.none) ∨
      (U = vecTy (succTy (.tvar 0)) (.tvar 1)) := by
  intro b U v h
  induction h with
  | hidden | lit | rnil | rcons | adt | err | errOpen =>
    intro hb; cases hb
  | head hK =>
    intro _
    dsimp only [vecSig, vecCtor, vecRes] at hK ⊢
    split at hK
    · injection hK with hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      exact .inl ⟨rfl, rfl⟩
    · injection hK with hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      exact .inr (.inl ⟨rfl, rfl⟩)
    · injection hK with hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      exact .inr (.inr (.inr (.inl rfl)))
    · injection hK with hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      exact .inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))
    · cases hK
  | @app a resTy f e _ _ ihf _ =>
    intro _
    rcases ihf rfl with ⟨hU, _⟩ | ⟨hU, hf⟩ | ⟨_, hU, _⟩ | hU | ⟨x, y, hU⟩ | ⟨y, hU⟩ | hU
    · simp [snatTy, Ty.tcon] at hU
    · injection hU with _ _ hRes _
      subst hf
      exact .inr (.inr (.inl ⟨e, hRes, rfl⟩))
    · simp [snatTy, Ty.tcon] at hU
    · simp [vecTy, Ty.tcon] at hU
    · injection hU with _ _ hRes _
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨y, hRes⟩)))))
    · injection hU with _ _ hRes _
      exact .inr (.inr (.inr (.inr (.inr (.inr hRes)))))
    · simp [vecTy, Ty.tcon] at hU

/-- Pattern exhaustiveness for `match sn with | SZero -> ... | SSucc m -> ...`
at every `SNat n`. -/
theorem snat_exh (n : Ty) :
    Exh vecSig (snatTy n) [Pat.spine "SZero" [], Pat.spine "SSucc" [.var]] := by
  intro v hShp
  generalize hT : snatTy n = T at hShp
  cases hShp with
  | hidden hOp =>
    subst hT
    simp [snatTy, Ty.tcon, Ty.Opaque, Ty.hd, Ty.leaseName] at hOp
  | lit => simp [snatTy, Ty.tcon] at hT
  | rnil => simp [snatTy, Ty.tcon] at hT
  | rcons => simp [snatTy, Ty.tcon] at hT
  | err => simp [snatTy, Ty.tcon] at hT
  | errOpen => simp [snatTy, Ty.tcon] at hT
  | @adt U v T_name _ hFalse hUhd hThd _ =>
    subst hT
    simp only [snatTy, Ty.tcon, List.foldl, Ty.hd, Ty.adt.injEq] at hThd
    subst hThd
    rcases vecSig_shp_false hFalse rfl with
      ⟨_, rfl⟩ | ⟨hU, _⟩ | ⟨e, _, rfl⟩ | hU | ⟨x, y, hU⟩ | ⟨y, hU⟩ | hU
    · exact ⟨Pat.spine "SZero" [], List.mem_cons_self .., by simp [Pat.spine, matchP]⟩
    · subst hU; simp [Ty.hd] at hUhd
    · exact ⟨Pat.spine "SSucc" [.var], List.mem_cons_of_mem _ (List.mem_cons_self ..),
        by simp [Pat.spine, matchP]⟩
    · subst hU; simp [vecTy, Ty.tcon, Ty.hd] at hUhd
    · subst hU; simp [Ty.hd] at hUhd
    · subst hU; simp [Ty.hd] at hUhd
    · subst hU; simp [vecTy, Ty.tcon, Ty.hd] at hUhd

/-- Arms of `replicate`:
```flick
| SZero -> VNil
| SSucc pred -> VCons x (replicate pred x)
```
Under `λ sn. λ x. match sn with ...`, outer locals are `0 = x`, `1 = sn`; inside
the `SSucc pred` arm (`binds = 1`), locals are `0 = pred`, `1 = x`, `2 = sn`. -/
def replicateArms : Tm :=
  .acons (Pat.spine "SZero" []) (.ctor "VNil")
    (.acons (Pat.spine "SSucc" [.var])
      (.app (.app (.ctor "VCons") (.var 1))
        (.app (.app (.glob 0) (.var 0)) (.var 1)))
      .anil)

/-- Closed Curry-style term for `replicate`: `λ sn. λ x. match sn with ...`. -/
def replicateBody : Tm :=
  .lam (.lam (.match_ (.var 1) replicateArms))

private theorem unspine_snat_equiv {x y : Ty}
    (h : Ty.Equiv (snatTy x) (snatTy y)) : Ty.Equiv x y := by
  obtain ⟨vs, hvs, hArgs⟩ := h.unspine (Ty.unspine_tcon "SNat" [x])
  simp only [snatTy, Ty.unspine_tcon, Option.some.injEq, Prod.mk.injEq] at hvs
  rcases hvs with ⟨_, rfl⟩
  cases hArgs with
  | cons hx _ => exact hx

private theorem vcons_holds (m a : Ty) :
    Sig.Holds [.tvar 1, vecTy (.tvar 0) (.tvar 1)] "Vec" [succTy (.tvar 0), .tvar 1] [m, a] := by
  intro f hf x hx
  rcases List.mem_cons.mp hf with rfl | hf'
  · simp only [Ty.substT, instT] at hx
    simp only [succTy, Ty.tcon, List.map, Ty.substT, instT, List.foldl, Ty.reach]
    exact .inr hx
  · simp only [List.mem_singleton] at hf'
    subst hf'
    simp only [vecTy, Ty.tcon, List.foldl, Ty.substT, instT, Ty.reach, Caps.none, false_or] at hx
    simp only [succTy, Ty.tcon, List.map, Ty.substT, instT, List.foldl, Ty.reach, Caps.none, false_or]
    exact hx

private theorem ssucc_holds (m : Ty) :
    Sig.Holds [snatTy (.tvar 0)] "SNat" [succTy (.tvar 0)] [m] := by
  intro f hf x hx
  simp only [List.mem_singleton] at hf
  subst hf
  simp only [snatTy, Ty.tcon, List.foldl, Ty.substT, instT, Ty.reach, Caps.none, false_or] at hx
  simp only [succTy, Ty.tcon, List.map, Ty.substT, instT, List.foldl, Ty.reach, Caps.none, false_or]
  exact hx

/-- **Polymorphic body typing of `replicate`**:
`[]; ∅; [] ⊢ replicateBody : (SNat n ->P a ->P Vec n a) ! pure` under the two
scheme variables `0 = n` and `1 = a`. -/
theorem replicateBody_typed :
    Typ vecSig [] replicateScheme.cs [] replicateBody (.ex replicateScheme.t .pure) := by
  refine .lam (a := snatTy (.tvar 0)) (ψ := .pure) (C := Caps.none) ?_
    (by simp [replicateArms, Tm.NoIns, Tm.Has]) .refl
  refine .lam (a := .tvar 1) (ψ := .pure) (C := Caps.none) ?_
    (by simp [replicateArms, Tm.NoIns, Tm.Has]) .refl
  refine .match_ (t := snatTy (.tvar 0))
    (.var (ts := []) rfl rfl (fun _ _ h => h.elim) .refl) ?_
    (.inl (snat_exh (.tvar 0)))
  -- Arm 1: `SZero -> VNil`
  refine .aref (k := 0) (ts := []) (T₀ := "SNat") (qs := []) (Δ := fun _ => [])
    rfl rfl (by simp [Tm.NoIns, Tm.Has]) (by simp [Tm.Free]) (by simp [Tm.Has])
    (fun _ _ _ => .nil)
    (fun θ _ hu => ?_) ?_
  · have hEq0 : Ty.Equiv zeroTy (θ (.v 0)) := by
      have hu' : Ty.Equiv (snatTy zeroTy) (snatTy (θ (.v 0))) := by
        simpa [snatTy, zeroTy, vecSig, vecRes, Ty.tcon, Ty.up, Ty.ren, Atom.up,
          Atom.ty, Ty.substT] using hu
      exact unspine_snat_equiv hu'
    have hResEq : Ty.Equiv (vecTy zeroTy (θ (.v 1))) (vecTy (θ (.v 0)) (θ (.v 1))) :=
      (Ty.ArgsEquiv.cons hEq0 (.cons .refl .nil)).tcon "Vec"
    have hTarget :
        ((vecTy (.tvar 0) (.tvar 1)).up 0).substT θ = vecTy (θ (.v 0)) (θ (.v 1)) := by
      simp [vecTy, Ty.tcon, Ty.up, Ty.ren, Atom.up, Atom.ty, Ty.substT]
    rw [hTarget]
    exact .ctor (K := "VNil") (k := 1) (ts := []) (T₀ := "Vec") (us := [θ (.v 1)])
      rfl rfl (fun _ hf => by cases hf)
      (by
        have hCtorTy :
            Sig.ctorTyR [] "Vec" (vecSig.res "VNil") [θ (.v 1)] = vecTy zeroTy (θ (.v 1)) := by
          simp [Sig.ctorTyR, Ty.arrows, vecSig, vecRes, zeroTy, vecTy, Ty.tcon, Ty.substT, instT]
        rw [hCtorTy]
        exact .equiv hResEq)
  -- Arm 2: `SSucc pred -> VCons x (replicate pred x)`
  · refine .aref (k := 1) (ts := [snatTy (.tvar 0)]) (T₀ := "SNat") (qs := [.var])
      (Δ := fun θ => [snatTy (θ (.v 0))])
      rfl rfl (by simp [Tm.NoIns, Tm.Has])
      (by intro i hi; simp [Pat.spine, Pat.binds, Tm.Free] at hi ⊢; omega)
      (by simp [Tm.Has])
      (fun θ _ _ => by
        have hMap : [snatTy (.tvar 0)].map (Ty.substT θ) = [snatTy (θ (.v 0))] := by
          simp [snatTy, Ty.tcon, Ty.substT]
        rw [hMap]
        exact .cons .var .nil)
      (fun θ _ hu => ?_)
      .anil
    -- Under `k = 1`, `0` is `m`, `1` is `n`, `2` is `a`.
    have hEq1 : Ty.Equiv (succTy (θ (.v 0))) (θ (.v 1)) := by
      have hu' : Ty.Equiv (snatTy (succTy (θ (.v 0)))) (snatTy (θ (.v 1))) := by
        simpa [snatTy, succTy, vecSig, vecRes, Ty.tcon, Ty.up, Ty.ren, Atom.up,
          Atom.ty, Ty.substT] using hu
      exact unspine_snat_equiv hu'
    have hResEq : Ty.Equiv (vecTy (succTy (θ (.v 0))) (θ (.v 2))) (vecTy (θ (.v 1)) (θ (.v 2))) :=
      (Ty.ArgsEquiv.cons hEq1 (.cons .refl .nil)).tcon "Vec"
    have hTarget :
        ((vecTy (.tvar 0) (.tvar 1)).up 1).substT θ = vecTy (θ (.v 1)) (θ (.v 2)) := by
      simp [vecTy, Ty.tcon, Ty.up, Ty.ren, Atom.up, Atom.ty, Ty.substT]
    have hStage :
        ((Stage.use Ty.pure.asStage Caps.none).substT (shiftV 1)).substT θ = .pure := rfl
    rw [hTarget, hStage]
    let Γarm : List Scheme :=
      [.mono (snatTy (θ (.v 0))), .mono (θ (.v 2)), .mono (snatTy (θ (.v 1)))]
    have hCtxEq :
        ([snatTy (θ (.v 0))].map Scheme.mono ++
          ([Scheme.mono (.tvar 1), Scheme.mono (snatTy (.tvar 0))].map (Scheme.up 1)).map
            (Scheme.substT θ)) = Γarm := by
      simp [Γarm, Scheme.up, shiftV, snatTy, Ty.tcon, Ty.substT]
    rw [hCtxEq]
    let Θarm : Facts := (replicateScheme.cs.substT (shiftV 1)).substT θ
    -- Type `pred : snatTy (θ (.v 0))` (`.var 0`) and `x : θ (.v 2)` (`.var 1`)
    have hPred : Typ vecSig [] Θarm Γarm (.var 0) (.ex (snatTy (θ (.v 0))) .pure) :=
      .var (ts := []) rfl rfl (fun _ _ h => h.elim) (by rw [Scheme.inst_mono]; exact .refl)
    have hX : Typ vecSig [] Θarm Γarm (.var 1) (.ex (θ (.v 2)) .pure) :=
      .var (ts := []) rfl rfl (fun _ _ h => h.elim) (by rw [Scheme.inst_mono]; exact .refl)
    -- Type `replicate` (`.glob 0`) instantiated at `[θ (.v 0), θ (.v 2)]`
    have hGlob : Typ vecSig [] Θarm Γarm (.glob 0)
        (.ex (.arrow (snatTy (θ (.v 0))) .pure
          (.arrow (θ (.v 2)) .pure (vecTy (θ (.v 0)) (θ (.v 2))) Caps.none) Caps.none) .pure) :=
      .glob (σ := replicateScheme) (ts := [θ (.v 0), θ (.v 2)]) rfl rfl
        (fun _ _ h => h.elim)
        (by
          simp [replicateScheme, Scheme.inst, snatTy, vecTy, Ty.tcon, Ty.substT,
            instT, Caps.none_substT]
          exact .refl)
    have hRecCall : Typ vecSig [] Θarm Γarm (.app (.app (.glob 0) (.var 0)) (.var 1))
        (.ex (vecTy (θ (.v 0)) (θ (.v 2))) .pure) :=
      .app (.app hGlob hPred trivial .refl) hX trivial .refl
    -- Type `VCons` instantiated at `[θ (.v 0), θ (.v 2)]`
    have hVCons : Typ vecSig [] Θarm Γarm (.ctor "VCons")
        (.ex (.arrow (θ (.v 2)) .pure
          (.arrow (vecTy (θ (.v 0)) (θ (.v 2))) .pure
            (vecTy (succTy (θ (.v 0))) (θ (.v 2))) Caps.none) Caps.none) .pure) :=
      .ctor (K := "VCons") (k := 2) (ts := [.tvar 1, vecTy (.tvar 0) (.tvar 1)])
        (T₀ := "Vec") (us := [θ (.v 0), θ (.v 2)]) rfl rfl
        (vcons_holds (θ (.v 0)) (θ (.v 2)))
        (by
          simp [Sig.ctorTyR, Ty.arrows, vecSig, vecRes, succTy, vecTy, Ty.tcon,
            Ty.substT, instT]
          exact .refl)
    exact .app (.app hVCons hX trivial .refl) hRecCall trivial (.equiv hResEq)

/-- **Closed polymorphic typing of `replicate` (`replicate_typed`)**:
`replicateBody` is a well-typed closed polymorphic value of type
`∀ n a. SNat n ->P a ->P Vec n a` in `Flick.Typ vecSig`. -/
theorem replicate_typed :
    Typ vecSig [] Facts.none [] replicateBody (.ex (.all 2 replicateScheme.t) .pure) := by
  refine .allI .lam ?_
  simpa [Facts.none_substT, replicateScheme] using replicateBody_typed

/-- Root environment binding global `0` to `replicateBody`. -/
def replicateRoots : Roots where
  svc := fun _ => none
  glob := fun g => if g == 0 then some replicateBody else none

/-- The root configuration containing `replicate` satisfies `RootTy vecSig`. -/
theorem replicateRoots_typed : RootTy vecSig replicateRoots where
  svc := fun _ _ h => by cases h
  glob := by
    intro g v h
    by_cases hg : g = 0
    · subst hg
      simp only [replicateRoots, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨fun s hs => by simp [replicateBody, replicateArms, Tm.Has] at hs,
        replicateScheme, rfl, replicateBody_typed⟩
    · simp [replicateRoots, hg] at h
  globs := by
    intro g s h
    by_cases hg : g = 0
    · subst hg; rfl
    · simp [vecSig, hg] at h
  svcBelow := fun _ _ h => by cases h

/-! ## Concrete Singleton `sThree` and Computed `Vec (Add 1 2) String` Conversion -/

/-- Runtime singleton term `SSucc^n SZero : SNat n`. -/
def sNatTm : Nat → Tm
  | 0 => .ctor "SZero"
  | n + 1 => .app (.ctor "SSucc") (sNatTm n)

theorem sNatTm_typed :
    ∀ n : Nat, Typ vecSig [] Facts.none [] (sNatTm n) (.ex (snatTy (natToTy n)) .pure)
  | 0 =>
    .ctor (K := "SZero") (k := 0) (ts := []) (T₀ := "SNat") (us := [])
      rfl rfl (fun _ hf => by cases hf)
      (by simp [Sig.ctorTyR, Ty.arrows, vecSig, vecRes, snatTy, natToTy, zeroTy, Ty.tcon]; exact .refl)
  | n + 1 => by
    have hPred := sNatTm_typed n
    have hSSucc : Typ vecSig [] Facts.none [] (.ctor "SSucc")
        (.ex (.arrow (snatTy (natToTy n)) .pure (snatTy (succTy (natToTy n))) Caps.none) .pure) :=
      .ctor (K := "SSucc") (k := 1) (ts := [snatTy (.tvar 0)]) (T₀ := "SNat")
        (us := [natToTy n]) rfl rfl (ssucc_holds (natToTy n))
        (by simp [Sig.ctorTyR, Ty.arrows, vecSig, vecRes, snatTy, succTy, Ty.tcon, Ty.substT, instT]
            exact .refl)
    exact .app hSSucc hPred trivial .refl

/-- Elaboration of `Add 1 2` under `addOneTwoCert` yields `natToTy 3` **by `rfl`**. -/
theorem embed_add_one_two :
    embedCertNat TypeIndex.addEnv 30 TypeIndex.addOneTwoCert
      TypeIndex.addOneTwoCert.lhs = some (natToTy 3) := rfl

/-- Applying `replicate` to `sNatTm 3` and `"x"` types at `Vec 3 String` and
converts across the checked conversion certificate `threeToAddOneTwoCert` to any
canonical `Nat` elaboration `nAdd12` of `Add 1 2`. -/
theorem replicate_three_add_one_two_typed {nAdd12 : Ty}
    (hRhs : embedCertNat TypeIndex.addEnv 30 TypeIndex.threeToAddOneTwoCert
      TypeIndex.threeToAddOneTwoCert.rhs = some nAdd12) :
    Typ vecSig [] Facts.none []
      (.app (.app (.glob 0) (sNatTm 3)) (.lit (.str "x")))
      (.ex (vecTy (natToTy 3) (.base .string)) .pure) ∧
    Typ vecSig [] Facts.none []
      (.app (.app (.glob 0) (sNatTm 3)) (.lit (.str "x")))
      (.ex (vecTy nAdd12 (.base .string)) .pure) := by
  have hGlob3 : Typ vecSig [] Facts.none [] (.glob 0)
      (.ex (.arrow (snatTy (natToTy 3)) .pure
        (.arrow (.base .string) .pure (vecTy (natToTy 3) (.base .string)) Caps.none)
        Caps.none) .pure) :=
    .glob (σ := replicateScheme) (ts := [natToTy 3, .base .string]) rfl rfl
      (fun _ _ h => h.elim)
      (by
        simp [replicateScheme, Scheme.inst, snatTy, vecTy, Ty.tcon, Ty.substT,
          instT, Caps.none_substT]
        exact .refl)
  have hCall3 : Typ vecSig [] Facts.none []
      (.app (.app (.glob 0) (sNatTm 3)) (.lit (.str "x")))
      (.ex (vecTy (natToTy 3) (.base .string)) .pure) :=
    .app (.app hGlob3 (sNatTm_typed 3) trivial .refl) .lit trivial .refl
  have hLhs : embedCertNat TypeIndex.addEnv 30 TypeIndex.threeToAddOneTwoCert
      TypeIndex.threeToAddOneTwoCert.lhs = some (natToTy 3) := rfl
  exact ⟨hCall3,
    vec_conv_of_cert TypeIndex.three_to_add_one_two_cert_proved hLhs hRhs hCall3⟩

end Flick.Replicate
