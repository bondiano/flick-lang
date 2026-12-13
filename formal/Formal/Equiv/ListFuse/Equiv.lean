import Formal.Equiv.ListFuse.EvalLaws
import Formal.Equiv.ListFuse.StepCtrl

namespace Flick.Equiv

section PureJoin

open Flick.Elab

structure CfgJoin (v : Tm) (c₁ c₂ : Cfg) : Prop where
  rgs : All2 (RgnJoin v) c₁.rgs c₂.rgs
  mem : All2 (MemJoin v) c₁.mem c₂.mem
  main : JoinTm v c₁.main c₂.main

theorem cstep_join {v : Tm} (hv : Value v) (hnbv : ¬ v.HasBadDrecOuter)
    {root : Roots} (hroot : RootTy S root) {l : Lbl} {Ψ t φ}
    {c₁ c₁' c₂ : Cfg} (hcfg : CfgTy S Ψ c₁ t φ) (hc : CfgJoin v c₁ c₂)
    (hs : CStep root l c₁ c₁') :
    ∃ c₂', CSteps root c₂ c₂' ∧ CfgJoin v c₁' c₂' := by
  cases hs with
  | main hs₁ =>
    have htm : TypAt S _ := ⟨Ψ, Facts.age, t, φ, hcfg.2.1⟩
    obtain ⟨Λ₂', μ₂', m₂', hstep, hΛ', hμ', hjm'⟩ :=
      step_join hv hnbv hroot htm hc.rgs hc.mem hc.main hs₁
    rcases hstep with ⟨rfl, rfl, hps, rfl, rfl⟩ | hs₂
    · exact ⟨⟨c₂.rgs, c₂.mem, m₂'⟩, CSteps.main_psteps hps, ⟨hΛ', hμ', hjm'⟩⟩
    · exact ⟨⟨Λ₂', μ₂', m₂'⟩, .step (.main hs₂) .refl, ⟨hΛ', hμ', hjm'⟩⟩
  | kid hp₁ hl₁ hk₁ hs₁ =>
    obtain ⟨t', φ', hk'⟩ := (hcfg.2.2.1 _ _ hp₁).1 _ (List.mem_of_getElem? hk₁)
    have htk : TypAt S _ := ⟨Ψ, Facts.age, t', φ', hk'⟩
    obtain ⟨g₂, hp₂, hg⟩ := all2_getElem? hc.rgs _ _ hp₁
    obtain ⟨k₂, hk₂, hjk⟩ := all2_getElem? hg.kids _ _ hk₁
    obtain ⟨Λ₂', μ₂', k₂', hstep, hΛ', hμ', hjk'⟩ :=
      step_join hv hnbv hroot htk hc.rgs hc.mem hjk hs₁
    rcases hstep with ⟨rfl, rfl, hps, rfl, rfl⟩ | hs₂
    · exact ⟨⟨Flick.setKid c₂.rgs _ _ k₂', c₂.mem, c₂.main⟩,
        CSteps.kid_psteps hp₂ (hg.live ▸ hl₁) hk₂ hps,
        ⟨RgnJoin.setKid hΛ' hjk', hμ', hc.main⟩⟩
    · exact ⟨⟨Flick.setKid Λ₂' _ _ k₂', μ₂', c₂.main⟩,
        .step (.kid hp₂ (hg.live ▸ hl₁) hk₂ hs₂) .refl,
        ⟨RgnJoin.setKid hΛ' hjk', hμ', hc.main⟩⟩

theorem csteps_join {v : Tm} (hv : Value v) (hnbv : ¬ v.HasBadDrecOuter)
    {root : Roots} (hroot : RootTy S root) {t φ} (ht : t.YF 0) (hφ : φ.substT (kill 0) = φ)
    {c₁ c₁' c₂ : Cfg} {Ψ} (hcfg : CfgTy S Ψ c₁ t φ) (hc : CfgJoin v c₁ c₂)
    (hs : CSteps root c₁ c₁') :
    ∃ c₂', CSteps root c₂ c₂' ∧ CfgJoin v c₁' c₂' := by
  induction hs generalizing Ψ c₂ with
  | refl => exact ⟨c₂, .refl, hc⟩
  | step hs₁ hrest ih =>
    obtain ⟨X, hcfg', -⟩ := cstep_typed hroot ht hφ hcfg hs₁
    obtain ⟨c₂m, hcs1, hcm⟩ := cstep_join hv hnbv hroot hcfg hc hs₁
    obtain ⟨c₂', hcs2, hc'⟩ := ih hcfg' hcm
    exact ⟨c₂', hcs1.trans hcs2, hc'⟩

private theorem Ends.join_of_half {S : Sig} {e₁ e₂ v : Tm}
    (hv : Value v) (hnbv : ¬ v.HasBadDrecOuter) (hj : JoinTm v e₁ e₂) (hbad : e₁.BadDrecSpine)
    {root : Roots} {C₁ C₂ : Tm} (hctx : Ctx e₁ e₂ C₁ C₂) (hp : Prog S root C₁)
    {o : Lit} (he : Ends root C₁ o) : Ends root C₂ o := by
  obtain ⟨hroot, _, hb, t, φ, h₀, ht, hφ⟩ := hp
  have hnbC₁ : ¬ C₁.HasBadDrecOuter := typ_noBadDrecOuter h₀
  have hc₀ : CfgJoin v ⟨[], [], C₁⟩ ⟨[], [], C₂⟩ :=
    ⟨.nil, .nil, JoinTm.of_ctx hj hbad hctx hnbC₁⟩
  obtain ⟨Λ₁, μ₁, hs⟩ := he
  obtain ⟨c₂, hs₂, hc'⟩ := csteps_join hv hnbv hroot ht hφ (CfgTy.init h₀ hb) hc₀ hs
  have hlit := hc'.main.lit_right_of_val
  cases c₂ with
  | mk rgs₂ mem₂ main₂ =>
    dsimp at hlit
    rw [hlit] at hs₂
    exact ⟨rgs₂, mem₂, hs₂⟩

theorem ctxEquiv_of_pure_join {S : Sig} {e₁ e₂ v : Tm}
    (hv : Value v) (hnbv : ¬ v.HasBadDrecOuter)
    (hbad₁ : e₁.BadDrecSpine) (hbad₂ : e₂.BadDrecSpine)
    (hnv₁ : ¬ Value e₁) (hnv₂ : ¬ Value e₂)
    (hc₁ : e₁.Closed) (hc₂ : e₂.Closed)
    (hp₁ : PSteps emptyRoots e₁ v) (hp₂ : PSteps emptyRoots e₂ v) :
    CtxEquiv S e₁ e₂ := by
  have hj₁₂ : JoinTm v e₁ e₂ := .pair hc₁ hc₂ hnv₁ hp₁ hp₂
  have hj₂₁ : JoinTm v e₂ e₁ := .pair hc₂ hc₁ hnv₂ hp₂ hp₁
  intro root C₁ C₂ hctx p₁ p₂ o
  exact ⟨Ends.join_of_half hv hnbv hj₁₂ hbad₁ hctx p₁,
    Ends.join_of_half hv hnbv hj₂₁ hbad₂ hctx.symm p₂⟩

theorem listMapTm_closed (nilK consK : Name) : (listMapTm nilK consK).Closed := by
  intro i hi
  simp [listMapTm, patNil, patCons, Pat.spine, nilTm, consTm, Tm.Free] at hi

theorem listFilterTm_closed (nilK consK : Name) : (listFilterTm nilK consK).Closed := by
  intro i hi
  simp [listFilterTm, ifTm, patNil, patCons, Pat.spine, nilTm, consTm, Tm.Free] at hi

theorem listFoldLeftTm_closed (nilK consK : Name) : (listFoldLeftTm nilK consK).Closed := by
  intro i hi
  simp [listFoldLeftTm, patNil, patCons, Pat.spine, Tm.Free] at hi

theorem fusedMapFoldFn_closed {g f : Tm} (hg : g.Closed) (hf : f.Closed) :
    (fusedMapFoldFn g f).Closed := by
  intro i hi
  simp [fusedMapFoldFn, Tm.Free, Tm.Closed.free_iff hg, Tm.Closed.free_iff hf] at hi

theorem fusedFilterFoldFn_closed {p g : Tm} (hp : p.Closed) (hg : g.Closed) :
    (fusedFilterFoldFn p g).Closed := by
  intro i hi
  simp [fusedFilterFoldFn, ifTm, Tm.Free, Tm.Closed.free_iff hp, Tm.Closed.free_iff hg] at hi

theorem fusedMapFilterFoldFn_closed {f p g : Tm} (hf : f.Closed) (hp : p.Closed) (hg : g.Closed) :
    (fusedMapFilterFoldFn f p g).Closed := by
  intro i hi
  simp [fusedMapFilterFoldFn, ifTm, Tm.Free, Tm.Closed.free_iff hf, Tm.Closed.free_iff hp,
    Tm.Closed.free_iff hg] at hi

theorem listTm_noDrec (nilK consK : Name) : ∀ (xs : List Tm),
    (∀ x ∈ xs, x.NoDrec) → (listTm nilK consK xs).NoDrec
  | [], _ => by simp [listTm, nilTm, Tm.NoDrec]
  | x :: xs, h => ⟨⟨trivial, h x (by simp)⟩, listTm_noDrec nilK consK xs (fun y hy => h y (by simp [hy]))⟩

theorem map_fold_ctxEquiv {S : Sig} {nilK consK : Name} {f g init : Tm}
    (pf : PureFn f) (pg : PureFn2 g)
    (hinit : Value init) (hinitc : init.Closed) (hinitnd : init.NoDrec)
    (hfnd : f.NoDrec) (hgnd : g.NoDrec)
    (xs : List Tm) (hvs : ∀ x ∈ xs, Value x) (hcs : ∀ x ∈ xs, x.Closed) (hsnd : ∀ x ∈ xs, x.NoDrec) :
    CtxEquiv S
      (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
        (Tm.app (Tm.app (listMapTm nilK consK) f) (listTm nilK consK xs)))
      (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) (fusedMapFoldFn g f)) init)
        (listTm nilK consK xs)) := by
  have ⟨hp1, hp2⟩ := fuse_map_fold_psteps (nilK := nilK) (consK := consK) pf pg hinit hinitc xs hvs hcs
  have hval : Value (xs.foldl (fun acc x => pg.eval acc (pf.eval x)) init) := by
    clear hinitc hinitnd hfnd hgnd hcs hsnd hp1 hp2
    induction xs generalizing init with
    | nil => exact hinit
    | cons x tl ih =>
      exact ih (pg.eval_val init (pf.eval x) hinit (pf.eval_val x (hvs x (by simp))))
        (fun y hy => hvs y (List.mem_cons_of_mem _ hy))
  have hnd1 : Tm.NoDrec (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (listMapTm nilK consK) f) (listTm nilK consK xs))) := by
    refine ⟨⟨⟨?_, hgnd⟩, hinitnd⟩, ⟨⟨?_, hfnd⟩, listTm_noDrec nilK consK xs hsnd⟩⟩
    · simp [listFoldLeftTm, patNil, patCons, Pat.spine, Tm.NoDrec]
    · simp [listMapTm, patNil, patCons, Pat.spine, nilTm, consTm, Tm.NoDrec]
  have hnbv := (hp1.noDrec hnd1).noBadDrecOuter
  have hc1 : Tm.Closed (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (listMapTm nilK consK) f) (listTm nilK consK xs))) := fun i hi => by
    simp only [Tm.Free] at hi
    rcases hi with ((hi | hi) | hi) | ((hi | hi) | hi)
    · exact listFoldLeftTm_closed nilK consK i hi
    · exact pg.closed i hi
    · exact hinitc i hi
    · exact listMapTm_closed nilK consK i hi
    · exact pf.closed i hi
    · exact listTm_closed nilK consK hcs i hi
  have hc2 : Tm.Closed (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) (fusedMapFoldFn g f)) init)
      (listTm nilK consK xs)) := fun i hi => by
    simp only [Tm.Free] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · exact listFoldLeftTm_closed nilK consK i hi
    · exact fusedMapFoldFn_closed pg.closed pf.closed i hi
    · exact hinitc i hi
    · exact listTm_closed nilK consK hcs i hi
  have hnv1 : ¬ Value (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (listMapTm nilK consK) f) (listTm nilK consK xs))) := fun h => by
    cases h with | ctorApp _ hh _ => simp [listFoldLeftTm, Tm.head] at hh
  have hnv2 : ¬ Value (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) (fusedMapFoldFn g f)) init)
      (listTm nilK consK xs)) := fun h => by
    cases h with | ctorApp _ hh _ => simp [listFoldLeftTm, Tm.head] at hh
  exact ctxEquiv_of_pure_join hval hnbv trivial trivial hnv1 hnv2 hc1 hc2 hp1 hp2

theorem filter_fold_ctxEquiv {S : Sig} {nilK consK : Name} {p g init : Tm}
    (pp : PurePred p) (pg : PureFn2 g)
    (hinit : Value init) (hinitc : init.Closed) (hinitnd : init.NoDrec)
    (hpnd : p.NoDrec) (hgnd : g.NoDrec)
    (xs : List Tm) (hvs : ∀ x ∈ xs, Value x) (hcs : ∀ x ∈ xs, x.Closed) (hsnd : ∀ x ∈ xs, x.NoDrec) :
    CtxEquiv S
      (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
        (Tm.app (Tm.app (listFilterTm nilK consK) p) (listTm nilK consK xs)))
      (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) (fusedFilterFoldFn p g)) init)
        (listTm nilK consK xs)) := by
  have ⟨hp1, hp2⟩ := fuse_filter_fold_psteps (nilK := nilK) (consK := consK) pp pg hinit hinitc xs hvs hcs
  have hval : Value (xs.foldl (fun acc x => if pp.eval x then pg.eval acc x else acc) init) := by
    clear hinitc hinitnd hpnd hgnd hcs hsnd hp1 hp2
    induction xs generalizing init with
    | nil => exact hinit
    | cons x tl ih =>
      refine ih ?_ (fun y hy => hvs y (List.mem_cons_of_mem _ hy))
      dsimp only
      split
      · exact pg.eval_val init x hinit (hvs x (by simp))
      · exact hinit
  have hnd1 : Tm.NoDrec (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (listFilterTm nilK consK) p) (listTm nilK consK xs))) := by
    refine ⟨⟨⟨?_, hgnd⟩, hinitnd⟩, ⟨⟨?_, hpnd⟩, listTm_noDrec nilK consK xs hsnd⟩⟩
    · simp [listFoldLeftTm, patNil, patCons, Pat.spine, Tm.NoDrec]
    · simp [listFilterTm, patNil, patCons, Pat.spine, ifTm, nilTm, consTm, Tm.NoDrec]
  have hnbv := (hp1.noDrec hnd1).noBadDrecOuter
  have hc1 : Tm.Closed (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (listFilterTm nilK consK) p) (listTm nilK consK xs))) := fun i hi => by
    simp only [Tm.Free] at hi
    rcases hi with ((hi | hi) | hi) | ((hi | hi) | hi)
    · exact listFoldLeftTm_closed nilK consK i hi
    · exact pg.closed i hi
    · exact hinitc i hi
    · exact listFilterTm_closed nilK consK i hi
    · exact pp.closed i hi
    · exact listTm_closed nilK consK hcs i hi
  have hc2 : Tm.Closed (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) (fusedFilterFoldFn p g)) init)
      (listTm nilK consK xs)) := fun i hi => by
    simp only [Tm.Free] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · exact listFoldLeftTm_closed nilK consK i hi
    · exact fusedFilterFoldFn_closed pp.closed pg.closed i hi
    · exact hinitc i hi
    · exact listTm_closed nilK consK hcs i hi
  have hnv1 : ¬ Value (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (listFilterTm nilK consK) p) (listTm nilK consK xs))) := fun h => by
    cases h with | ctorApp _ hh _ => simp [listFoldLeftTm, Tm.head] at hh
  have hnv2 : ¬ Value (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) (fusedFilterFoldFn p g)) init)
      (listTm nilK consK xs)) := fun h => by
    cases h with | ctorApp _ hh _ => simp [listFoldLeftTm, Tm.head] at hh
  exact ctxEquiv_of_pure_join hval hnbv trivial trivial hnv1 hnv2 hc1 hc2 hp1 hp2

theorem map_filter_fold_ctxEquiv {S : Sig} {nilK consK : Name} {f p g init : Tm}
    (pf : PureFn f) (pp : PurePred p) (pg : PureFn2 g)
    (hinit : Value init) (hinitc : init.Closed) (hinitnd : init.NoDrec)
    (hfnd : f.NoDrec) (hpnd : p.NoDrec) (hgnd : g.NoDrec)
    (xs : List Tm) (hvs : ∀ x ∈ xs, Value x) (hcs : ∀ x ∈ xs, x.Closed) (hsnd : ∀ x ∈ xs, x.NoDrec) :
    CtxEquiv S
      (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
        (Tm.app (Tm.app (listFilterTm nilK consK) p)
          (Tm.app (Tm.app (listMapTm nilK consK) f) (listTm nilK consK xs))))
      (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) (fusedMapFilterFoldFn f p g)) init)
        (listTm nilK consK xs)) := by
  have ⟨hp1, hp2⟩ := fuse_map_filter_fold_psteps (nilK := nilK) (consK := consK) pf pp pg hinit hinitc xs hvs hcs
  have hval : Value (xs.foldl (fun acc x => let y := pf.eval x; if pp.eval y then pg.eval acc y else acc) init) := by
    clear hinitc hinitnd hfnd hpnd hgnd hcs hsnd hp1 hp2
    induction xs generalizing init with
    | nil => exact hinit
    | cons x tl ih =>
      refine ih ?_ (fun y hy => hvs y (List.mem_cons_of_mem _ hy))
      dsimp only
      split
      · exact pg.eval_val init (pf.eval x) hinit (pf.eval_val x (hvs x (by simp)))
      · exact hinit
  have hnd1 : Tm.NoDrec (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (listFilterTm nilK consK) p)
        (Tm.app (Tm.app (listMapTm nilK consK) f) (listTm nilK consK xs)))) := by
    refine ⟨⟨⟨?_, hgnd⟩, hinitnd⟩, ⟨⟨?_, hpnd⟩, ⟨⟨?_, hfnd⟩, listTm_noDrec nilK consK xs hsnd⟩⟩⟩
    · simp [listFoldLeftTm, patNil, patCons, Pat.spine, Tm.NoDrec]
    · simp [listFilterTm, patNil, patCons, Pat.spine, ifTm, nilTm, consTm, Tm.NoDrec]
    · simp [listMapTm, patNil, patCons, Pat.spine, nilTm, consTm, Tm.NoDrec]
  have hnbv := (hp1.noDrec hnd1).noBadDrecOuter
  have hc1 : Tm.Closed (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (listFilterTm nilK consK) p)
        (Tm.app (Tm.app (listMapTm nilK consK) f) (listTm nilK consK xs)))) := fun i hi => by
    simp only [Tm.Free] at hi
    rcases hi with ((hi | hi) | hi) | ((hi | hi) | ((hi | hi) | hi))
    · exact listFoldLeftTm_closed nilK consK i hi
    · exact pg.closed i hi
    · exact hinitc i hi
    · exact listFilterTm_closed nilK consK i hi
    · exact pp.closed i hi
    · exact listMapTm_closed nilK consK i hi
    · exact pf.closed i hi
    · exact listTm_closed nilK consK hcs i hi
  have hc2 : Tm.Closed (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) (fusedMapFilterFoldFn f p g)) init)
      (listTm nilK consK xs)) := fun i hi => by
    simp only [Tm.Free] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · exact listFoldLeftTm_closed nilK consK i hi
    · exact fusedMapFilterFoldFn_closed pf.closed pp.closed pg.closed i hi
    · exact hinitc i hi
    · exact listTm_closed nilK consK hcs i hi
  have hnv1 : ¬ Value (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) g) init)
      (Tm.app (Tm.app (listFilterTm nilK consK) p)
        (Tm.app (Tm.app (listMapTm nilK consK) f) (listTm nilK consK xs)))) := fun h => by
    cases h with | ctorApp _ hh _ => simp [listFoldLeftTm, Tm.head] at hh
  have hnv2 : ¬ Value (Tm.app (Tm.app (Tm.app (listFoldLeftTm nilK consK) (fusedMapFilterFoldFn f p g)) init)
      (listTm nilK consK xs)) := fun h => by
    cases h with | ctorApp _ hh _ => simp [listFoldLeftTm, Tm.head] at hh
  exact ctxEquiv_of_pure_join hval hnbv trivial trivial hnv1 hnv2 hc1 hc2 hp1 hp2

end PureJoin

end Flick.Equiv
