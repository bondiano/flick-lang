import Formal.Equiv.ListFuse.JoinCtx

namespace Flick.Equiv

section PureJoin

open Flick.Elab

/-- A term joined to a value on a spine of fields is one. -/
theorem JoinTm.dspine {v a : Tm} : ∀ {b}, Value a → a.DSpine → JoinTm v a b → b.DSpine := by
  induction a with
  | rnil => intro b ha _ h; cases h with | rnil => trivial | pair _ _ hna _ _ => exact (hna ha).elim
  | rcons l e r _ ihr =>
    intro b ha hs h
    cases h with
    | rcons _ h₂ => have := ihr (by cases ha; assumption) hs h₂; exact this
    | pair _ _ hna _ _ => exact (hna ha).elim
  | _ => intro _ _ hs; simp [Tm.DSpine] at hs

theorem rhead_join {v : Tm} (hv : Value v)
    {root : Roots} {Λ₁ Λ₂ : List Rgn} {μ₁ μ₂ : List Tm} {r₁ r₁' r₂ : Tm}
    {Λ₁' : List Rgn} {μ₁' : List Tm}
    (ht : TypAt S r₁) (hΛ : All2 (RgnJoin v) Λ₁ Λ₂) (hμ : All2 (MemJoin v) μ₁ μ₂)
    (hjr : JoinTm v r₁ r₂) (hh : RHead Λ₁ μ₁ r₁ Λ₁' μ₁' r₁') :
    ∃ Λ₂' μ₂' r₂',
      RHead Λ₂ μ₂ r₂ Λ₂' μ₂' r₂' ∧
      All2 (RgnJoin v) Λ₁' Λ₂' ∧ All2 (MemJoin v) μ₁' μ₂' ∧ JoinTm v r₁' r₂' := by
  have not_pair : ¬ Value r₁ → PSteps emptyRoots r₁ v → False :=
    fun hna hpa => pair_not_step (root := root) hv (fun h => by cases h) hpa hna (Step.rt okE_empty hh)
  cases hh with
  | refMake hv₁ =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | app hjc hjv =>
      cases hjc with
      | const =>
        refine ⟨Λ₂, μ₂ ++ [_], .loc μ₂.length, .refMake (hjv.val hv₁),
          hΛ, all2_append hμ (.cons hjv .nil), ?_⟩
        rw [all2_length hμ]; exact .loc
      | pair _ _ hna _ _ => exact (hna .const).elim
  | refGet hμ₁ hnc =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | app hjc hjl =>
      cases hjc with
      | const =>
        obtain rfl := hjl.loc_right_of_val
        obtain ⟨v₂, hμ₂, hjv⟩ := all2_getElem? hμ _ _ hμ₁
        have hnc₂ : ¬ v₂.IsCell := fun hc => hnc ((MemJoin.isCell hv hjv).mpr hc)
        exact ⟨Λ₂, μ₂, v₂, .refGet hμ₂ hnc₂, hΛ, hμ, hjv⟩
      | pair _ _ hna _ _ => exact (hna .const).elim
  | refGetCell hμ₁ hc =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | app hjc hjl =>
      cases hjc with
      | const =>
        obtain rfl := hjl.loc_right_of_val
        obtain ⟨c₂, hμ₂, hjc⟩ := all2_getElem? hμ _ _ hμ₁
        have hc₂ : c₂.IsCell := (MemJoin.isCell hv hjc).mp hc
        exact ⟨Λ₂, μ₂, .todo, .refGetCell hμ₂ hc₂, hΛ, hμ, .todo⟩
      | pair _ _ hna _ _ => exact (hna .const).elim
  | refSet hv₁ hlt =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | app hj1 hjv =>
      cases hj1 with
      | app hjc hjl =>
        cases hjc with
        | const =>
          obtain rfl := hjl.loc_right_of_val
          exact ⟨Λ₂, μ₂.set _ _, .lit .unit,
            .refSet (hjv.val hv₁) (all2_length hμ ▸ hlt), hΛ, all2_set _ hμ hjv, .lit⟩
        | pair _ _ hna _ _ => exact (hna .const).elim
      | pair _ _ hna _ _ => exact (hna (.constApp rfl .loc)).elim
  | await =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | await hjt =>
      cases hjt with
      | task hje => exact ⟨Λ₂, μ₂, _, .await, hΛ, hμ, hje⟩
      | pair _ _ hna _ _ => exact (hna .task).elim
  | lazy =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | lazy hje =>
      refine ⟨Λ₂, μ₂ ++ [.lazy _], .loc μ₂.length, .lazy, hΛ, all2_append hμ (.cons (.lazy hje) .nil), ?_⟩
      rw [all2_length hμ]; exact .loc
  | forcePending hμ₁ =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | force hjl =>
      obtain rfl := hjl.loc_right_of_val
      obtain ⟨c₂, hμ₂, hjc⟩ := all2_getElem? hμ _ _ hμ₁
      obtain ⟨e₂, rfl, hje⟩ := MemJoin.lazy_inv hv hjc
      exact ⟨Λ₂, μ₂.set _ (.running e₂), .settle _ e₂,
        .forcePending hμ₂, hΛ, all2_set _ hμ (.force hje), .settle hje⟩
  | forceDone hμ₁ =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | force hjl =>
      obtain rfl := hjl.loc_right_of_val
      obtain ⟨c₂, hμ₂, hjc⟩ := all2_getElem? hμ _ _ hμ₁
      obtain ⟨o₂, rfl, hjo⟩ := MemJoin.done_inv hv hjc
      exact ⟨Λ₂, μ₂, o₂, .forceDone hμ₂, hΛ, hμ, hjo⟩
  | forceRunning hμ₁ hnl hnd =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | force hjl =>
      obtain rfl := hjl.loc_right_of_val
      obtain ⟨c₂, hμ₂, hjc⟩ := all2_getElem? hμ _ _ hμ₁
      refine ⟨Λ₂, μ₂, .todo, .forceRunning hμ₂ ?_ ?_, hΛ, hμ, .todo⟩
      · intro e he; subst he; obtain ⟨a₁, he', _⟩ := hjc.lazy_left hv; exact hnl _ he'
      · intro o ho; subst ho; obtain ⟨o₁, he', _⟩ := hjc.await_left hv; exact hnd _ he'
  | settleVal hv₁ =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | settle hjv =>
      exact ⟨Λ₂, settleCell μ₂ _ _, _, .settleVal (hjv.val hv₁), hΛ, MemJoin.settleCell hv hμ hjv, hjv⟩
  | settleRaise hv₁ =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | settle hjr' =>
      obtain ⟨v₂, rfl, hjv⟩ := hjr'.raise_right hv hv₁
      exact ⟨Λ₂, settleCell μ₂ _ (.raise v₂), .raise v₂,
        .settleRaise (hjv.val hv₁), hΛ, MemJoin.settleCell hv hμ (.raise hjv), .raise hjv⟩
  | settleUnw =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | settle hju =>
      obtain ⟨a₂, rfl, hja⟩ := hju.unw_right hv
      exact ⟨Λ₂, resetCell μ₂ _, .unw _ _ a₂,
        .settleUnw, hΛ, MemJoin.resetCell hv hμ, .unw hja⟩
  | tryRaise hv₁ =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | try_ hjr' hjal =>
      obtain ⟨v₂, rfl, hjv⟩ := hjr'.raise_right hv hv₁
      exact ⟨Λ₂, μ₂, _, .tryRaise (hjv.val hv₁), hΛ, hμ, .handle hjv hjal⟩
  | handleYes hv₁ hm =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | handle hjw hjal =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hw, hU, hsub, hA⟩ := handle_typ_inv ht
      obtain ⟨b₂, r₂', rfl, hc⟩ := handle_acons_join hv hv₁ hjw (.errVal hw hU hsub) hA hjal
      rcases hc with ⟨hn₁, _, _⟩ | ⟨δ₁, δ₂, hm₁, hm₂, hjb⟩
      · rw [hm] at hn₁; cases hn₁
      · rw [hm] at hm₁; cases hm₁
        exact ⟨Λ₂, μ₂, _, .handleYes (hjw.val hv₁) hm₂, hΛ, hμ, hjb⟩
  | handleNo hv₁ hm =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | handle hjw hjal =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hw, hU, hsub, hA⟩ := handle_typ_inv ht
      obtain ⟨b₂, r₂', rfl, hc⟩ := handle_acons_join hv hv₁ hjw (.errVal hw hU hsub) hA hjal
      rcases hc with ⟨_, hn₂, hjh⟩ | ⟨δ₁, _, hm₁, _, _⟩
      · exact ⟨Λ₂, μ₂, _, .handleNo (hjw.val hv₁) hn₂, hΛ, hμ, hjh⟩
      · rw [hm] at hm₁; cases hm₁
  | hguardYes hv₁ hm =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | handle hjw hjal =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hw, hU, hsub, hA⟩ := handle_typ_inv ht
      obtain ⟨g₂, b₂, r₂', rfl, hc⟩ := handle_aguard_join hv hv₁ hjw (.errVal hw hU hsub) hA hjal
      rcases hc with ⟨hn₁, _, _⟩ | ⟨δ₁, δ₂, hm₁, hm₂, hjm⟩
      · rw [hm] at hn₁; cases hn₁
      · rw [hm] at hm₁; cases hm₁
        exact ⟨Λ₂, μ₂, _, .hguardYes (hjw.val hv₁) hm₂, hΛ, hμ, hjm⟩
  | hguardNo hv₁ hm =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | handle hjw hjal =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hw, hU, hsub, hA⟩ := handle_typ_inv ht
      obtain ⟨g₂, b₂, r₂', rfl, hc⟩ := handle_aguard_join hv hv₁ hjw (.errVal hw hU hsub) hA hjal
      rcases hc with ⟨_, hn₂, hjh⟩ | ⟨δ₁, _, hm₁, _, _⟩
      · exact ⟨Λ₂, μ₂, _, .hguardNo (hjw.val hv₁) hn₂, hΛ, hμ, hjh⟩
      · rw [hm] at hm₁; cases hm₁
  | handleNil hv₁ =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | handle hjw hjal =>
      rw [hjal.norm_anil hv]
      exact ⟨Λ₂, μ₂, _, .handleNil (hjw.val hv₁), hΛ, hμ, .raise hjw⟩
  | scopeRun hf₁ =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | app hjc hjf =>
      cases hjc with
      | const =>
        exact ⟨Λ₂, μ₂, _, .scopeRun (hjf.val hf₁), hΛ, hμ,
          .scope (.app (hjf.rename (· + 1)) .var)⟩
      | pair _ _ hna _ _ => exact (hna .const).elim
  | useLease hv₁ hf₁ =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | app hj1 hjf =>
      cases hj1 with
      | app hjc hjv =>
        cases hjc with
        | const =>
          exact ⟨Λ₂, μ₂, _, .useLease (hjv.val hv₁) (hjf.val hf₁), hΛ, hμ,
            .scope (.app (hjf.rename (· + 1)) (.app .const (.rcons .var
              (.rcons (hjv.rename (· + 1)) .rnil))))⟩
        | pair _ _ hna _ _ => exact (hna .const).elim
      | pair _ _ hna _ _ => exact (hna (.constApp rfl hv₁)).elim
  | leaseGet hw₁ hs₁ ho₁ hx₁ hp₁ hl₁ =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | app hjc hjl =>
      cases hjc with
      | const =>
        cases hjl with
        | app hjc' hjw =>
          cases hjc' with
          | const =>
            rcases JoinTm.field hw₁ hjw "own" with ⟨hn, -⟩ | ⟨o₁, o₂, ho₁', ho₂, hjo⟩
            · rw [ho₁] at hn; cases hn
            rw [ho₁] at ho₁'; cases ho₁'
            obtain rfl := hjo.own_right_of_val
            rcases JoinTm.field hw₁ hjw "val" with ⟨hn, -⟩ | ⟨x₁, x₂, hx₁', hx₂, hjx⟩
            · rw [hx₁] at hn; cases hn
            rw [hx₁] at hx₁'; cases hx₁'
            obtain ⟨g₂, hp₂, hg⟩ := all2_getElem? hΛ _ _ hp₁
            exact ⟨Λ₂, μ₂, x₂, .leaseGet (hjw.val hw₁) (JoinTm.dspine hw₁ hs₁ hjw) ho₂ hx₂ hp₂ (hg.live ▸ hl₁),
              hΛ, hμ, hjx⟩
          | pair _ _ hna _ _ => exact (hna .const).elim
        | pair _ _ hna _ _ => exact (hna (.constApp rfl hw₁)).elim
      | pair _ _ hna _ _ => exact (hna .const).elim
  | scope =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | scope hje =>
      refine ⟨Λ₂ ++ [Rgn.new], μ₂, .inside Λ₂.length _, .scope,
        all2_append hΛ (.cons ⟨rfl, .nil, .nil⟩ .nil), hμ, ?_⟩
      rw [all2_length hΛ]
      exact .inside (hje.subst (JoinValSubst.inst (by simp [Value.own]) (.cons .own .nil)))
  | open_ hp₁ hl₁ =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | app hjc hjo =>
      cases hjc with
      | const =>
        obtain rfl := hjo.own_right_of_val
        obtain ⟨g₂, hp₂, hg⟩ := all2_getElem? hΛ _ _ hp₁
        have hl₂ : g₂.live = true := hg.live ▸ hl₁
        exact ⟨setRgn Λ₂ _ ⟨g₂.live, g₂.kids, g₂.fins ++ [.app (.const .op) (.cap _)]⟩, μ₂, .cap _,
          .open_ hp₂ hl₂,
          all2_set _ hΛ ⟨hg.live, hg.kids, all2_append hg.fins (.cons (.app .const .cap) .nil)⟩,
          hμ, .cap⟩
      | pair _ _ hna _ _ => exact (hna .const).elim
  | op hp₁ hl₁ =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | app hjc hjcp =>
      cases hjc with
      | const =>
        obtain rfl := hjcp.cap_right_of_val
        obtain ⟨g₂, hp₂, hg⟩ := all2_getElem? hΛ _ _ hp₁
        exact ⟨Λ₂, μ₂, .lit .unit, .op hp₂ (hg.live ▸ hl₁), hΛ, hμ, .lit⟩
      | pair _ _ hna _ _ => exact (hna .const).elim
  | finRun hp₁ hl₁ hfw hfk hgf =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | inside hjw =>
      obtain ⟨g₂, hp₂, hg⟩ := all2_getElem? hΛ _ _ hp₁
      have hfins := hgf ▸ hg.fins
      obtain ⟨fs₂, f₂, hg₂f, hfs, hf₂⟩ := all2_concat_inv hfins
      have hfk₂ : ∀ k ∈ g₂.kids, Final k := all2_final_right hv hg.kids hfk
      exact ⟨setRgn Λ₂ _ ⟨g₂.live, g₂.kids ++ [f₂], fs₂⟩, μ₂, _,
        .finRun hp₂ (hg.live ▸ hl₁) (hjw.final hv hfw) hfk₂ hg₂f,
        all2_set _ hΛ ⟨hg.live, all2_append hg.kids (.cons hf₂ .nil), hfs⟩,
        hμ, .inside hjw⟩
  | close hp₁ hl₁ hfw hfk hgf =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | inside hjw =>
      obtain ⟨g₂, hp₂, hg⟩ := all2_getElem? hΛ _ _ hp₁
      have hg₂f : g₂.fins = [] := by
        cases hf₂ : g₂.fins with
        | nil => rfl
        | cons _ _ => have hfa := hg.fins; rw [hgf, hf₂] at hfa; cases hfa
      have hfk₂ : ∀ k ∈ g₂.kids, Final k := all2_final_right hv hg.kids hfk
      exact ⟨setRgn Λ₂ _ ⟨false, g₂.kids, []⟩, μ₂, _,
        .close hp₂ (hg.live ▸ hl₁) (hjw.final hv hfw) hfk₂ hg₂f,
        all2_set _ hΛ ⟨rfl, hg.kids, .nil⟩, hμ, hjw⟩
  | hctlRaise hEi hk hw =>
    subst hk
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | hctl hjal hjr' hjra hjk =>
      obtain ⟨w₂, rfl, hjw⟩ := hjra.raise_right hv hw
      obtain ⟨Ei₂, hrel, rfl⟩ := JoinTm.decomp_hole hv hEi hjk
      exact ⟨Λ₂, μ₂, _, .hctlRaise (RelFrames.ok hrel hEi) rfl (hjw.val hw),
        hΛ, hμ, .hwith hjal hjr' (RelFrames.plug hrel (.unw (.raise hjw)))⟩
  | hctlUnw hEi hk =>
    subst hk
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | hctl hjal hjr' hju hjk =>
      obtain ⟨a₂, rfl, hja⟩ := hju.unw_right hv
      obtain ⟨Ei₂, hrel, rfl⟩ := JoinTm.decomp_hole hv hEi hjk
      exact ⟨Λ₂, μ₂, _, .hctlUnw (RelFrames.ok hrel hEi) rfl,
        hΛ, hμ, .hwith hjal hjr' (RelFrames.plug hrel (.unw (.unw hja)))⟩
  | hresRaise hA ha hw =>
    subst ha
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | hres hja hjra =>
      obtain ⟨w₂, rfl, hjw⟩ := hjra.raise_right hv hw
      obtain ⟨A₂, hrel, rfl⟩ := JoinTm.decomp_hole hv hA hja
      exact ⟨Λ₂, μ₂, _, .hresRaise (RelFrames.ok hrel hA) rfl (hjw.val hw),
        hΛ, hμ, .hdone (RelFrames.plug hrel (.raise hjw))⟩
  | hresUnw hA ha =>
    subst ha
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | hres hja hju =>
      obtain ⟨b₂, rfl, hjb⟩ := hju.unw_right hv
      obtain ⟨A₂, hrel, rfl⟩ := JoinTm.decomp_hole hv hA hja
      exact ⟨Λ₂, μ₂, _, .hresUnw (RelFrames.ok hrel hA) rfl,
        hΛ, hμ, .hdone (RelFrames.plug hrel (.unw hjb))⟩
  | hkarmRaise hEi hk hw =>
    subst hk
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | hkarm hjal hjra hjk =>
      obtain ⟨w₂, rfl, hjw⟩ := hjra.raise_right hv hw
      obtain ⟨Ei₂, hrel, rfl⟩ := JoinTm.decomp_hole hv hEi hjk
      exact ⟨Λ₂, μ₂, _, .hkarmRaise (RelFrames.ok hrel hEi) rfl (hjw.val hw),
        hΛ, hμ, .hkeep hjal (RelFrames.plug hrel (.unw (.raise hjw)))⟩
  | hkarmUnw hEi hk =>
    subst hk
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | hkarm hjal hju hjk =>
      obtain ⟨a₂, rfl, hja⟩ := hju.unw_right hv
      obtain ⟨Ei₂, hrel, rfl⟩ := JoinTm.decomp_hole hv hEi hjk
      exact ⟨Λ₂, μ₂, _, .hkarmUnw (RelFrames.ok hrel hEi) rfl,
        hΛ, hμ, .hkeep hjal (RelFrames.plug hrel (.unw hja))⟩
  | hwithCatch =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | hwith _ _ hju =>
      obtain ⟨a₂, rfl, hja⟩ := hju.unw_right hv
      exact ⟨Λ₂, μ₂, a₂, .hwithCatch, hΛ, hμ, hja⟩
  | hdl =>
    cases hjr with
    | pair _ _ hna hpa _ => exact (not_pair hna hpa).elim
    | hdl hjal hjr' hje =>
      refine ⟨Λ₂ ++ [Rgn.new], μ₂ ++ [.lam .todo], .inside Λ₂.length (.hwith Λ₂.length μ₂.length _ _ _ _),
        .hdl, all2_append hΛ (.cons ⟨rfl, .nil, .nil⟩ .nil), all2_append hμ (.cons (.lam .todo) .nil), ?_⟩
      rw [all2_length hΛ, all2_length hμ]
      exact .inside (.hwith hjal hjr' hje)


end PureJoin

end Flick.Equiv
