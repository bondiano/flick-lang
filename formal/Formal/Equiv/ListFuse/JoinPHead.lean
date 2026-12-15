import Formal.Equiv.ListFuse.JoinMatch

namespace Flick.Equiv

section PureJoin

open Flick.Elab

theorem TypAt.pstep {e e' : Tm} (ht : TypAt S e) (hs : PStep emptyRoots e e') : TypAt S e' := by
  obtain ⟨Ψ, Θ, t, φ, h⟩ := ht
  cases hs with
  | head hE hh =>
    obtain ⟨_, _, _, _, hr, _, _, back, -⟩ := ctx_typing _ hE hh.not_value h
    exact ⟨_, _, _, _, back.id [] _ (by simpa using pure_preservation hr hh)⟩
  | glob _ hg => simp [emptyRoots] at hg

theorem pair_pstep_catchup {v r₁ r₁' r₂ : Tm} (hv : Value v) (hnbv : ¬ v.HasBadDrecOuter)
    (ht : TypAt S r₁) (hc₂ : r₂.Closed) (hna : ¬ Value r₁)
    (hpa : PSteps emptyRoots r₁ v) (hpb : PSteps emptyRoots r₂ v)
    (hs : PStep emptyRoots r₁ r₁') :
    ∃ r₂', PSteps emptyRoots r₂ r₂' ∧ JoinTm v r₁' r₂' := by
  cases hpa with
  | refl => exact (hna hv).elim
  | step hstep hpa' =>
    have hdet := hstep.det hs
    rw [hdet] at hpa'
    by_cases hv₁' : Value r₁'
    · have heqv := psteps_of_value hv₁' hpa'
      cases heqv
      exact ⟨_, hpb, JoinTm.refl _ _ hnbv⟩
    · obtain ⟨_, _, _, _, hb⟩ := ht.pstep hs
      exact ⟨r₂, .refl, .pair (closed_of_typ hb) hc₂ hv₁' hpa' hpb⟩

theorem phead_join {v : Tm} (hv : Value v) (hnbv : ¬ v.HasBadDrecOuter) {r₁ r₁' r₂ : Tm}
    (ht : TypAt S r₁) (hjr : JoinTm v r₁ r₂) (hh : PHead r₁ r₁') :
    ∃ r₂', PSteps emptyRoots r₂ r₂' ∧ JoinTm v r₁' r₂' := by
  cases hh with
  | beta hv₁ =>
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.beta hv₁))
    | app hjf hjw =>
      cases hjf with
      | lam hjb => exact ⟨_, PSteps.head (.beta (hjw.val hv₁)), hjb.subst (JoinValSubst.inst (by simp [hv₁]) (.cons hjw .nil))⟩
      | pair _ _ hna _ _ => exact (hna .lam).elim
  | fix hv₁ =>
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.fix hv₁))
    | app hjf hjw =>
      cases hjf with
      | fix hjf' =>
        exact ⟨_, PSteps.head (.fix (hjw.val hv₁)),
          hjf'.subst (JoinValSubst.inst
            (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hv₁; rcases List.mem_cons.mp hw with rfl | hw; exact .fix; cases hw)
            (.cons hjw (.cons (.fix hjf') .nil)))⟩
      | pair _ _ hna _ _ => exact (hna .fix).elim
  | let_ hv₁ =>
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.let_ hv₁))
    | let_ hjw hjb =>
      exact ⟨_, PSteps.head (.let_ (hjw.val hv₁)), hjb.subst (JoinValSubst.inst (by simp [hv₁]) (.cons hjw .nil))⟩
  | letrec =>
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty .letrec)
    | letrec hjf hjb =>
      exact ⟨_, PSteps.head .letrec, hjb.subst (JoinValSubst.inst (by simp [Value.fix]) (.cons (.fix hjf) .nil))⟩
  | proj hv₁ hf =>
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.proj hv₁ hf))
    | proj hjw =>
      rcases hjw.field hv₁ _ with ⟨hn, _⟩ | ⟨w₁', w₂, hf₁, hf₂, hjw'⟩
      · rw [hf] at hn; cases hn
      · rw [hf] at hf₁; cases hf₁
        exact ⟨_, PSteps.head (.proj (hjw.val hv₁) hf₂), hjw'⟩
  | update hv₁ hw₁ hsf =>
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.update hv₁ hw₁ hsf))
    | update hjv hju =>
      rcases hjv.setField hv₁ hju _ with ⟨hn, _⟩ | ⟨u₁, u₂, hsf₁, hsf₂, hjv'⟩
      · rw [hsf] at hn; cases hn
      · rw [hsf] at hsf₁; cases hsf₁
        exact ⟨_, PSteps.head (.update (hjv.val hv₁) (hju.val hw₁) hsf₂), hjv'⟩
  | matchYes hv₁ hm =>
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.matchYes hv₁ hm))
    | match_ hjw hja =>
      obtain ⟨_, _, _, _, _, h₁, hA⟩ := match_typ_inv ht
      obtain ⟨b₂, r₂', rfl, hc⟩ := match_acons_join hv hv₁ hjw (h₁.valueAny hv₁ .pure) hA hja
      rcases hc with ⟨hn₁, _, _⟩ | ⟨δ₁, δ₂, hm₁, hm₂, hjb⟩
      · rw [hm] at hn₁; cases hn₁
      · rw [hm] at hm₁; cases hm₁
        exact ⟨_, PSteps.head (.matchYes (hjw.val hv₁) hm₂), hjb⟩
  | matchNo hv₁ hm =>
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.matchNo hv₁ hm))
    | match_ hjw hja =>
      obtain ⟨_, _, _, _, _, h₁, hA⟩ := match_typ_inv ht
      obtain ⟨b₂, r₂', rfl, hc⟩ := match_acons_join hv hv₁ hjw (h₁.valueAny hv₁ .pure) hA hja
      rcases hc with ⟨_, hn₂, hjm⟩ | ⟨δ₁, _, hm₁, _, _⟩
      · exact ⟨_, PSteps.head (.matchNo (hjw.val hv₁) hn₂), hjm⟩
      · rw [hm] at hm₁; cases hm₁
  | guardYes hv₁ hm =>
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.guardYes hv₁ hm))
    | match_ hjw hja =>
      obtain ⟨_, _, _, _, _, h₁, hA⟩ := match_typ_inv ht
      obtain ⟨g₂, b₂, r₂', rfl, hc⟩ := match_aguard_join hv hv₁ hjw (h₁.valueAny hv₁ .pure) hA hja
      rcases hc with ⟨hn₁, _, _⟩ | ⟨δ₁, δ₂, hm₁, hm₂, hjm⟩
      · rw [hm] at hn₁; cases hn₁
      · rw [hm] at hm₁; cases hm₁
        exact ⟨_, PSteps.head (.guardYes (hjw.val hv₁) hm₂), hjm⟩
  | guardNo hv₁ hm =>
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.guardNo hv₁ hm))
    | match_ hjw hja =>
      obtain ⟨_, _, _, _, _, h₁, hA⟩ := match_typ_inv ht
      obtain ⟨g₂, b₂, r₂', rfl, hc⟩ := match_aguard_join hv hv₁ hjw (h₁.valueAny hv₁ .pure) hA hja
      rcases hc with ⟨_, hn₂, hjm⟩ | ⟨δ₁, _, hm₁, _, _⟩
      · exact ⟨_, PSteps.head (.guardNo (hjw.val hv₁) hn₂), hjm⟩
      · rw [hm] at hm₁; cases hm₁
  | tryVal hv₁ =>
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.tryVal hv₁))
    | try_ hjw _ => exact ⟨_, PSteps.head (.tryVal (hjw.val hv₁)), hjw⟩
  | intEq =>
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty .intEq)
    | app hj1 hj2 =>
      obtain rfl := hj2.lit_right_of_val
      cases hj1 with
      | pair _ _ hna _ _ => exact (hna (.constApp (c := .intEq) rfl .lit)).elim
      | app hjc hj1' =>
        obtain rfl := hj1'.lit_right_of_val
        cases hjc with
        | const => exact ⟨_, PSteps.head .intEq, .lit⟩
        | pair _ _ hna _ _ => exact (hna .const).elim
  | funcRef hv₁ =>
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.funcRef hv₁))
    | app hjc hjw =>
      cases hjc with
      | const => exact ⟨_, PSteps.head (.funcRef (hjw.val hv₁)), hjw⟩
      | pair _ _ hna _ _ => exact (hna .const).elim
  | hwithVal hv₁ =>
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.hwithVal hv₁))
    | hwith hjal hjr' hjw => exact ⟨_, PSteps.head (.hwithVal (hjw.val hv₁)), .app hjr' hjw⟩
  | hctlTail hEi hk hw =>
    subst hk
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.hctlTail hEi rfl hw))
    | hctl hjal hjr' hjw hjk =>
      obtain ⟨Ei₂, hrel, rfl⟩ := JoinTm.decomp_hole hv hEi hjk
      exact ⟨_, PSteps.head (.hctlTail (RelFrames.ok hrel hEi) rfl (hjw.val hw)),
        .hwith hjal hjr' (RelFrames.plug hrel hjw)⟩
  | hctlDisc hEi hk hw =>
    subst hk
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.hctlDisc hEi rfl hw))
    | hctl hjal hjr' hjw hjk =>
      obtain ⟨Ei₂, hrel, rfl⟩ := JoinTm.decomp_hole hv hEi hjk
      exact ⟨_, PSteps.head (.hctlDisc (RelFrames.ok hrel hEi) rfl (hjw.val hw)),
        .hwith hjal hjr' (RelFrames.plug hrel (.unw hjw))⟩
  | hresVal hA ha hw =>
    subst ha
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.hresVal hA rfl hw))
    | hres hja hjw =>
      obtain ⟨A₂, hrel, rfl⟩ := JoinTm.decomp_hole hv hA hja
      exact ⟨_, PSteps.head (.hresVal (RelFrames.ok hrel hA) rfl (hjw.val hw)), .hdone (RelFrames.plug hrel hjw)⟩
  | hdoneVal hv₁ =>
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.hdoneVal hv₁))
    | hdone hjw => exact ⟨_, PSteps.head (.hdoneVal (hjw.val hv₁)), hjw⟩
  | hkeepVal hv₁ =>
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.hkeepVal hv₁))
    | hkeep _ hjw => exact ⟨_, PSteps.head (.hkeepVal (hjw.val hv₁)), hjw⟩
  | hkarmVal hEi hk hw =>
    subst hk
    cases hjr with
    | pair _ hc₂ hna hpa hpb => exact pair_pstep_catchup hv hnbv ht hc₂ hna hpa hpb (.head okE_empty (.hkarmVal hEi rfl hw))
    | hkarm hjal hjw hjk =>
      obtain ⟨Ei₂, hrel, rfl⟩ := JoinTm.decomp_hole hv hEi hjk
      exact ⟨_, PSteps.head (.hkarmVal (RelFrames.ok hrel hEi) rfl (hjw.val hw)), .hkeep hjal (RelFrames.plug hrel hjw)⟩


end PureJoin

end Flick.Equiv
