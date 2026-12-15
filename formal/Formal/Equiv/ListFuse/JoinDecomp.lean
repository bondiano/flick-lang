import Formal.Equiv.ListFuse.JoinFrame

namespace Flick.Equiv

section PureJoin

open Flick.Elab

theorem JoinTm.frame_decomp {v : Tm} {F₁ : Frame} (hF₁ : F₁.ok)
    {a₁ t₂ : Tm} (h : JoinTm v (F₁.plug a₁) t₂) :
    (JoinTm v (F₁.plug a₁) t₂ ∧ (F₁.plug a₁).Closed ∧ t₂.Closed ∧ ¬ Value (F₁.plug a₁) ∧
      PSteps emptyRoots (F₁.plug a₁) v ∧ PSteps emptyRoots t₂ v) ∨
    (∃ F₂ a₂, RelFrame v F₁ F₂ ∧ t₂ = F₂.plug a₂ ∧ JoinTm v a₁ a₂) := by
  cases F₁ <;> simp only [Frame.plug] at h
  all_goals cases h with
    | pair hca hcb hna hpa hpb =>
      exact .inl ⟨.pair hca hcb hna hpa hpb, hca, hcb, hna, hpa, hpb⟩
    | _ =>
      first
        | exact .inr ⟨_, _, RelFrame.appL ‹_›, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.appR hF₁ ‹_›, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.let_ ‹_›, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.match_ ‹_›, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.rconsL ‹_›, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.rconsR hF₁ ‹_›, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.proj, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.updL ‹_›, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.updR hF₁ ‹_›, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.await, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.try_ ‹_›, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.raise, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.inside, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.hwith ‹_› ‹_›, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.hctlA ‹_› ‹_› ‹_›, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.hresB ‹_›, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.hdone, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.hkeep ‹_›, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.hkarmA ‹_› ‹_›, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.force, rfl, ‹_›⟩
        | exact .inr ⟨_, _, RelFrame.settle, rfl, ‹_›⟩

theorem JoinTm.decomp_nonval {v : Tm} :
    ∀ {E₁ : List Frame} {r₁ t₂ : Tm}, OkE E₁ → ¬ Value r₁ → JoinTm v (Flick.plug E₁ r₁) t₂ →
    (∃ E₂ r₂, All2 (RelFrame v) E₁ E₂ ∧ t₂ = Flick.plug E₂ r₂ ∧ JoinTm v r₁ r₂) ∨
    (∃ E_in E_out E_out₂ pair₁ pair₂, E₁ = E_in ++ E_out ∧ OkE E_in ∧ OkE E_out ∧
      All2 (RelFrame v) E_out E_out₂ ∧ t₂ = Flick.plug E_out₂ pair₂ ∧
      pair₁ = Flick.plug E_in r₁ ∧ pair₁.Closed ∧ pair₂.Closed ∧
      ¬ Value pair₁ ∧ PSteps emptyRoots pair₁ v ∧ PSteps emptyRoots pair₂ v) := by
  suffices h : ∀ (n : Nat) {E₁ : List Frame} {r₁ t₂ : Tm}, E₁.length = n →
      OkE E₁ → ¬ Value r₁ → JoinTm v (Flick.plug E₁ r₁) t₂ →
      (∃ E₂ r₂, All2 (RelFrame v) E₁ E₂ ∧ t₂ = Flick.plug E₂ r₂ ∧ JoinTm v r₁ r₂) ∨
      (∃ E_in E_out E_out₂ pair₁ pair₂, E₁ = E_in ++ E_out ∧ OkE E_in ∧ OkE E_out ∧
        All2 (RelFrame v) E_out E_out₂ ∧ t₂ = Flick.plug E_out₂ pair₂ ∧
        pair₁ = Flick.plug E_in r₁ ∧ pair₁.Closed ∧ pair₂.Closed ∧
        ¬ Value pair₁ ∧ PSteps emptyRoots pair₁ v ∧ PSteps emptyRoots pair₂ v) from
    fun {E₁ r₁ t₂} hE hnr hj => h E₁.length rfl hE hnr hj
  intro n
  induction n with
  | zero =>
    intro E₁ r₁ t₂ hlen _ _ hj
    cases E₁ with
    | nil => exact .inl ⟨[], t₂, .nil, rfl, hj⟩
    | cons => simp at hlen
  | succ n ih =>
    intro E₁ r₁ t₂ hlen hE hnr₁ hj
    rcases snoc_or E₁ with rfl | ⟨E_in, F_out, rfl⟩
    · simp at hlen
    · have hlen' : E_in.length = n := by simp at hlen; omega
      have hEin : OkE E_in := fun G hG => hE G (by simp [hG])
      have hFout : F_out.ok := hE F_out (by simp)
      rw [plug_snoc] at hj
      rcases JoinTm.frame_decomp hFout hj with
        ⟨_, hc1, hc2, hnp, hp1, hp2⟩ | ⟨F₂, a₂, hrelF, rfl, hj_in⟩
      · refine .inr ⟨E_in ++ [F_out], [], [], F_out.plug (Flick.plug E_in r₁), t₂, by simp, hE,
          OkE.nil, .nil, rfl, (plug_snoc E_in F_out r₁).symm, hc1, hc2, hnp, hp1, hp2⟩
      · rcases ih hlen' hEin hnr₁ hj_in with
          ⟨E₂', r₂, hrelE, rfl, hj_r⟩ |
          ⟨Ei, Eo, Eo₂, p₁, p₂, hsp, hEi, hEo, hro, rfl, hp, hc1, hc2, hnp, hp1, hp2⟩
        · exact .inl ⟨E₂' ++ [F₂], r₂, all2_append hrelE (.cons hrelF .nil),
            (plug_snoc _ _ _).symm, hj_r⟩
        · exact .inr ⟨Ei, Eo ++ [F_out], Eo₂ ++ [F₂], p₁, p₂, by simp [hsp], hEi,
            hEo.append hFout, all2_append hro (.cons hrelF .nil), (plug_snoc _ _ _).symm,
            hp, hc1, hc2, hnp, hp1, hp2⟩

theorem not_pstep_plug_hole {root : Roots} {E : List Frame} {p : Nat} {e' : Tm}
    (hE : OkE E) (h : PStep root (Flick.plug E (.hole p)) e') : False := by
  obtain ⟨E₀, r, _, hE₀, hr, hq, -, hs⟩ := h.inv
  obtain ⟨_, rfl⟩ := decomp_eq hr (hole_redex p) hE₀ hE hq.symm
  rcases hs with hh | ⟨_, he, _⟩
  · cases hh
  · cases he

theorem JoinTm.decomp_hole {v : Tm} (hv : Value v) {Ei₁ : List Frame} {p : Nat} {k₂ : Tm}
    (hEi₁ : OkE Ei₁) (hj : JoinTm v (Flick.plug Ei₁ (.hole p)) k₂) :
    ∃ Ei₂, All2 (RelFrame v) Ei₁ Ei₂ ∧ k₂ = Flick.plug Ei₂ (.hole p) := by
  rcases JoinTm.decomp_nonval hEi₁ (fun (h : Value (.hole p)) => by cases h) hj with
    ⟨Ei₂, r₂, hrel, rfl, hjr⟩ | ⟨Ei, _, _, pair₁, _, _, hEi, _, _, _, hp, _, _, _, hp1, _⟩
  · exact ⟨Ei₂, hrel, by rw [hjr.norm_hole hv]⟩
  · cases hp1 with
    | refl => exact absurd hv (not_value_plugs (fun (h : Value (.hole p)) => by cases h) Ei ∘ fun hv' => by rw [← hp]; exact hv')
    | step hs _ => exact (not_pstep_plug_hole hEi (hp ▸ hs)).elim

def TypAt (S : Sig) (x : Tm) : Prop := ∃ Ψ Θ t φ, Typ S Ψ Θ [] x (.ex t φ)

theorem Frame.plug_hole_typ (F : Frame) {x : Tm} (h : TypAt S (F.plug x)) :
    TypAt S x ∧ frameAltsWF F := by
  obtain ⟨Ψ, Θ, t, φ, ht⟩ := h
  generalize hΓ : ([] : List Scheme) = Γ at ht
  generalize hJ : J.ex t φ = J₀ at ht
  generalize hx : F.plug x = e at ht
  induction ht generalizing t φ with
  | conv _ _ ih => cases hJ; exact ih _ _ hΓ rfl hx
  | errVal _ _ _ ih => cases hJ; exact ih _ _ hΓ rfl hx
  | _ =>
    cases hJ
    try
      cases hΓ
      first
      | (rename_i ih; exact ih _ _ rfl rfl hx)
      | (cases F <;> simp only [Frame.plug] at hx <;> cases hx <;>
          first
          | exact ⟨⟨_, _, _, _, ‹Typ S _ _ [] x (.ex _ _)›⟩, trivial⟩
          | exact ⟨⟨_, _, _, _, ‹Typ S _ _ [] x (.ex _ _)›⟩,
              ⟨harms_allAlts ‹Typ S _ _ [] _ (.harms _ _ _ _ _)›,
                harms_armsGood ‹Typ S _ _ [] _ (.harms _ _ _ _ _)›⟩⟩)

theorem plug_hole_typ : ∀ (E : List Frame) {x : Tm}, TypAt S (Flick.plug E x) →
    TypAt S x ∧ ∀ F ∈ E, frameAltsWF F
  | [], _, h => ⟨h, fun _ h' => by cases h'⟩
  | F :: E, x, h => by
    obtain ⟨hFx, hE⟩ := plug_hole_typ E h
    obtain ⟨hx, hF⟩ := Frame.plug_hole_typ F hFx
    exact ⟨hx, fun G hG => (List.mem_cons.mp hG).elim (fun he => he ▸ hF) (hE G)⟩


end PureJoin

end Flick.Equiv
