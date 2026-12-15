import Formal.Equiv.ListFuse.JoinSubst

namespace Flick.Equiv

section PureJoin

open Flick.Elab

theorem JoinTm.head_ctor {v f₁ f₂ : Tm} (h : JoinTm v f₁ f₂) (hf : Value f₁) {K : Name}
    (hk : f₁.head = .ctor K) : f₂.head = .ctor K :=
  match h with
  | .pair _ _ hna _ _ => (hna hf).elim
  | .ctor => hk
  | .app (f₁ := f₁') (a₁ := a₁') h₁ _ => by
    cases hf with
    | ctorApp hf₁ hk₁ _ => exact h₁.head_ctor hf₁ hk
    | constApp _ _ => simp only [Tm.head] at hk; cases hk
  | .var | .lam _ | .let_ _ _ | .letrec _ _ | .fix _ | .lit | .loc | .const
  | .rnil | .rcons _ _ | .proj _ | .update _ _ | .match_ _ _ | .anil | .acons _ _ | .aconsD _ _
  | .aguard _ _ _ | .todo | .task _ | .await _ | .lazy _ | .force _ | .raise _ | .try_ _ _
  | .handle _ _ | .scope _ | .inside _ | .cap | .own | .drec _ | .glob | .hdl _ _ _
  | .hwith _ _ _ | .hctl _ _ _ _ | .hres _ _ | .hdone _ | .unw _ | .kont | .hole
  | .hkeep _ _ | .hkarm _ _ _ | .settle _ => by
    cases hf <;> simp [Tm.head] at hk

theorem JoinTm.const_eq {v f₁ f₂ : Tm} (h : JoinTm v f₁ f₂) {c : Const} (hc : f₁ = .const c) :
    f₂ = .const c := by
  subst hc
  cases h with
  | pair _ _ hna => exact (hna .const).elim
  | const => rfl

theorem JoinTm.val {v t₁ t₂ : Tm} (h : JoinTm v t₁ t₂) (hv : Value t₁) : Value t₂ :=
  match h with
  | .pair _ _ hna _ _ => (hna hv).elim
  | .lam _ => .lam
  | .fix _ => .fix
  | .lit => .lit
  | .loc => .loc
  | .const => .const
  | .ctor => .ctor
  | .rnil => .rnil
  | .task _ => .task
  | .cap => .cap
  | .own => .own
  | .drec _ => .drec
  | .kont => .kont
  | .rcons (e₁ := e₁') (r₁ := r₁') h₁ h₂ => by
    have he : Value e₁' := by cases hv; assumption
    have hr : Value r₁' := by cases hv; assumption
    exact .rcons (h₁.val he) (h₂.val hr)
  | .app h₁ h₂ => by
    cases hv with
    | ctorApp hf hk he => exact .ctorApp (h₁.val hf) (h₁.head_ctor hf hk) (h₂.val he)
    | constApp ha he => rw [h₁.const_eq rfl]; exact .constApp ha (h₂.val he)
  | .var | .let_ _ _ | .letrec _ _ | .proj _ | .update _ _ | .match_ _ _ | .anil
  | .acons _ _ | .aconsD _ _ | .aguard _ _ _ | .todo | .await _ | .lazy _ | .force _
  | .raise _ | .try_ _ _ | .handle _ _ | .scope _ | .inside _ | .glob | .hdl _ _ _
  | .hwith _ _ _ | .hctl _ _ _ _ | .hres _ _ | .hdone _ | .unw _ | .hole
  | .hkeep _ _ | .hkarm _ _ _ | .settle _ => by cases hv

mutual
theorem DrecJoin.field {v r₁ r₂ : Tm} (h : DrecJoin v r₁ r₂) (l : Label) :
    (r₁.field l = none ∧ r₂.field l = none) ∨
      ∃ w₁ w₂, r₁.field l = some w₁ ∧ r₂.field l = some w₂ ∧ JoinTm v w₁ w₂ :=
  match h with
  | .rnil => .inl ⟨rfl, rfl⟩
  | .var => .inl ⟨rfl, rfl⟩
  | .rcons (l := l') h₁ h₂ => by
    simp only [Tm.field]
    split
    · exact .inr ⟨_, _, rfl, rfl, h₁⟩
    · exact DrecJoin.field h₂ l
  | .val hv hj => JoinTm.field hv hj l

theorem JoinTm.field {v v₁ v₂ : Tm} (hv : Value v₁) (h : JoinTm v v₁ v₂) (l : Label) :
    (v₁.field l = none ∧ v₂.field l = none) ∨
      ∃ w₁ w₂, v₁.field l = some w₁ ∧ v₂.field l = some w₂ ∧ JoinTm v w₁ w₂ :=
  match h with
  | .pair _ _ hna _ _ => (hna hv).elim
  | .rcons (r₁ := r₁) h₁ h₂ => by
    have hr : Value r₁ := by cases hv; assumption
    simp only [Tm.field]
    split
    · exact .inr ⟨_, _, rfl, rfl, h₁⟩
    · exact JoinTm.field hr h₂ l
  | .drec h₁ => DrecJoin.field h₁ l
  | .var | .lam _ | .app _ _ | .let_ _ _ | .letrec _ _ | .fix _ | .lit | .loc | .const
  | .ctor | .rnil | .proj _ | .update _ _ | .match_ _ _ | .anil | .acons _ _ | .aconsD _ _
  | .aguard _ _ _ | .todo | .task _ | .await _ | .lazy _ | .force _ | .raise _ | .try_ _ _
  | .handle _ _ | .scope _ | .inside _ | .cap | .own | .glob | .hdl _ _ _ | .hwith _ _ _
  | .hctl _ _ _ _ | .hres _ _ | .hdone _ | .unw _ | .kont | .hole | .hkeep _ _
  | .hkarm _ _ _ | .settle _ => .inl ⟨rfl, rfl⟩
end

theorem JoinTm.setField {v v₁ v₂ w₁ w₂ : Tm} (hv : Value v₁) (h : JoinTm v v₁ v₂)
    (hw : JoinTm v w₁ w₂) (l : Label) :
    (v₁.setField l w₁ = none ∧ v₂.setField l w₂ = none) ∨
      ∃ u₁ u₂, v₁.setField l w₁ = some u₁ ∧ v₂.setField l w₂ = some u₂ ∧ JoinTm v u₁ u₂ :=
  match h with
  | .pair _ _ hna _ _ => (hna hv).elim
  | .rcons (l := l') (e₁ := e₁) (e₂ := e₂) (r₁ := r₁) h₁ h₂ => by
    have hr : Value r₁ := by cases hv; assumption
    simp only [Tm.setField]
    split
    · exact .inr ⟨_, _, rfl, rfl, .rcons hw h₂⟩
    · rcases JoinTm.setField hr h₂ hw l with ⟨hn₁, hn₂⟩ | ⟨u₁, u₂, hu₁, hu₂, hu⟩
      · simp [hn₁, hn₂]
      · exact .inr ⟨.rcons l' e₁ u₁, .rcons l' e₂ u₂, by simp [hu₁], by simp [hu₂], .rcons h₁ hu⟩
  | .var | .lam _ | .app _ _ | .let_ _ _ | .letrec _ _ | .fix _ | .lit | .loc | .const
  | .ctor | .rnil | .proj _ | .update _ _ | .match_ _ _ | .anil | .acons _ _ | .aconsD _ _
  | .aguard _ _ _ | .todo | .task _ | .await _ | .lazy _ | .force _ | .raise _ | .try_ _ _
  | .handle _ _ | .scope _ | .inside _ | .cap | .own | .drec _ | .glob | .hdl _ _ _
  | .hwith _ _ _ | .hctl _ _ _ _ | .hres _ _ | .hdone _ | .unw _ | .kont | .hole
  | .hkeep _ _ | .hkarm _ _ _ | .settle _ => .inl ⟨rfl, rfl⟩

def patFieldVals : Pat → Tm → Prop
  | .app p q, .app f a => patFieldVals p f ∧ patFieldVals q a
  | .rfield l p r, v => (∀ w, v.field l = some w → Value w ∧ patFieldVals p w) ∧ patFieldVals r v
  | .or p q, v => patFieldVals p v ∧ patFieldVals q v
  | _, _ => True

theorem JoinTm.matchP {v v₁ v₂ : Tm} (hv : Value v₁) (h : JoinTm v v₁ v₂) (p : Pat)
    (hfv : patFieldVals p v₁) :
    (Flick.matchP p v₁ = none ∧ Flick.matchP p v₂ = none) ∨
      ∃ δ₁ δ₂, Flick.matchP p v₁ = some δ₁ ∧ Flick.matchP p v₂ = some δ₂ ∧
        All2 (JoinTm v) δ₁ δ₂ := by
  induction p generalizing v₁ v₂ with
  | wild => exact .inr ⟨[], [], rfl, rfl, .nil⟩
  | var => exact .inr ⟨[v₁], [v₂], rfl, rfl, .cons h .nil⟩
  | lit l =>
    cases h with
    | pair _ _ hna => exact (hna hv).elim
    | lit =>
      rename_i l'
      by_cases heq : l = l'
      · subst heq; exact .inr ⟨[], [], by simp [Flick.matchP], by simp [Flick.matchP], .nil⟩
      · exact .inl ⟨by simp [Flick.matchP, heq], by simp [Flick.matchP, heq]⟩
    | _ => simp [Flick.matchP]
  | ctor K =>
    cases h with
    | pair _ _ hna => exact (hna hv).elim
    | ctor =>
      rename_i K'
      by_cases heq : K = K'
      · subst heq; exact .inr ⟨[], [], by simp [Flick.matchP], by simp [Flick.matchP], .nil⟩
      · exact .inl ⟨by simp [Flick.matchP, heq], by simp [Flick.matchP, heq]⟩
    | _ => simp [Flick.matchP]
  | app p q ihp ihq =>
    cases h with
    | pair _ _ hna => exact (hna hv).elim
    | app hf ha =>
      simp only [patFieldVals] at hfv
      cases hv with
      | ctorApp hfv' _ hav =>
        rcases ihp hfv' hf hfv.1 with ⟨hpn₁, hpn₂⟩ | ⟨δp₁, δp₂, hp₁, hp₂, hδp⟩
        · simp [Flick.matchP, hpn₁, hpn₂]
        · rcases ihq hav ha hfv.2 with ⟨hqn₁, hqn₂⟩ | ⟨δq₁, δq₂, hq₁, hq₂, hδq⟩
          · simp [Flick.matchP, hp₁, hp₂, hqn₁, hqn₂]
          · exact .inr ⟨δp₁ ++ δq₁, δp₂ ++ δq₂,
              by simp [Flick.matchP, hp₁, hq₁], by simp [Flick.matchP, hp₂, hq₂],
              all2_append hδp hδq⟩
      | constApp hca hav =>
        rcases ihp .const hf hfv.1 with ⟨hpn₁, hpn₂⟩ | ⟨δp₁, δp₂, hp₁, hp₂, hδp⟩
        · simp [Flick.matchP, hpn₁, hpn₂]
        · rcases ihq hav ha hfv.2 with ⟨hqn₁, hqn₂⟩ | ⟨δq₁, δq₂, hq₁, hq₂, hδq⟩
          · simp [Flick.matchP, hp₁, hp₂, hqn₁, hqn₂]
          · exact .inr ⟨δp₁ ++ δq₁, δp₂ ++ δq₂,
              by simp [Flick.matchP, hp₁, hq₁], by simp [Flick.matchP, hp₂, hq₂],
              all2_append hδp hδq⟩
    | _ => simp [Flick.matchP]
  | rany =>
    cases h with
    | pair _ _ hna => exact (hna hv).elim
    | rnil | rcons => exact .inr ⟨[], [], rfl, rfl, .nil⟩
    | _ => simp [Flick.matchP]
  | rfield l p r ihp ihr =>
    simp only [patFieldVals] at hfv
    rcases JoinTm.field hv h l with ⟨hn₁, hn₂⟩ | ⟨w₁, w₂, hw₁, hw₂, hw⟩
    · simp [Flick.matchP, hn₁, hn₂]
    · obtain ⟨hvw₁, hpfv⟩ := hfv.1 w₁ hw₁
      rcases ihp hvw₁ hw hpfv with ⟨hpn₁, hpn₂⟩ | ⟨δp₁, δp₂, hp₁, hp₂, hδp⟩
      · simp [Flick.matchP, hw₁, hw₂, hpn₁, hpn₂]
      · rcases ihr hv h hfv.2 with ⟨hrn₁, hrn₂⟩ | ⟨δr₁, δr₂, hr₁, hr₂, hδr⟩
        · simp [Flick.matchP, hw₁, hw₂, hrn₁, hrn₂]
        · exact .inr ⟨δp₁ ++ δr₁, δp₂ ++ δr₂,
            by simp [Flick.matchP, hw₁, hp₁, hr₁], by simp [Flick.matchP, hw₂, hp₂, hr₂],
            all2_append hδp hδr⟩
  | or p q ihp ihq =>
    simp only [patFieldVals] at hfv
    rcases ihp hv h hfv.1 with ⟨hpn₁, hpn₂⟩ | ⟨δp₁, δp₂, hp₁, hp₂, hδp⟩
    · rcases ihq hv h hfv.2 with ⟨hqn₁, hqn₂⟩ | ⟨δq₁, δq₂, hq₁, hq₂, hδq⟩
      · simp [Flick.matchP, hpn₁, hpn₂, hqn₁, hqn₂]
      · exact .inr ⟨δq₁, δq₂, by simp [Flick.matchP, hpn₁, hq₁], by simp [Flick.matchP, hpn₂, hq₂], hδq⟩
    · exact .inr ⟨δp₁, δp₂, by simp [Flick.matchP, hp₁], by simp [Flick.matchP, hp₂], hδp⟩

theorem all2_mem_left {α β : Type} {R : α → β → Prop} {P : α → Prop} :
    ∀ {l : List α} {l' : List β}, All2 R l l' → (∀ a ∈ l, P a) → All2 (fun a b => R a b ∧ P a) l l'
  | _, _, .nil, _ => .nil
  | _, _, .cons r h, hp => .cons ⟨r, hp _ (List.mem_cons_self ..)⟩
      (all2_mem_left h fun a ha => hp a (List.mem_cons_of_mem _ ha))

theorem all2_mem_right {α β : Type} {R : α → β → Prop} {P : β → Prop} :
    ∀ {l : List α} {l' : List β}, All2 R l l' → (∀ b ∈ l', P b) → All2 (fun a b => R a b ∧ P b) l l'
  | _, _, .nil, _ => .nil
  | _, _, .cons r h, hp => .cons ⟨r, hp _ (List.mem_cons_self ..)⟩
      (all2_mem_right h fun b hb => hp b (List.mem_cons_of_mem _ hb))

theorem all2_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, All2 R l l' → ∀ (i : Nat) (a : α), l[i]? = some a →
      ∃ b, l'[i]? = some b ∧ R a b
  | _, _, .nil, _, _, ha => by simp at ha
  | _ :: _, _ :: _, .cons r h, 0, _, ha => by simp at ha; subst ha; exact ⟨_, rfl, r⟩
  | _ :: _, _ :: _, .cons _ h, i + 1, _, ha => all2_getElem? h i _ (by simpa using ha)

theorem all2_getElem?_right {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, All2 R l l' → ∀ (i : Nat) (b : β), l'[i]? = some b →
      ∃ a, l[i]? = some a ∧ R a b
  | _, _, .nil, _, _, hb => by simp at hb
  | _ :: _, _ :: _, .cons r h, 0, _, hb => by simp at hb; subst hb; exact ⟨_, rfl, r⟩
  | _ :: _, _ :: _, .cons _ h, i + 1, _, hb => all2_getElem?_right h i _ (by simpa using hb)

theorem all2_set {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β} (i : Nat) {a : α} {b : β},
      All2 R l l' → R a b → All2 R (l.set i a) (l'.set i b)
  | _, _, _, _, _, .nil, _ => .nil
  | _ :: _, _ :: _, 0, _, _, .cons _ h, hr => .cons hr h
  | _ :: _, _ :: _, i + 1, _, _, .cons r h, hr => .cons r (all2_set i h hr)

theorem value_of_matchP : ∀ p {v δ}, Value v → patFieldVals p v →
    Flick.matchP p v = some δ → ∀ w ∈ δ, Value w
  | .wild, _, _, _, _, hm, w, hw => by simp [Flick.matchP] at hm; subst hm; cases hw
  | .var, _, _, hv, _, hm, w, hw => by
    simp [Flick.matchP] at hm; subst hm
    rcases List.mem_cons.mp hw with rfl | h
    · exact hv
    · cases h
  | .lit c, v, _, _, _, hm, w, hw => by
    cases v <;> simp [Flick.matchP] at hm
    rcases hm with ⟨_, hδ⟩
    subst hδ; cases hw
  | .ctor K, v, _, _, _, hm, w, hw => by
    cases v <;> simp [Flick.matchP] at hm
    rcases hm with ⟨_, hδ⟩
    subst hδ; cases hw
  | .app p q, v, _, hv, hpfv, hm, w, hw => by
    cases v with
    | app f e =>
      obtain ⟨δ₁, δ₂, h₁, h₂, rfl⟩ := matchP_app.mp hm
      have hfa : Value f ∧ Value e := by
        cases hv with
        | ctorApp hf _ he => exact ⟨hf, he⟩
        | constApp _ he => exact ⟨.const, he⟩
      simp only [patFieldVals] at hpfv
      rcases List.mem_append.mp hw with hw₁ | hw₂
      · exact value_of_matchP p hfa.1 hpfv.1 h₁ w hw₁
      · exact value_of_matchP q hfa.2 hpfv.2 h₂ w hw₂
    | _ => simp [Flick.matchP] at hm
  | .rany, v, _, _, _, hm, w, hw => by
    cases v <;> simp [Flick.matchP] at hm <;> (subst hm; cases hw)
  | .rfield l q r, v, _, hv, hpfv, hm, w, hw => by
    simp only [Flick.matchP] at hm
    cases hf : v.field l with
    | none => simp [hf] at hm
    | some fv =>
      simp only [patFieldVals] at hpfv
      have hfv := hpfv.1 fv hf
      simp only [hf, Option.bind_eq_bind, Option.bind_some] at hm
      cases hq' : Flick.matchP q fv with
      | none => simp [hq'] at hm
      | some δ₁ =>
        cases hr' : Flick.matchP r v with
        | none => simp [hq', hr'] at hm
        | some δ₂ =>
          simp [hq', hr'] at hm
          subst hm
          rcases List.mem_append.mp hw with hw₁ | hw₂
          · exact value_of_matchP q hfv.1 hfv.2 hq' w hw₁
          · exact value_of_matchP r hv hpfv.2 hr' w hw₂
  | .or p q, v, _, hv, hpfv, hm, w, hw => by
    simp only [Flick.matchP, patFieldVals] at hm hpfv
    cases hp : Flick.matchP p v with
    | some δ₁ =>
      rw [hp] at hm; cases hm; exact value_of_matchP p hv hpfv.1 hp w hw
    | none =>
      rw [hp] at hm; exact value_of_matchP q hv hpfv.2 hm w hw


end PureJoin

end Flick.Equiv
