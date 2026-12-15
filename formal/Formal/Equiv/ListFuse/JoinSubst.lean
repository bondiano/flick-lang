import Formal.Equiv.ListFuse.JoinDef

namespace Flick.Equiv

section PureJoin

open Flick.Elab

theorem tm_head_rename (f : Tm) (ξ : Nat → Nat) : (f.rename ξ).head = f.head.rename ξ := by
  induction f with
  | app _ _ ih _ => simpa [Tm.head, Tm.rename] using ih
  | _ => rfl

theorem tm_head_subst (f : Tm) (σ : Nat → Tm) {K : Name} (hk : f.head = .ctor K) :
    (f.subst σ).head = .ctor K := by
  induction f with
  | ctor K' => simpa [Tm.head, Tm.subst] using hk
  | app _ _ ih _ => simp only [Tm.head, Tm.subst] at hk ⊢; exact ih hk
  | _ => simp [Tm.head] at hk

theorem value_rename {t : Tm} (hv : Value t) (ξ : Nat → Nat) : Value (t.rename ξ) := by
  induction hv generalizing ξ with
  | lam => exact .lam
  | fix => exact .fix
  | lit => exact .lit
  | loc => exact .loc
  | const => exact .const
  | ctor => exact .ctor
  | rnil => exact .rnil
  | rcons _ _ ih₁ ih₂ => exact .rcons (ih₁ _) (ih₂ _)
  | ctorApp _ hk _ ih₁ ih₂ => exact .ctorApp (ih₁ _) (by rw [tm_head_rename, hk]; rfl) (ih₂ _)
  | constApp ha _ ih => exact .constApp ha (ih _)
  | task => exact .task
  | cap => exact .cap
  | own => exact .own
  | drec => exact .drec
  | kont => exact .kont

mutual
theorem JoinTm.rename {v : Tm} {t₁ t₂ : Tm} (h : JoinTm v t₁ t₂) (ξ : Nat → Nat) :
    JoinTm v (t₁.rename ξ) (t₂.rename ξ) :=
  match h with
  | .pair ha hb hna hpa hpb => by
    rw [ha.rename, hb.rename]; exact .pair ha hb hna hpa hpb
  | .var => .var
  | .lam h => .lam (h.rename _)
  | .app h₁ h₂ => .app (h₁.rename _) (h₂.rename _)
  | .let_ h₁ h₂ => .let_ (h₁.rename _) (h₂.rename _)
  | .letrec h₁ h₂ => .letrec (h₁.rename _) (h₂.rename _)
  | .fix h => .fix (h.rename _)
  | .lit => .lit
  | .loc => .loc
  | .const => .const
  | .ctor => .ctor
  | .rnil => .rnil
  | .rcons h₁ h₂ => .rcons (h₁.rename _) (h₂.rename _)
  | .proj h => .proj (h.rename _)
  | .update h₁ h₂ => .update (h₁.rename _) (h₂.rename _)
  | .match_ h₁ h₂ => .match_ (h₁.rename _) (h₂.rename _)
  | .anil => .anil
  | .acons h₁ h₂ => .acons (h₁.rename _) (h₂.rename _)
  | .aconsD hb h₂ => .aconsD (HasBadDrecOuter.rename hb _) (h₂.rename _)
  | .aguard h₁ h₂ h₃ => .aguard (h₁.rename _) (h₂.rename _) (h₃.rename _)
  | .todo => .todo
  | .task h => .task (h.rename _)
  | .await h => .await (h.rename _)
  | .lazy h => .lazy (h.rename _)
  | .force h => .force (h.rename _)
  | .raise h => .raise (h.rename _)
  | .try_ h₁ h₂ => .try_ (h₁.rename _) (h₂.rename _)
  | .handle h₁ h₂ => .handle (h₁.rename _) (h₂.rename _)
  | .scope h => .scope (h.rename _)
  | .inside h => .inside (h.rename _)
  | .cap => .cap
  | .own => .own
  | .drec h => .drec (DrecJoin.rename h _)
  | .glob => .glob
  | .hdl h₁ h₂ h₃ => .hdl (h₁.rename _) (h₂.rename _) (h₃.rename _)
  | .hwith h₁ h₂ h₃ => .hwith (h₁.rename _) (h₂.rename _) (h₃.rename _)
  | .hctl h₁ h₂ h₃ h₄ => .hctl (h₁.rename _) (h₂.rename _) (h₃.rename _) (h₄.rename _)
  | .hres h₁ h₂ => .hres (h₁.rename _) (h₂.rename _)
  | .hdone h => .hdone (h.rename _)
  | .unw h => .unw (h.rename _)
  | .kont => .kont
  | .hole => .hole
  | .hkeep h₁ h₂ => .hkeep (h₁.rename _) (h₂.rename _)
  | .hkarm h₁ h₂ h₃ => .hkarm (h₁.rename _) (h₂.rename _) (h₃.rename _)
  | .settle h => .settle (h.rename _)

theorem DrecJoin.rename {v r₁ r₂ : Tm} (h : DrecJoin v r₁ r₂) (ξ : Nat → Nat) :
    DrecJoin v (r₁.rename ξ) (r₂.rename ξ) :=
  match h with
  | .rnil => .rnil
  | .var => .var
  | .rcons h₁ h₂ => .rcons (h₁.rename _) (DrecJoin.rename h₂ _)
  | .val hv hj => .val (value_rename hv _) (hj.rename _)
end

def JoinValSubst (v : Tm) (σ₁ σ₂ : Nat → Tm) : Prop :=
  ∀ i, (∃ j, σ₁ i = .var j ∧ σ₂ i = .var j) ∨ (Value (σ₁ i) ∧ JoinTm v (σ₁ i) (σ₂ i))

theorem JoinValSubst.to_join {v : Tm} {σ₁ σ₂ : Nat → Tm} (hσ : JoinValSubst v σ₁ σ₂)
    (i : Nat) : JoinTm v (σ₁ i) (σ₂ i) := by
  rcases hσ i with ⟨j, h₁, h₂⟩ | ⟨_, hj⟩
  · rw [h₁, h₂]; exact .var
  · exact hj

theorem JoinValSubst.liftS {v : Tm} {σ₁ σ₂ : Nat → Tm} (hσ : JoinValSubst v σ₁ σ₂)
    (n : Nat) : JoinValSubst v (Flick.liftS n σ₁) (Flick.liftS n σ₂) := by
  intro i
  simp only [Flick.liftS]
  split
  · exact .inl ⟨i, rfl, rfl⟩
  · rcases hσ (i - n) with ⟨j, h₁, h₂⟩ | ⟨hv, hj⟩
    · exact .inl ⟨j + n, by simp [h₁, Tm.rename], by simp [h₂, Tm.rename]⟩
    · exact .inr ⟨value_rename hv _, hj.rename _⟩

theorem all2_length {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, All2 R xs ys → xs.length = ys.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [all2_length h]

theorem all2_append {α β : Type} {R : α → β → Prop} :
    ∀ {xs₁ xs₂ : List α} {ys₁ ys₂ : List β},
      All2 R xs₁ ys₁ → All2 R xs₂ ys₂ → All2 R (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | _, _, _, _, .nil, h₂ => h₂
  | _, _, _, _, .cons r h₁, h₂ => .cons r (all2_append h₁ h₂)

theorem JoinValSubst.inst {v : Tm} {δ₁ δ₂ : List Tm} (hvs : ∀ w ∈ δ₁, Value w)
    (hδ : All2 (JoinTm v) δ₁ δ₂) : JoinValSubst v (Flick.inst δ₁) (Flick.inst δ₂) := by
  intro i
  simp only [Flick.inst]
  have hlen := all2_length hδ
  split
  · next h =>
    have h' : i < δ₂.length := hlen ▸ h
    simp only [h', dite_true]
    have hmem : ∀ {xs ys : List Tm} {j : Nat} (hj : j < xs.length),
        All2 (JoinTm v) xs ys → ∀ (hj' : j < ys.length),
          JoinTm v xs[j] ys[j] := by
      intro xs ys j hj h2 hj'
      induction h2 generalizing j with
      | nil => cases hj
      | cons r _ ih =>
        cases j with
        | zero => exact r
        | succ k => exact ih (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hj')
    exact .inr ⟨hvs _ (List.getElem_mem h), hmem h hδ h'⟩
  · next h =>
    have h' : ¬ i < δ₂.length := hlen ▸ h
    simp only [h', dite_false]
    exact .inl ⟨i - δ₁.length, rfl, by rw [hlen]⟩

theorem value_subst {t : Tm} (hv : Value t) {σ : Nat → Tm} : Value (t.subst σ) := by
  induction hv with
  | lam => exact .lam
  | fix => exact .fix
  | lit => exact .lit
  | loc => exact .loc
  | const => exact .const
  | ctor => exact .ctor
  | rnil => exact .rnil
  | rcons _ _ ih₁ ih₂ => exact .rcons ih₁ ih₂
  | ctorApp _ hk _ ih₁ ih₂ => exact .ctorApp ih₁ (tm_head_subst _ _ hk) ih₂
  | constApp ha _ ih => exact .constApp ha ih
  | task => exact .task
  | cap => exact .cap
  | own => exact .own
  | drec => exact .drec
  | kont => exact .kont

mutual
theorem JoinTm.subst {v : Tm} {t₁ t₂ : Tm} (h : JoinTm v t₁ t₂) {σ₁ σ₂ : Nat → Tm}
    (hσ : JoinValSubst v σ₁ σ₂) : JoinTm v (t₁.subst σ₁) (t₂.subst σ₂) :=
  match h with
  | .pair ha hb hna hpa hpb => by
    rw [ha.subst, hb.subst]; exact .pair ha hb hna hpa hpb
  | .var => hσ.to_join _
  | .lam h => .lam (h.subst (hσ.liftS 1))
  | .app h₁ h₂ => .app (h₁.subst hσ) (h₂.subst hσ)
  | .let_ h₁ h₂ => .let_ (h₁.subst hσ) (h₂.subst (hσ.liftS 1))
  | .letrec h₁ h₂ => .letrec (h₁.subst (hσ.liftS 2)) (h₂.subst (hσ.liftS 1))
  | .fix h => .fix (h.subst (hσ.liftS 2))
  | .lit => .lit
  | .loc => .loc
  | .const => .const
  | .ctor => .ctor
  | .rnil => .rnil
  | .rcons h₁ h₂ => .rcons (h₁.subst hσ) (h₂.subst hσ)
  | .proj h => .proj (h.subst hσ)
  | .update h₁ h₂ => .update (h₁.subst hσ) (h₂.subst hσ)
  | .match_ h₁ h₂ => .match_ (h₁.subst hσ) (h₂.subst hσ)
  | .anil => .anil
  | .acons h₁ h₂ => .acons (h₁.subst (hσ.liftS _)) (h₂.subst hσ)
  | .aconsD hb h₂ => .aconsD (HasBadDrecOuter.subst hb _) (h₂.subst hσ)
  | .aguard h₁ h₂ h₃ =>
    .aguard (h₁.subst (hσ.liftS _)) (h₂.subst (hσ.liftS _)) (h₃.subst hσ)
  | .todo => .todo
  | .task h => .task (h.subst hσ)
  | .await h => .await (h.subst hσ)
  | .lazy h => .lazy (h.subst hσ)
  | .force h => .force (h.subst hσ)
  | .raise h => .raise (h.subst hσ)
  | .try_ h₁ h₂ => .try_ (h₁.subst hσ) (h₂.subst hσ)
  | .handle h₁ h₂ => .handle (h₁.subst hσ) (h₂.subst hσ)
  | .scope h => .scope (h.subst (hσ.liftS 1))
  | .inside h => .inside (h.subst hσ)
  | .cap => .cap
  | .own => .own
  | .drec h => .drec (DrecJoin.subst h hσ)
  | .glob => .glob
  | .hdl h₁ h₂ h₃ => .hdl (h₁.subst hσ) (h₂.subst hσ) (h₃.subst hσ)
  | .hwith h₁ h₂ h₃ => .hwith (h₁.subst hσ) (h₂.subst hσ) (h₃.subst hσ)
  | .hctl h₁ h₂ h₃ h₄ =>
    .hctl (h₁.subst hσ) (h₂.subst hσ) (h₃.subst hσ) (h₄.subst hσ)
  | .hres h₁ h₂ => .hres (h₁.subst hσ) (h₂.subst hσ)
  | .hdone h => .hdone (h.subst hσ)
  | .unw h => .unw (h.subst hσ)
  | .kont => .kont
  | .hole => .hole
  | .hkeep h₁ h₂ => .hkeep (h₁.subst hσ) (h₂.subst hσ)
  | .hkarm h₁ h₂ h₃ => .hkarm (h₁.subst hσ) (h₂.subst hσ) (h₃.subst hσ)
  | .settle h => .settle (h.subst hσ)

theorem DrecJoin.subst {v r₁ r₂ : Tm} (h : DrecJoin v r₁ r₂) {σ₁ σ₂ : Nat → Tm}
    (hσ : JoinValSubst v σ₁ σ₂) : DrecJoin v (r₁.subst σ₁) (r₂.subst σ₂) :=
  match h with
  | .rnil => .rnil
  | .var => by
    rcases hσ _ with ⟨j, h₁, h₂⟩ | ⟨hv, hj⟩
    · simp only [Tm.subst]; rw [h₁, h₂]; exact .var
    · exact .val hv hj
  | .rcons h₁ h₂ => .rcons (h₁.subst hσ) (DrecJoin.subst h₂ hσ)
  | .val hv hj => .val (value_subst hv) (hj.subst hσ)
end


end PureJoin

end Flick.Equiv
