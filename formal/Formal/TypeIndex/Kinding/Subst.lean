import Formal.TypeIndex.Kinding.Defs

namespace Flick.TypeIndex

/-! ## Renaming and Substitution Preservation -/

private theorem liftRen_typing {Γ Δ : List IndexKind} {ξ : Nat → Nat}
    (pre : List IndexKind)
    (hξ : ∀ (i : Nat) ki, Γ[i]? = Option.some ki → Δ[ξ i]? = Option.some ki) :
    ∀ (i : Nat) ki, (pre ++ Γ)[i]? = Option.some ki →
      (pre ++ Δ)[liftRen pre.length ξ i]? = Option.some ki := by
  intro i ki hi
  simp only [liftRen]
  split
  · rename_i hlt
    rw [List.getElem?_append_left hlt] at hi ⊢
    exact hi
  · rename_i hge
    have hle : pre.length ≤ i := by omega
    rw [List.getElem?_append_right hle] at hi
    have hle2 : pre.length ≤ ξ (i - pre.length) + pre.length := by omega
    rw [List.getElem?_append_right hle2]
    have hsub : ξ (i - pre.length) + pre.length - pre.length = ξ (i - pre.length) := by omega
    rw [hsub]
    exact hξ _ _ hi

theorem HasKind.ren {E : Env} {Γ Δ : List IndexKind} {ξ : Nat → Nat}
    {t : Term} {k : IndexKind}
    (ht : HasKind E Γ t k)
    (hξ : ∀ (i : Nat) ki, Γ[i]? = Option.some ki → Δ[ξ i]? = Option.some ki) :
    HasKind E Δ (t.ren ξ) k := by
  refine (@HasKind.rec E
    (fun Γ t k _ =>
      ∀ {Δ : List IndexKind} {ξ : Nat → Nat},
        (∀ (i : Nat) ki, Γ[i]? = Option.some ki → Δ[ξ i]? = Option.some ki) →
        HasKind E Δ (t.ren ξ) k)
    (fun Γ ts ks _ =>
      ∀ {Δ : List IndexKind} {ξ : Nat → Nat},
        (∀ (i : Nat) ki, Γ[i]? = Option.some ki → Δ[ξ i]? = Option.some ki) →
        HasKindList E Δ (renList ξ ts) ks)
    (fun Γ sk rk arms _ =>
      ∀ {Δ : List IndexKind} {ξ : Nat → Nat},
        (∀ (i : Nat) ki, Γ[i]? = Option.some ki → Δ[ξ i]? = Option.some ki) →
        HasKindArms E Δ sk rk (renArms ξ arms))
    (fun Γ fs _ =>
      ∀ {Δ : List IndexKind} {ξ : Nat → Nat},
        (∀ (i : Nat) ki, Γ[i]? = Option.some ki → Δ[ξ i]? = Option.some ki) →
        HasKindFields E Δ (renFields ξ fs))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ ht) hξ
  · intro _ _ _ hi _ _ hξ; exact .var (hξ _ _ hi)
  · intro _ c args fks rk hsig hlen _ ih Δ ξ hξ
    have hargs' := ih hξ
    have hlen' : (renList ξ args).length ≤ fks.length := by rw [renList_length]; exact hlen
    have hdrop : fks.drop (renList ξ args).length = fks.drop args.length := by rw [renList_length]
    have htake : fks.take (renList ξ args).length = fks.take args.length := by rw [renList_length]
    rw [← hdrop]
    exact .ctor hsig hlen' (htake ▸ hargs')
  · intro _ name args eq heq hlen _ ih Δ ξ hξ
    have hargs' := ih hξ
    have hlen' : (renList ξ args).length ≤ eq.paramKinds.length := by rw [renList_length]; exact hlen
    have hdrop : eq.paramKinds.drop (renList ξ args).length = eq.paramKinds.drop args.length := by
      rw [renList_length]
    have htake : eq.paramKinds.take (renList ξ args).length = eq.paramKinds.take args.length := by
      rw [renList_length]
    rw [← hdrop]
    exact .call heq hlen' (htake ▸ hargs')
  · intro _ op args hlen _ ih Δ ξ hξ
    have hargs' := ih hξ
    have hlen' : (renList ξ args).length ≤ op.paramKinds.length := by rw [renList_length]; exact hlen
    have hdrop : op.paramKinds.drop (renList ξ args).length = op.paramKinds.drop args.length := by
      rw [renList_length]
    have htake : op.paramKinds.take (renList ξ args).length = op.paramKinds.take args.length := by
      rw [renList_length]
    rw [← hdrop]
    exact .prim hlen' (htake ▸ hargs')
  · intro _ _ dom _ _ _ ih _ _ hξ; exact .lam (ih (liftRen_typing [dom] hξ))
  · intro _ _ _ _ _ _ _ ihf iha _ _ hξ; exact .app (ihf hξ) (iha hξ)
  · intro _ _ _ _ a _ _ _ ihv ihb _ _ hξ; exact .letIn (ihv hξ) (ihb (liftRen_typing [a] hξ))
  · intro _ _ _ _ _ _ _ _ ihc ihy ihn _ _ hξ; exact .if_ (ihc hξ) (ihy hξ) (ihn hξ)
  · intro _ _ _ _ _ _ _ ihs iharms _ _ hξ; exact .match_ (ihs hξ) (iharms hξ)
  · intro _ s _ _ _; exact .sym s
  · intro _ c _ _ _; exact .chr c
  · intro _ n _ _ _; exact .int n
  · intro _ _ _ ihfs _ _ hξ; exact .recClosed (ihfs hξ)
  · intro _ _ _ _ _ hsub ih _ _ hξ; exact .sub (ih hξ) hsub
  · intro _ _ _ _; exact .nil
  · intro _ _ _ _ _ _ _ iht ihts _ _ hξ; exact .cons (iht hξ) (ihts hξ)
  · intro _ _ _ _ _ _; exact .nil
  · intro _ _ _ p _ _ bks hp _ _ ihb ihrest _ _ hξ
    have hlen : bks.reverse.length = p.binds := by simp [PatHasKind.binds_length hp]
    have hξ2 := liftRen_typing bks.reverse hξ
    rw [hlen] at hξ2
    exact .cons hp (ihb hξ2) (ihrest hξ)
  · intro _ _ _ _; exact .nil
  · intro _ _ _ _ _ _ iht ihrest _ _ hξ; exact .cons (iht hξ) (ihrest hξ)

theorem HasKind.shift {E : Env} {Γ : List IndexKind} (pre : List IndexKind)
    {t : Term} {k : IndexKind} (ht : HasKind E Γ t k) :
    HasKind E (pre ++ Γ) (t.shift pre.length) k := by
  refine HasKind.ren ht ?_
  intro i ki hi
  have hge : pre.length ≤ i + pre.length := by omega
  rw [List.getElem?_append_right hge]
  have hsub : i + pre.length - pre.length = i := by omega
  rw [hsub]
  exact hi

private theorem liftSubst_typing {E : Env} {Γ Δ : List IndexKind} {σ : Nat → Term}
    (pre : List IndexKind)
    (hσ : ∀ (i : Nat) ki, Γ[i]? = Option.some ki → HasKind E Δ (σ i) ki) :
    ∀ (i : Nat) ki, (pre ++ Γ)[i]? = Option.some ki →
      HasKind E (pre ++ Δ) (liftSubst pre.length σ i) ki := by
  intro i ki hi
  simp only [liftSubst]
  split
  · rename_i hlt
    rw [List.getElem?_append_left hlt] at hi
    exact .var (by rw [List.getElem?_append_left hlt]; exact hi)
  · rename_i hge
    have hle : pre.length ≤ i := by omega
    rw [List.getElem?_append_right hle] at hi
    exact HasKind.shift pre (hσ _ _ hi)

theorem HasKind.subst {E : Env} {Γ Δ : List IndexKind} {σ : Nat → Term}
    {t : Term} {k : IndexKind}
    (ht : HasKind E Γ t k)
    (hσ : ∀ (i : Nat) ki, Γ[i]? = Option.some ki → HasKind E Δ (σ i) ki) :
    HasKind E Δ (t.subst σ) k := by
  refine (@HasKind.rec E
    (fun Γ t k _ =>
      ∀ {Δ : List IndexKind} {σ : Nat → Term},
        (∀ (i : Nat) ki, Γ[i]? = Option.some ki → HasKind E Δ (σ i) ki) →
        HasKind E Δ (t.subst σ) k)
    (fun Γ ts ks _ =>
      ∀ {Δ : List IndexKind} {σ : Nat → Term},
        (∀ (i : Nat) ki, Γ[i]? = Option.some ki → HasKind E Δ (σ i) ki) →
        HasKindList E Δ (substList σ ts) ks)
    (fun Γ sk rk arms _ =>
      ∀ {Δ : List IndexKind} {σ : Nat → Term},
        (∀ (i : Nat) ki, Γ[i]? = Option.some ki → HasKind E Δ (σ i) ki) →
        HasKindArms E Δ sk rk (substArms σ arms))
    (fun Γ fs _ =>
      ∀ {Δ : List IndexKind} {σ : Nat → Term},
        (∀ (i : Nat) ki, Γ[i]? = Option.some ki → HasKind E Δ (σ i) ki) →
        HasKindFields E Δ (substFields σ fs))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ ht) hσ
  · intro _ _ _ hi _ _ hσ; exact hσ _ _ hi
  · intro _ c args fks rk hsig hlen _ ih Δ σ hσ
    have hargs' := ih hσ
    have hlen' : (substList σ args).length ≤ fks.length := by rw [substList_length]; exact hlen
    have hdrop : fks.drop (substList σ args).length = fks.drop args.length := by
      rw [substList_length]
    have htake : fks.take (substList σ args).length = fks.take args.length := by
      rw [substList_length]
    rw [← hdrop]
    exact .ctor hsig hlen' (htake ▸ hargs')
  · intro _ name args eq heq hlen _ ih Δ σ hσ
    have hargs' := ih hσ
    have hlen' : (substList σ args).length ≤ eq.paramKinds.length := by
      rw [substList_length]; exact hlen
    have hdrop : eq.paramKinds.drop (substList σ args).length = eq.paramKinds.drop args.length := by
      rw [substList_length]
    have htake : eq.paramKinds.take (substList σ args).length = eq.paramKinds.take args.length := by
      rw [substList_length]
    rw [← hdrop]
    exact .call heq hlen' (htake ▸ hargs')
  · intro _ op args hlen _ ih Δ σ hσ
    have hargs' := ih hσ
    have hlen' : (substList σ args).length ≤ op.paramKinds.length := by
      rw [substList_length]; exact hlen
    have hdrop : op.paramKinds.drop (substList σ args).length = op.paramKinds.drop args.length := by
      rw [substList_length]
    have htake : op.paramKinds.take (substList σ args).length = op.paramKinds.take args.length := by
      rw [substList_length]
    rw [← hdrop]
    exact .prim hlen' (htake ▸ hargs')
  · intro _ _ dom _ _ _ ih _ _ hσ; exact .lam (ih (liftSubst_typing [dom] hσ))
  · intro _ _ _ _ _ _ _ ihf iha _ _ hσ; exact .app (ihf hσ) (iha hσ)
  · intro _ _ _ _ a _ _ _ ihv ihb _ _ hσ; exact .letIn (ihv hσ) (ihb (liftSubst_typing [a] hσ))
  · intro _ _ _ _ _ _ _ _ ihc ihy ihn _ _ hσ; exact .if_ (ihc hσ) (ihy hσ) (ihn hσ)
  · intro _ _ _ _ _ _ _ ihs iharms _ _ hσ; exact .match_ (ihs hσ) (iharms hσ)
  · intro _ s _ _ _; exact .sym s
  · intro _ c _ _ _; exact .chr c
  · intro _ n _ _ _; exact .int n
  · intro _ _ _ ihfs _ _ hσ; exact .recClosed (ihfs hσ)
  · intro _ _ _ _ _ hsub ih _ _ hσ; exact .sub (ih hσ) hsub
  · intro _ _ _ _; exact .nil
  · intro _ _ _ _ _ _ _ iht ihts _ _ hσ; exact .cons (iht hσ) (ihts hσ)
  · intro _ _ _ _ _ _; exact .nil
  · intro _ _ _ p _ _ bks hp _ _ ihb ihrest _ _ hσ
    have hlen : bks.reverse.length = p.binds := by simp [PatHasKind.binds_length hp]
    have hσ2 := liftSubst_typing bks.reverse hσ
    rw [hlen] at hσ2
    exact .cons hp (ihb hσ2) (ihrest hσ)
  · intro _ _ _ _; exact .nil
  · intro _ _ _ _ _ _ iht ihrest _ _ hσ; exact .cons (iht hσ) (ihrest hσ)
theorem HasKindList.length_eq {E : Env} {Γ : List IndexKind} :
    ∀ {ts : List Term} {ks : List IndexKind},
      HasKindList E Γ ts ks → ts.length = ks.length
  | _, _, .nil => rfl
  | _, _, .cons _ hrest => by simp [HasKindList.length_eq hrest]

theorem HasKindList.append {E : Env} {Γ : List IndexKind} :
    ∀ {ts₁ ts₂ : List Term} {ks₁ ks₂ : List IndexKind},
      HasKindList E Γ ts₁ ks₁ → HasKindList E Γ ts₂ ks₂ →
      HasKindList E Γ (ts₁ ++ ts₂) (ks₁ ++ ks₂)
  | _, _, _, _, .nil, h₂ => h₂
  | _, _, _, _, .cons ht hrest, h₂ => .cons ht (HasKindList.append hrest h₂)

theorem HasKindList.reverse {E : Env} {Γ : List IndexKind} :
    ∀ {ts : List Term} {ks : List IndexKind},
      HasKindList E Γ ts ks → HasKindList E Γ ts.reverse ks.reverse
  | _, _, .nil => .nil
  | _, _, .cons ht hrest => by
    simp only [List.reverse_cons]
    exact HasKindList.append (HasKindList.reverse hrest) (.cons ht .nil)

theorem HasKindList.getElem?_typed {E : Env} {Γ : List IndexKind} :
    ∀ {ts : List Term} {ks : List IndexKind},
      HasKindList E Γ ts ks →
      ∀ (i : Nat) ki, ks[i]? = Option.some ki →
        ∃ ti, ts[i]? = Option.some ti ∧ HasKind E Γ ti ki
  | _, _, .nil, _, _, hi => by simp at hi
  | _, _, .cons ht _, 0, _, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact ⟨_, rfl, ht⟩
  | _, _, .cons _ hrest, j + 1, ki, hi => by
    simp only [List.getElem?_cons_succ] at hi ⊢
    exact HasKindList.getElem?_typed hrest j ki hi

theorem HasKind.substBindings {E : Env} {Γ : List IndexKind}
    {bs : List Term} {bks : List IndexKind} {body : Term} {rk : IndexKind}
    (hBs : HasKindList E Γ bs bks)
    (hBody : HasKind E (bks.reverse ++ Γ) body rk) :
    HasKind E Γ (_root_.Flick.TypeIndex.substBindings bs body) rk := by
  have hRev := HasKindList.reverse hBs
  have hLen := HasKindList.length_eq hRev
  refine HasKind.subst hBody ?_
  intro i ki hi
  by_cases hlt : i < bks.reverse.length
  · rw [List.getElem?_append_left hlt] at hi
    obtain ⟨ti, hti, htk⟩ := HasKindList.getElem?_typed hRev i ki hi
    simp [envSubst, hti, htk]
  · have hge : bks.reverse.length ≤ i := by omega
    rw [List.getElem?_append_right hge] at hi
    have hnone : bs.reverse[i]? = none := List.getElem?_eq_none (by omega)
    simp only [envSubst, hnone, hLen]
    exact .var hi

theorem HasKind.substBindings_closed {E : Env} {Γ : List IndexKind}
    {bs : List Term} {bks : List IndexKind} {body : Term} {rk : IndexKind}
    (hBs : HasKindList E Γ bs bks)
    (hBody : HasKind E bks.reverse body rk) :
    HasKind E Γ (_root_.Flick.TypeIndex.substBindings bs body) rk := by
  have hRev := HasKindList.reverse hBs
  refine HasKind.subst hBody ?_
  intro i ki hi
  obtain ⟨ti, hti, htk⟩ := HasKindList.getElem?_typed hRev i ki hi
  simp [envSubst, hti, htk]

theorem HasKind.substOne {E : Env} {Γ : List IndexKind}
    {arg body : Term} {a b : IndexKind}
    (hArg : HasKind E Γ arg a)
    (hBody : HasKind E (a :: Γ) body b) :
    HasKind E Γ (_root_.Flick.TypeIndex.substOne arg body) b :=
  HasKind.substBindings (.cons hArg .nil) hBody


end Flick.TypeIndex
