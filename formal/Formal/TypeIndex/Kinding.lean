import Formal.TypeIndex.Kinding.Subkind
import Formal.TypeIndex.Kinding.Defs
import Formal.TypeIndex.Kinding.Subst
import Formal.TypeIndex.Kinding.Invert

namespace Flick.TypeIndex

/-! ## Pattern Match Kind Preservation and α-Invariance -/

private theorem matchPat_preserves_kind_one {E : Env} {Γ : List IndexKind}
    {p : Pat} {sk : IndexKind} {bks : List IndexKind}
    (hPat : PatHasKind E p sk bks) :
    ∀ {t : Term} {bs : List Term},
      HasKind E Γ t sk → matchPat p t = .yes bs → HasKindList E Γ bs bks := by
  refine @PatHasKind.rec E
    (fun p sk bks _ =>
      ∀ {t : Term} {bs : List Term},
        HasKind E Γ t sk → matchPat p t = .yes bs → HasKindList E Γ bs bks)
    (fun ps ks bks _ =>
      ∀ {ts : List Term} {bs : List Term},
        HasKindList E Γ ts ks → matchPatList ps ts = .yes bs → HasKindList E Γ bs bks)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ hPat
  · -- any
    intro _ t bs _ hMatch
    simp [matchPat] at hMatch; subst hMatch; exact .nil
  · -- var
    intro _ _ t bs hScrut hMatch
    simp [matchPat] at hMatch; subst hMatch; exact .cons hScrut .nil
  · -- or
    intro p1 p2 _ _ _ _ _ t bs _ hMatch
    simp only [matchPat] at hMatch
    cases hm1 : matchPat p1 t <;> cases hm2 : matchPat p2 t <;>
      simp [hm1, hm2] at hMatch <;> subst hMatch <;> exact .nil
  · -- zero
    intro t bs _ hMatch
    cases t with
    | ctor c args =>
      simp only [matchPat] at hMatch
      split at hMatch
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        cases args with
        | nil => simp [matchPatList] at hMatch; subst hMatch; exact .nil
        | cons _ _ => simp at hcond
      · cases hMatch
    | _ => simp [matchPat] at hMatch
  · -- succ
    intro pSub _ _ ih t bs hScrut hMatch
    cases t with
    | ctor c args =>
      simp only [matchPat] at hMatch
      split at hMatch
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨htag, hlen⟩ := hcond
        cases c <;> simp [Ctor.tag] at htag
        cases args with
        | nil => simp at hlen
        | cons a rest =>
          cases rest with
          | cons _ _ => simp at hlen
          | nil =>
            simp only [matchPatList] at hMatch
            cases hpa : matchPat pSub a with
            | apart | unknown => simp [hpa] at hMatch
            | yes b1 =>
              simp only [hpa, Matched.yes.injEq, List.append_nil] at hMatch
              subst hMatch
              obtain ⟨fks, rk, hsig, _, hargs, _⟩ := HasKind.inv_ctor hScrut
              simp only [ctorSig, Option.some.injEq, Prod.mk.injEq] at hsig
              obtain ⟨rfl, rfl⟩ := hsig
              cases hargs with
              | cons ha _ => exact ih ha hpa
      · cases hMatch
    | _ => simp [matchPat] at hMatch
  · -- nil
    intro _ t bs _ hMatch
    cases t with
    | ctor c args =>
      simp only [matchPat] at hMatch
      split at hMatch
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        cases args with
        | nil => simp [matchPatList] at hMatch; subst hMatch; exact .nil
        | cons _ _ => simp at hcond
      · cases hMatch
    | _ => simp [matchPat] at hMatch
  · -- cons
    intro p1 p2 elemK b1 b2 _ _ ih1 ih2 t bs hScrut hMatch
    cases t with
    | ctor c args =>
      simp only [matchPat] at hMatch
      split at hMatch
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨htag, hlen⟩ := hcond
        cases c <;> simp [Ctor.tag] at htag
        rename_i elemK0
        cases args with
        | nil => simp at hlen
        | cons a1 r1 =>
          cases r1 with
          | nil => simp at hlen
          | cons a2 r2 =>
            cases r2 with
            | cons _ _ => simp at hlen
            | nil =>
              obtain ⟨fks, rk, hsig, _, hargs, hsub⟩ := HasKind.inv_ctor hScrut
              simp only [ctorSig, Option.some.injEq, Prod.mk.injEq] at hsig
              obtain ⟨rfl, rfl⟩ := hsig
              simp only [List.length_cons, List.length_nil, List.drop, ctorArrowKind,
                List.foldr] at hsub
              have heq := Subkind.eq_of_list hsub
              injection heq with hkEq
              subst hkEq
              cases hargs with
              | cons ha1 hrest1 =>
                cases hrest1 with
                | cons ha2 _ =>
                  simp only [matchPatList] at hMatch
                  cases hm1 : matchPat p1 a1 <;> cases hm2 : matchPat p2 a2 <;>
                    simp [hm1, hm2] at hMatch
                  subst hMatch
                  exact HasKindList.append (ih1 ha1 hm1) (ih2 ha2 hm2)
      · cases hMatch
    | _ => simp [matchPat] at hMatch
  · -- pair
    intro p1 p2 k1 k2 b1 b2 _ _ ih1 ih2 t bs hScrut hMatch
    cases t with
    | ctor c args =>
      simp only [matchPat] at hMatch
      split at hMatch
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨htag, hlen⟩ := hcond
        cases c <;> simp [Ctor.tag] at htag
        rename_i k10 k20
        cases args with
        | nil => simp at hlen
        | cons a1 r1 =>
          cases r1 with
          | nil => simp at hlen
          | cons a2 r2 =>
            cases r2 with
            | cons _ _ => simp at hlen
            | nil =>
              obtain ⟨fks, rk, hsig, _, hargs, hsub⟩ := HasKind.inv_ctor hScrut
              simp only [ctorSig, Option.some.injEq, Prod.mk.injEq] at hsig
              obtain ⟨rfl, rfl⟩ := hsig
              simp only [List.length_cons, List.length_nil, List.drop, ctorArrowKind,
                List.foldr] at hsub
              have heq := Subkind.eq_of_tuple hsub
              injection heq with hk1 hk2
              subst hk1 hk2
              cases hargs with
              | cons ha1 hrest1 =>
                cases hrest1 with
                | cons ha2 _ =>
                  simp only [matchPatList] at hMatch
                  cases hm1 : matchPat p1 a1 <;> cases hm2 : matchPat p2 a2 <;>
                    simp [hm1, hm2] at hMatch
                  subst hMatch
                  exact HasKindList.append (ih1 ha1 hm1) (ih2 ha2 hm2)
      · cases hMatch
    | _ => simp [matchPat] at hMatch
  · -- some
    intro pSub elemK _ _ ih t bs hScrut hMatch
    cases t with
    | ctor c args =>
      simp only [matchPat] at hMatch
      split at hMatch
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨htag, hlen⟩ := hcond
        cases c <;> simp [Ctor.tag] at htag
        rename_i elemK0
        cases args with
        | nil => simp at hlen
        | cons a1 r1 =>
          cases r1 with
          | cons _ _ => simp at hlen
          | nil =>
            obtain ⟨fks, rk, hsig, _, hargs, hsub⟩ := HasKind.inv_ctor hScrut
            simp only [ctorSig, Option.some.injEq, Prod.mk.injEq] at hsig
            obtain ⟨rfl, rfl⟩ := hsig
            simp only [List.length_cons, List.length_nil, List.drop, ctorArrowKind,
              List.foldr] at hsub
            have heq := Subkind.eq_of_option hsub
            injection heq with hkEq
            subst hkEq
            cases hargs with
            | cons ha1 _ =>
              simp only [matchPatList] at hMatch
              cases hpa : matchPat pSub a1 with
              | apart | unknown => simp [hpa] at hMatch
              | yes b1 =>
                simp only [hpa, Matched.yes.injEq, List.append_nil] at hMatch
                subst hMatch
                exact ih ha1 hpa
      · cases hMatch
    | _ => simp [matchPat] at hMatch
  · -- none
    intro _ t bs _ hMatch
    cases t with
    | ctor c args =>
      simp only [matchPat] at hMatch
      split at hMatch
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        cases args with
        | nil => simp [matchPatList] at hMatch; subst hMatch; exact .nil
        | cons _ _ => simp at hcond
      · cases hMatch
    | _ => simp [matchPat] at hMatch
  · -- yes
    intro t bs _ hMatch
    cases t with
    | ctor c args =>
      simp only [matchPat] at hMatch
      split at hMatch
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        cases args with
        | nil => simp [matchPatList] at hMatch; subst hMatch; exact .nil
        | cons _ _ => simp at hcond
      · cases hMatch
    | _ => simp [matchPat] at hMatch
  · -- no
    intro t bs _ hMatch
    cases t with
    | ctor c args =>
      simp only [matchPat] at hMatch
      split at hMatch
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        cases args with
        | nil => simp [matchPatList] at hMatch; subst hMatch; exact .nil
        | cons _ _ => simp at hcond
      · cases hMatch
    | _ => simp [matchPat] at hMatch
  · -- named
    intro name fs sig _ hlookup _ _ ihfs t bs hScrut hMatch
    cases t with
    | ctor c args =>
      simp only [matchPat] at hMatch
      split at hMatch
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨htag, hlen⟩ := hcond
        cases c <;> simp [Ctor.tag] at htag
        subst htag
        obtain ⟨fks, rk, hsig, _, hargs, _⟩ := HasKind.inv_ctor hScrut
        simp only [ctorSig, hlookup, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsig
        obtain ⟨rfl, rfl⟩ := hsig
        rw [← hlen] at hargs
        exact ihfs hargs hMatch
      · cases hMatch
    | _ => simp [matchPat] at hMatch
  · -- sym
    intro _ t bs _ hMatch
    cases t with
    | sym _ => simp only [matchPat] at hMatch; split at hMatch <;> cases hMatch; exact .nil
    | _ => simp [matchPat] at hMatch
  · -- chr
    intro _ t bs _ hMatch
    cases t with
    | chr _ => simp only [matchPat] at hMatch; split at hMatch <;> cases hMatch; exact .nil
    | _ => simp [matchPat] at hMatch
  · -- int
    intro _ _ _ t bs _ hMatch
    cases t with
    | int _ => simp only [matchPat] at hMatch; split at hMatch <;> cases hMatch; exact .nil
    | _ => simp [matchPat] at hMatch
  · -- nil
    intro ts bs hTerms hMatch
    cases hTerms with
    | nil => simp [matchPatList] at hMatch; subst hMatch; exact .nil
  · -- cons
    intro p ps _ _ _ _ _ _ ihp ihps ts bs hTerms hMatch
    cases hTerms with
    | @cons _ t ts' _ _ ht hts =>
      simp only [matchPatList] at hMatch
      cases hm1 : matchPat p t <;> cases hm2 : matchPatList ps ts' <;>
        simp [hm1, hm2] at hMatch
      subst hMatch
      exact HasKindList.append (ihp ht hm1) (ihps hts hm2)

/-- Successful pattern matching against a well-kinded scrutinee yields bindings
with the exact kinds declared by `PatHasKind`. -/
theorem matchPat_preserves_kind {E : Env} {Γ : List IndexKind}
    {p : Pat} {t : Term} {sk : IndexKind} {bks : List IndexKind} {bs : List Term}
    (hPat : PatHasKind E p sk bks)
    (hScrut : HasKind E Γ t sk)
    (hMatch : matchPat p t = .yes bs) :
    HasKindList E Γ bs bks :=
  matchPat_preserves_kind_one hPat hScrut hMatch

theorem matchPatList_preserves_kind {E : Env} {Γ : List IndexKind}
    {ps : List Pat} {ts : List Term} {ks bks : List IndexKind} {bs : List Term}
    (hPats : PatListHasKind E ps ks bks)
    (hTerms : HasKindList E Γ ts ks)
    (hMatch : matchPatList ps ts = .yes bs) :
    HasKindList E Γ bs bks := by
  induction ps generalizing ts ks bks bs with
  | nil =>
    cases hPats with
    | nil =>
      cases hTerms with
      | nil => simp [matchPatList] at hMatch; subst hMatch; exact .nil
  | cons p rest ih =>
    cases hPats with
    | cons hp hrest =>
      cases hTerms with
      | @cons _ t ts' _ _ ht hts =>
        simp only [matchPatList] at hMatch
        cases hm1 : matchPat p t <;> cases hm2 : matchPatList rest ts' <;>
          simp [hm1, hm2] at hMatch
        subst hMatch
        exact HasKindList.append (matchPat_preserves_kind hp ht hm1) (ih hrest hts hm2)

theorem PatHasKind.alpha {E : Env} {p₁ p₂ : Pat} {k : IndexKind} {bks : List IndexKind}
    (hp : PatHasKind E p₁ k bks) (hα : AlphaEquivPat p₁ p₂) :
    PatHasKind E p₂ k bks := by
  refine (@PatHasKind.rec E
    (fun p₁ k bks _ => ∀ {p₂ : Pat}, AlphaEquivPat p₁ p₂ → PatHasKind E p₂ k bks)
    (fun ps₁ ks bks _ =>
      ∀ {ps₂ : List Pat}, AlphaEquivPatList ps₁ ps₂ → PatListHasKind E ps₂ ks bks)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ hp) hα
  · intro _ _ hα; cases hα; exact .any
  · intro _ _ _ hα; cases hα; exact .var
  · intro _ _ _ _ _ ih1 ih2 _ hα
    cases hα with | or ha1 ha2 => exact .or (ih1 ha1) (ih2 ha2)
  · intro _ hα
    cases hα with | ctor hfs => cases hfs; exact .zero
  · intro _ _ _ ih _ hα
    cases hα with
    | ctor hfs =>
      cases hfs with | cons ha1 hrest => cases hrest; exact .succ (ih ha1)
  · intro _ _ hα
    cases hα with | ctor hfs => cases hfs; exact .nil
  · intro _ _ _ _ _ _ _ ih1 ih2 _ hα
    cases hα with
    | ctor hfs =>
      cases hfs with
      | cons ha1 hrest1 =>
        cases hrest1 with | cons ha2 hrest2 => cases hrest2; exact .cons (ih1 ha1) (ih2 ha2)
  · intro _ _ _ _ _ _ _ _ ih1 ih2 _ hα
    cases hα with
    | ctor hfs =>
      cases hfs with
      | cons ha1 hrest1 =>
        cases hrest1 with | cons ha2 hrest2 => cases hrest2; exact .pair (ih1 ha1) (ih2 ha2)
  · intro _ _ _ _ ih _ hα
    cases hα with
    | ctor hfs =>
      cases hfs with | cons ha1 hrest => cases hrest; exact .some (ih ha1)
  · intro _ _ hα
    cases hα with | ctor hfs => cases hfs; exact .none
  · intro _ hα
    cases hα with | ctor hfs => cases hfs; exact .yes
  · intro _ hα
    cases hα with | ctor hfs => cases hfs; exact .no
  · intro _ _ _ _ hlook hlen _ ihfs _ hα
    cases hα with
    | ctor hafs =>
      have hfs2 := ihfs hafs
      have hlenEq := congrArg List.length (eraseNamesPatList_eq_of_alpha hafs)
      simp only [eraseNamesPatList_length] at hlenEq
      rw [hlenEq] at hfs2 ⊢
      exact .named hlook (by omega) hfs2
  · intro s _ hα; cases hα; exact .sym s
  · intro c _ hα; cases hα; exact .chr c
  · intro _ _ hk _ hα; cases hα; exact .int hk
  · intro _ hα; cases hα; exact .nil
  · intro _ _ _ _ _ _ _ _ ihp ihrest _ hα
    cases hα with | cons ha harest => exact .cons (ihp ha) (ihrest harest)

theorem AlphaEquiv.preserves_kind {E : Env} {Γ : List IndexKind}
    {t₁ t₂ : Term} {k : IndexKind}
    (hα : AlphaEquiv t₁ t₂) (ht : HasKind E Γ t₁ k) :
    HasKind E Γ t₂ k := by
  refine (@HasKind.rec E
    (fun Γ t₁ k _ => ∀ {t₂ : Term}, AlphaEquiv t₁ t₂ → HasKind E Γ t₂ k)
    (fun Γ ts₁ ks _ => ∀ {ts₂ : List Term}, AlphaEquivList ts₁ ts₂ → HasKindList E Γ ts₂ ks)
    (fun Γ sk rk arms₁ _ =>
      ∀ {arms₂ : List (Pat × Term)}, AlphaEquivArms arms₁ arms₂ → HasKindArms E Γ sk rk arms₂)
    (fun Γ fs₁ _ =>
      ∀ {fs₂ : List (String × Term)}, AlphaEquivFields fs₁ fs₂ → HasKindFields E Γ fs₂)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ ht) hα
  · intro _ _ _ hi _ hα; cases hα; exact .var hi
  · intro _ _ _ _ _ hsig hlen _ ih _ hα
    cases hα with
    | ctor ha =>
      have hargs2 := ih ha
      have hlenEq := congrArg List.length (eraseNamesList_eq_of_alpha ha)
      simp only [eraseNamesList_length] at hlenEq
      rw [hlenEq] at hargs2 ⊢
      exact .ctor hsig (by omega) hargs2
  · intro _ _ _ _ heq hlen _ ih _ hα
    cases hα with
    | call ha =>
      have hargs2 := ih ha
      have hlenEq := congrArg List.length (eraseNamesList_eq_of_alpha ha)
      simp only [eraseNamesList_length] at hlenEq
      rw [hlenEq] at hargs2 ⊢
      exact .call heq (by omega) hargs2
  · intro _ _ _ hlen _ ih _ hα
    cases hα with
    | prim ha =>
      have hargs2 := ih ha
      have hlenEq := congrArg List.length (eraseNamesList_eq_of_alpha ha)
      simp only [eraseNamesList_length] at hlenEq
      rw [hlenEq] at hargs2 ⊢
      exact .prim (by omega) hargs2
  · intro _ _ _ _ _ _ ih _ hα
    cases hα with | lam hab => exact .lam (ih hab)
  · intro _ _ _ _ _ _ _ ihf iha _ hα
    cases hα with | app haf haa => exact .app (ihf haf) (iha haa)
  · intro _ _ _ _ _ _ _ _ ihv ihb _ hα
    cases hα with | letIn hav hab => exact .letIn (ihv hav) (ihb hab)
  · intro _ _ _ _ _ _ _ _ ihc ihy ihn _ hα
    cases hα with | if_ hac hay han => exact .if_ (ihc hac) (ihy hay) (ihn han)
  · intro _ _ _ _ _ _ _ ihs iharms _ hα
    cases hα with | match_ has haarms => exact .match_ (ihs has) (iharms haarms)
  · intro _ s _ hα; cases hα; exact .sym s
  · intro _ c _ hα; cases hα; exact .chr c
  · intro _ n _ hα; cases hα; exact .int n
  · intro _ _ _ ihfs _ hα
    cases hα with | recClosed hafs => exact .recClosed (ihfs hafs)
  · intro _ _ _ _ _ hsub ih _ hα; exact .sub (ih hα) hsub
  · intro _ _ hα; cases hα; exact .nil
  · intro _ _ _ _ _ _ _ iht ihrest _ hα
    cases hα with | cons hat harest => exact .cons (iht hat) (ihrest harest)
  · intro _ _ _ _ hα; cases hα; exact .nil
  · intro _ _ _ _ _ _ _ hp _ _ ihb ihrest _ hα
    cases hα with | cons hap hab harest => exact .cons (PatHasKind.alpha hp hap) (ihb hab) (ihrest harest)
  · intro _ _ hα; cases hα; exact .nil
  · intro _ _ _ _ _ _ iht ihrest _ hα
    cases hα with | cons hat harest => exact .cons (iht hat) (ihrest harest)

end Flick.TypeIndex
