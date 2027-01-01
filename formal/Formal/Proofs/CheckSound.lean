import Formal.Proofs.Check

/-!
# `check_sound`: what the checker accepts holds

By induction on the certificate: each rule's conclusion holds when its
premises do. `refl` rests on `norm_sound`, `cong` and the splits on the
fundamental lemma, `funext` on the equality of functions, and a lemma on
its own soundness at the values its arguments evaluate to. `induct` is
induction on the length of the list, and `ih` its hypothesis.
-/

namespace Flick.PT

open Classical in
/-- The arguments of a lemma evaluate to values of the types of its variables. -/
theorem args_eval {P : Prog} (hP : P.WF) {Γ Δ : List Ty} {ts : List Ty} {args : List Tm}
    (hlen : args.length = Δ.length)
    (hargs : ∀ j, j < args.length →
      infer P.schemes Γ (args.getD j .unit) = some ((Δ.getD j .unit).subst (tyInst ts)))
    {θ : Nat → Ty} {γ : Nat → Tm} (hV : Vals P.bodies θ Γ γ) :
    ∃ va : Nat → Tm, Vals P.bodies (fun n => (tyInst ts n).subst θ) Δ va ∧
      (∀ j, j < Δ.length → Eval P.bodies ((argSubst args j).subst γ) (va j)) ∧
      RS P.bodies (fun n => (tyInst ts n).subst θ) Δ (fun j => (argSubst args j).subst γ) va := by
  have hG := hP.globOK
  let θ' : Nat → Ty := fun n => (tyInst ts n).subst θ
  -- each argument evaluates to a value of its type
  have arg : ∀ j t, Δ[j]? = some t →
      ∃ v, Eval P.bodies ((argSubst args j).subst γ) v ∧ R P.bodies (t.subst θ') v v := by
    intro j t hj
    have hjl : j < args.length := hlen ▸ (List.getElem?_eq_some_iff.mp hj).1
    have hT := infer_sound (hargs j hjl)
    have hgd : Δ.getD j .unit = t := by simp [List.getD, hj]
    rw [hgd] at hT
    obtain ⟨v, v', ev, ev', r⟩ := fundamental hG hT θ γ γ hV.rs
    have hsub : argSubst args j = args.getD j .unit := by
      simp [argSubst, List.getD, List.getElem?_eq_getElem hjl]
    rw [Ty.subst_subst] at r
    cases ev.det ev'
    exact ⟨v, hsub ▸ ev, r⟩
  let va : Nat → Tm := fun j =>
    if hj : j < Δ.length then
      Classical.choose (arg j Δ[j] (List.getElem?_eq_getElem hj))
    else .var j
  have hva : ∀ j t, Δ[j]? = some t →
      Eval P.bodies ((argSubst args j).subst γ) (va j) ∧ R P.bodies (t.subst θ') (va j) (va j) := by
    intro j t hj
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hj
    subst hget
    simp only [va, dite_eq_left hlt]
    exact Classical.choose_spec (arg j Δ[j] (List.getElem?_eq_getElem hlt))
  exact ⟨va, fun j t hj => (hva j t hj).2,
    fun j hj => (hva j Δ[j] (List.getElem?_eq_getElem hj)).1,
    fun j t hj => E.of_value (hva j t hj).1 (hva j t hj).2 |>.symm⟩

/-- An instance of a statement holds where the statement holds at the values
of the arguments. -/
theorem instanceOf_sound {P : Prog} (hP : P.WF) {k : Nat} {s l : Stmt} {ts : List Ty}
    {args : List Tm} {hs : List Nat} (hl : l.Typed P.schemes)
    (h : instanceOf P k s l ts args hs = true) {θ : Nat → Ty} {γ : Nat → Tm}
    (hV : Vals P.bodies θ s.ctx γ) (hF : s.FactsHold P.bodies θ γ)
    (hHolds : ∀ va, Vals P.bodies (fun n => (tyInst ts n).subst θ) l.ctx va →
      l.FactsHold P.bodies (fun n => (tyInst ts n).subst θ) va →
      (∀ j, j < l.ctx.length → Eval P.bodies ((argSubst args j).subst γ) (va j)) →
      E P.bodies (l.ty.subst (fun n => (tyInst ts n).subst θ)) (l.lhs.subst va) (l.rhs.subst va)) :
    E P.bodies (s.ty.subst θ) (s.lhs.subst γ) (s.rhs.subst γ) := by
  have hG := hP.globOK
  simp only [instanceOf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hst, hlen⟩, hhs⟩, hlhs⟩, hrhs⟩, hty⟩, hargs⟩, hfacts⟩ := h
  obtain ⟨hlt, hrt, hlf⟩ := hl
  obtain ⟨_, _, hsf⟩ := Stmt.typed?_sound hst
  obtain ⟨va, hVa, hev, hrel⟩ := args_eval hP hlen hargs hV
  -- each premise of the lemma is a fact of the statement, by normal forms
  have hFa : l.FactsHold P.bodies (fun n => (tyInst ts n).subst θ) va := by
    intro g hg
    obtain ⟨j, hj, hjg⟩ := List.getElem_of_mem hg
    subst hjg
    have hj' := hfacts j (hhs ▸ hj)
    rw [List.getElem?_eq_getElem hj] at hj'
    split at hj'
    · rename_i f g' hf hg'
      simp only [Option.some.injEq] at hg'
      subst hg'
      simp only [factProves, factAt, Bool.and_eq_true, beq_iff_eq] at hj'
      obtain ⟨⟨⟨⟨hfty, hgl⟩, hgr⟩, hnl⟩, hnr⟩ := hj'
      obtain ⟨tfl, tfr⟩ := hsf f (List.mem_of_getElem? hf)
      obtain ⟨tgl, tgr⟩ := hlf _ hg
      rw [hfty] at tfl tfr
      have eqL := same_normal_form hP tfl (infer_sound hgl) k hnl θ γ γ hV.rs
      have eqR := same_normal_form hP tfr (infer_sound hgr) k hnr θ γ γ hV.rs
      have hf₀ := hF f (List.mem_of_getElem? hf)
      rw [hfty] at hf₀
      rw [Tm.subst_subst, Ty.subst_subst] at eqL eqR
      rw [Ty.subst_subst] at hf₀
      exact (((fundamental hG tgl _ _ _ hrel).symm.trans eqL.symm).trans hf₀).trans
        (eqR.trans (fundamental hG tgr _ _ _ hrel))
    · simp at hj'
  have hc := hHolds va hVa hFa hev
  rw [hlhs, hrhs, hty, Tm.subst_subst, Tm.subst_subst, Ty.subst_subst]
  exact ((fundamental hG hlt _ _ _ hrel).trans hc).trans (fundamental hG hrt _ _ _ hrel).symm

/-- **Soundness of the checker**, under an induction in progress. -/
theorem checkIn_sound {P : Prog} (hP : P.WF) {k : Nat} {L : List Stmt}
    (hL : ∀ l ∈ L, l.Holds P.bodies ∧ l.Typed P.schemes) :
    ∀ (c : Cert) (I : Option Ind) (s : Stmt), checkIn P k L I s c = true → s.HoldsIn P I := by
  have hG := hP.globOK
  intro c
  induction c with
  | refl =>
    intro I s h
    simp only [checkIn, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨ht, hn⟩ := h
    obtain ⟨hl, hr, _⟩ := Stmt.typed?_sound ht
    intro θ γ hV _ _
    exact same_normal_form hP hl hr k hn θ γ γ hV.rs
  | symm p ih =>
    intro I s h θ γ hV hF hI
    exact (ih I _ h θ γ hV hF hI).symm
  | trans m p q ihp ihq =>
    intro I s h θ γ hV hF hI
    simp only [checkIn, Bool.and_eq_true] at h
    exact (ihp I _ h.1 θ γ hV hF hI).trans (ihq I _ h.2 θ γ hV hF hI)
  | cong c t a b p ih =>
    intro I s h θ γ hV hF hI
    simp only [checkIn, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hl, hr⟩, hc⟩, hp⟩ := h
    have hab := ih I _ hp θ γ hV hF hI
    rw [hl, hr, Tm.inst_subst, Tm.inst_subst]
    exact fundamental hG (infer_sound hc) θ _ _ (hV.rs.cons hab)
  | funext p ih =>
    intro I s h θ γ hV hF hI
    cases hty : s.ty with
    | arrow a b =>
      simp only [checkIn, hty, Bool.and_eq_true] at h
      obtain ⟨ht, hp⟩ := h
      obtain ⟨hl, hr, _⟩ := Stmt.typed?_sound ht
      rw [hty] at hl hr
      obtain ⟨f, f', ef, ef', rf⟩ := fundamental hG hl θ γ γ hV.rs
      obtain ⟨g, g', eg, eg', rg⟩ := fundamental hG hr θ γ γ hV.rs
      cases ef.det ef'; cases eg.det eg'
      simp only [Ty.subst] at rf rg ⊢
      obtain ⟨_, fb, _, _, rfl, hf₂, _⟩ := R.arrow_lam rf
      cases hf₂
      obtain ⟨_, gb, _, _, rfl, hg₂, hgb⟩ := R.arrow_lam rg
      cases hg₂
      refine ⟨_, _, ef, eg, ?_⟩
      simp only [R]
      intro v w hvw
      have hvv : R P.bodies (a.subst θ) v v := hvw.trans hvw.symm
      have back : ∀ e : Tm, (e.ren .succ).subst (scons v γ) = e.subst γ := fun e => by
        rw [Tm.ren_subst]; rfl
      have hfacts : Stmt.FactsHold P.bodies
          { ctx := a :: s.ctx, facts := shiftFacts s.facts,
            lhs := .app (s.lhs.ren .succ) (.var 0), rhs := .app (s.rhs.ren .succ) (.var 0),
            ty := b } θ (scons v γ) := by
        intro fct hm
        simp only [shiftFacts, List.mem_map] at hm
        obtain ⟨f₀, hf₀, rfl⟩ := hm
        simp only [back]
        exact hF f₀ hf₀
      obtain ⟨u₁, u₂, eu₁, eu₂, ru⟩ :=
        ih _ _ hp θ (scons v γ) (hV.cons hvv) hfacts (hI.shift fun _ => rfl)
      simp only [Tm.subst, back] at eu₁ eu₂
      cases eu₁ with
      | app hf hx hb =>
        cases ef.det hf
        cases hvv.value.1.eval.det hx
        cases eu₂ with
        | app hg' hx' hb' =>
          cases eg.det hg'
          cases hvv.value.1.eval.det hx'
          obtain ⟨u₂', u₃, e₂, e₃, r₂₃⟩ := hgb v w hvw
          cases hb'.det e₂
          exact ⟨u₁, u₃, hb, e₃, ru.trans r₂₃⟩
    | _ => simp [checkIn, hty] at h
  | split x p q ihp ihq =>
    intro I s h
    simp only [checkIn, Bool.and_eq_true] at h
    obtain ⟨ht, h⟩ := h
    have hs := Stmt.typed?_sound ht
    -- the value of `x` is that of the case: the rest keep theirs
    have keep : ∀ {θ : Nat → Ty} {γ γ' : Nat → Tm} {t : Tm} {j : Nat}, Vals P.bodies θ s.ctx γ →
        (∀ i, i ≠ x → (Tm.var (i + j)).subst γ' = γ i) →
        (∀ T, s.ctx[x]? = some T → E P.bodies (T.subst θ) (γ x) (t.subst γ')) →
        RS P.bodies θ s.ctx γ (fun i => (at? x t j i).subst γ') := by
      intro θ γ γ' t j hV hrest hx n T hn
      by_cases hnx : n = x
      · subst hnx; simp only [at?]; exact hx T hn
      · simp only [at?, ite_eq_right hnx, hrest n hnx]; exact hV.rs n T hn
    cases hx : s.ctx[x]? with
    | none => simp [hx] at h
    | some T =>
      cases T with
      | unit =>
        simp only [hx] at h
        refine Stmt.holds_of_cases hP hs (σ₁ := at? x .unit 0) (c₁ := s.ctx) ?_ (ihp _ _ h)
          (ihp _ _ h)
        intro θ γ hV hI
        refine .inl ⟨γ, hV, hI, keep hV (fun i _ => rfl) fun T hT => ?_⟩
        rw [hx] at hT; cases hT
        have hu := hV x .unit hx
        rw [R.unit_eq hu]
        exact ⟨_, _, .unit, .unit, by simp only [Ty.subst, R]⟩
      | prod a b =>
        simp only [hx] at h
        refine Stmt.holds_of_cases hP hs (σ₁ := at? x (.pair (.var 1) (.var 0)) 2)
          (c₁ := b :: a :: s.ctx) ?_ (ihp _ _ h) (ihp _ _ h)
        intro θ γ hV hI
        have hp := hV x _ hx
        simp only [Ty.subst] at hp
        obtain ⟨v₁, v₂, _, _, hγx, _, r₁, r₂⟩ := R.prod_eq hp
        refine .inl ⟨scons v₂ (scons v₁ γ), (hV.cons (by rw [hγx] at hp; exact hp.1)).cons
          (by rw [hγx] at hp; exact hp.2), hI.shift fun _ => rfl, keep hV (fun i _ => rfl) fun T hT => ?_⟩
        rw [hx] at hT; cases hT
        have := (hV x _ hx).E
        rw [hγx] at this ⊢
        exact this
      | sum a b =>
        simp only [hx, Bool.and_eq_true] at h
        refine Stmt.holds_of_cases hP hs (σ₁ := at? x (.inl (.var 0) b) 1) (c₁ := a :: s.ctx)
          (σ₂ := at? x (.inr a (.var 0)) 1) (c₂ := b :: s.ctx) ?_ (ihp _ _ h.1) (ihq _ _ h.2)
        intro θ γ hV hI
        have hsx := hV x _ hx
        simp only [Ty.subst] at hsx
        rcases R.sum_eq hsx with ⟨v₁, _, d₁, _, hγx, _, _⟩ | ⟨v₁, _, d₁, _, hγx, _, _⟩
        · rw [hγx] at hsx
          refine .inl ⟨scons v₁ γ, hV.cons hsx, hI.shift fun _ => rfl,
            keep hV (fun i _ => rfl) fun T hT => ?_⟩
          rw [hx] at hT; cases hT
          rw [hγx]
          exact R.E (G := P.bodies) (t := (Ty.sum a b).subst θ) (by simp only [Ty.subst]; exact hsx)
        · rw [hγx] at hsx
          refine .inr ⟨scons v₁ γ, hV.cons hsx, hI.shift fun _ => rfl,
            keep hV (fun i _ => rfl) fun T hT => ?_⟩
          rw [hx] at hT; cases hT
          rw [hγx]
          exact R.E (G := P.bodies) (t := (Ty.sum a b).subst θ) (by simp only [Ty.subst]; exact hsx)
      | list a =>
        simp only [hx, Bool.and_eq_true] at h
        refine Stmt.holds_of_cases hP hs (σ₁ := at? x (.nil a) 0) (c₁ := s.ctx)
          (σ₂ := at? x (.cons (.var 1) (.var 0)) 2) (c₂ := .list a :: a :: s.ctx) ?_
          (ihp _ _ h.1) (ihq _ _ h.2)
        intro θ γ hV hI
        have hlx := hV x _ hx
        simp only [Ty.subst] at hlx
        rcases R.list_eq hlx with ⟨d, hγx⟩ | ⟨v, w, hγx, hv, hw⟩
        · refine .inl ⟨γ, hV, hI, keep hV (fun i _ => rfl) fun T hT => ?_⟩
          rw [hx] at hT; cases hT
          rw [hγx]
          exact ⟨_, _, .nil, .nil, by simp only [Ty.subst, R]; exact .nil⟩
        · refine .inr ⟨scons w (scons v γ), (hV.cons hv).cons (by simpa only [Ty.subst] using hw),
            hI.tail hγx, keep hV (fun i _ => rfl) fun T hT => ?_⟩
          rw [hx] at hT; cases hT
          have := (hV x _ hx).E
          rw [hγx] at this ⊢
          exact this
      | var | arrow => simp [hx] at h
  | fact n =>
    intro I s h θ γ _ hF _
    simp only [checkIn, beq_iff_eq] at h
    exact hF _ (List.mem_of_getElem? h)
  | lemma i ts args =>
    intro I s h θ γ hV _ _
    cases hl : L[i]? with
    | none => simp [checkIn, hl] at h
    | some l =>
      simp only [checkIn, hl, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
        List.isEmpty_iff] at h
      obtain ⟨⟨⟨⟨⟨hnf, hlen⟩, hlhs⟩, hrhs⟩, hty⟩, hargs⟩ := h
      obtain ⟨hHolds, hlt, hrt, _⟩ := hL l (List.mem_of_getElem? hl)
      obtain ⟨va, hVa, _, hrel⟩ := args_eval hP hlen hargs hV
      have hc := hHolds _ va hVa (by intro f hf; rw [hnf] at hf; cases hf)
      rw [hlhs, hrhs, hty, Tm.subst_subst, Tm.subst_subst, Ty.subst_subst]
      exact ((fundamental hG hlt _ _ _ hrel).trans hc).trans (fundamental hG hrt _ _ _ hrel).symm
  | lemmaF i ts args hs =>
    intro I s h θ γ hV hF _
    cases hl : L[i]? with
    | none => simp [checkIn, hl] at h
    | some l =>
      simp only [checkIn, hl] at h
      obtain ⟨hHolds, hlT⟩ := hL l (List.mem_of_getElem? hl)
      exact instanceOf_sound hP hlT h hV hF fun va hVa hFa _ => hHolds _ va hVa hFa
  | induct x p ihp =>
    intro I s h
    simp only [checkIn] at h
    split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨ht, hp⟩ := h
      have hsound := ihp _ _ hp
      -- by induction on the length of the list, at all values at once
      have all : ∀ n θ γ, Vals P.bodies θ s.ctx γ → s.FactsHold P.bodies θ γ → (γ x).len = n →
          E P.bodies (s.ty.subst θ) (s.lhs.subst γ) (s.rhs.subst γ) := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ihn =>
          intro θ γ hV hF hlen
          refine hsound θ γ hV hF ?_
          intro J hJ
          cases hJ
          refine ⟨Stmt.typed?_sound ht, n, ?_, ?_, ?_⟩
          · intro i hi
            simp only [List.mem_singleton] at hi
            subst hi
            exact Nat.le_of_eq hlen
          · intro i hi; cases hi
          · intro θ' δ hV' hF' hlt
            exact ihn _ hlt θ' δ hV' hF' rfl
      exact fun θ γ hV hF _ => all _ θ γ hV hF rfl
    · cases h
  | ih ts args hs =>
    intro I s h θ γ hV hF hI
    cases I with
    | none => simp [checkIn] at h
    | some I =>
      simp only [checkIn, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hinst, hat⟩, hvar⟩ := h
      obtain ⟨hT, n, _, hbelow, hhyp⟩ := hI I rfl
      refine instanceOf_sound hP hT hinst hV hF fun va hVa hFa hev => hhyp _ va hVa hFa ?_
      -- the list of the instance is a variable shorter than the list at the start
      split at hvar
      · rename_i i hi
        have hsub : argSubst args I.at_ = .var i := by simp [argSubst, List.getD, hi]
        have hev' := hev I.at_ hat
        rw [hsub] at hev'
        -- the variable has a type in the statement, so its term is a value
        have hγi : Value (γ i) := by
          simp only [instanceOf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
            List.mem_range] at hinst
          obtain ⟨⟨⟨⟨⟨⟨⟨_, hlen⟩, _⟩, _⟩, _⟩, _⟩, hargs⟩, _⟩ := hinst
          have hT := hargs I.at_ (hlen ▸ hat)
          have hgd : args.getD I.at_ .unit = .var i := by simp [List.getD, hi]
          rw [hgd] at hT
          exact (hV i _ hT).value.1
        rw [← hγi.eval.det hev']
        exact hbelow i (by simpa using hvar)
      · cases hvar

/-- **Soundness of the checker.** -/
theorem check_sound {P : Prog} (hP : P.WF) {k : Nat} {L : List Stmt}
    (hL : ∀ l ∈ L, l.Holds P.bodies ∧ l.Typed P.schemes) (c : Cert) (s : Stmt)
    (h : check P k L s c = true) : s.Holds P.bodies :=
  fun θ γ hV hF => checkIn_sound hP hL c none s h θ γ hV hF (fun _ h => by cases h)

/-! ## Programs and lists of statements -/

/-- Each body checks at its scheme with the globals before it. -/
def Prog.wf? (P : Prog) : Bool :=
  (List.range P.length).all fun g =>
    match P[g]? with
    | some (b, σ) => infer (P.schemes.take g) [] b == some σ
    | none => false

theorem Prog.wf?_sound {P : Prog} (h : P.wf? = true) : P.WF := by
  intro g hg
  simp only [Prog.wf?, List.all_eq_true, List.mem_range] at h
  have := h g hg
  rw [List.getElem?_eq_getElem hg] at this
  simp only [beq_iff_eq] at this
  exact infer_sound this

/-- Statements checked in order: each, once checked, is a lemma of the
later ones. -/
def checkAll (P : Prog) (k : Nat) : List Stmt → List (Stmt × Cert) → Bool
  | _, [] => true
  | L, (s, c) :: rest => s.typed? P.schemes && check P k L s c && checkAll P k (L ++ [s]) rest

theorem checkAll_sound {P : Prog} (hP : P.WF) {k : Nat} :
    ∀ (items : List (Stmt × Cert)) (L : List Stmt),
    (∀ l ∈ L, l.Holds P.bodies ∧ l.Typed P.schemes) → checkAll P k L items = true →
    ∀ s ∈ items.map Prod.fst, s.Holds P.bodies ∧ s.Typed P.schemes := by
  intro items
  induction items with
  | nil => intro _ _ _ s hs; simp at hs
  | cons item rest ih =>
    intro L hL h s hs
    obtain ⟨s₀, c₀⟩ := item
    simp only [checkAll, Bool.and_eq_true] at h
    obtain ⟨⟨ht, hc⟩, hrest⟩ := h
    have h₀ : s₀.Holds P.bodies ∧ s₀.Typed P.schemes :=
      ⟨check_sound hP hL c₀ s₀ hc, Stmt.typed?_sound ht⟩
    have hL' : ∀ l ∈ L ++ [s₀], l.Holds P.bodies ∧ l.Typed P.schemes := by
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact hL l hl
      · simp at hl; subst hl; exact h₀
    simp only [List.map_cons, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact h₀
    · exact ih (L ++ [s₀]) hL' hrest s hs

end Flick.PT
