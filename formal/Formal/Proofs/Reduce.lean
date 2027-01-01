import Formal.Proofs.Fundamental

/-!
# Reduction of open terms

`Step`: one reduction anywhere in a term, under binders too: β, a split
of a pair, a case of an injection, `let`, recursion over a known list, and
a global unfolded. In a
pure, total calculus each is an equality (`Step.sound`), the argument of β
need not be a value, and a step keeps a term typed (`Step.typed`).
-/

namespace Flick.PT

theorem Tm.inst_subst (b v : Tm) (γ : Nat → Tm) :
    (b.inst v).subst γ = b.subst (scons (v.subst γ) γ) := by
  unfold Tm.inst; rw [Tm.subst_subst]; apply Tm.subst_ext; intro n; cases n <;> rfl

theorem Tm.inst2_subst (c v w : Tm) (γ : Nat → Tm) :
    (c.inst2 v w).subst γ = c.subst (scons (w.subst γ) (scons (v.subst γ) γ)) := by
  unfold Tm.inst2; rw [Tm.subst_subst]; apply Tm.subst_ext; intro n
  match n with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

inductive Step (G : List Tm) : Tm → Tm → Prop where
  | beta {a : Ty} {b x : Tm} : Step G (.app (.lam a b) x) (b.inst x)
  | split {x y c : Tm} : Step G (.split (.pair x y) c) (c.inst2 x y)
  | caseL {x l r : Tm} {b : Ty} : Step G (.case (.inl x b) l r) (l.inst x)
  | caseR {x l r : Tm} {a : Ty} : Step G (.case (.inr a x) l r) (r.inst x)
  | let_ {e c : Tm} : Step G (.let_ e c) (c.inst e)
  | glob {g : Nat} {l : List Ty} {t : Tm} : G[g]? = some t → Step G (.glob g l) t
  | lam {a : Ty} {b b₁ : Tm} : Step G b b₁ → Step G (.lam a b) (.lam a b₁)
  | appL {f f₁ x : Tm} : Step G f f₁ → Step G (.app f x) (.app f₁ x)
  | appR {f x x₁ : Tm} : Step G x x₁ → Step G (.app f x) (.app f x₁)
  | pairL {x x₁ y : Tm} : Step G x x₁ → Step G (.pair x y) (.pair x₁ y)
  | pairR {x y y₁ : Tm} : Step G y y₁ → Step G (.pair x y) (.pair x y₁)
  | splitE {e e₁ c : Tm} : Step G e e₁ → Step G (.split e c) (.split e₁ c)
  | splitC {e c c₁ : Tm} : Step G c c₁ → Step G (.split e c) (.split e c₁)
  | inl {x x₁ : Tm} {b : Ty} : Step G x x₁ → Step G (.inl x b) (.inl x₁ b)
  | inr {x x₁ : Tm} {a : Ty} : Step G x x₁ → Step G (.inr a x) (.inr a x₁)
  | caseE {e e₁ l r : Tm} : Step G e e₁ → Step G (.case e l r) (.case e₁ l r)
  | caseL' {e l l₁ r : Tm} : Step G l l₁ → Step G (.case e l r) (.case e l₁ r)
  | caseR' {e l r r₁ : Tm} : Step G r r₁ → Step G (.case e l r) (.case e l r₁)
  | letE {e e₁ c : Tm} : Step G e e₁ → Step G (.let_ e c) (.let_ e₁ c)
  | letC {e c c₁ : Tm} : Step G c c₁ → Step G (.let_ e c) (.let_ e c₁)
  | recN {a : Ty} {n f : Tm} : Step G (.rec_ (.nil a) n f) n
  | recC {x y n f : Tm} :
      Step G (.rec_ (.cons x y) n f) (.app (.app (.app f x) y) (.rec_ y n f))
  | consL {x x₁ y : Tm} : Step G x x₁ → Step G (.cons x y) (.cons x₁ y)
  | consR {x y y₁ : Tm} : Step G y y₁ → Step G (.cons x y) (.cons x y₁)
  | recL {l l₁ n f : Tm} : Step G l l₁ → Step G (.rec_ l n f) (.rec_ l₁ n f)
  | recN' {l n n₁ f : Tm} : Step G n n₁ → Step G (.rec_ l n f) (.rec_ l n₁ f)
  | recF {l n f f₁ : Tm} : Step G f f₁ → Step G (.rec_ l n f) (.rec_ l n f₁)

theorem Prog.body_of {P : Prog} {g : Nat} {t : Tm} (h : P.bodies[g]? = some t) :
    ∃ hg : g < P.length, P[g].1 = t := by
  simp only [Prog.bodies, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨hg, hp⟩ := List.getElem?_eq_some_iff.mp hp
  exact ⟨hg, by rw [hp]⟩

theorem Prog.scheme_of {P : Prog} {g : Nat} {σ : Ty} (h : P.schemes[g]? = some σ) :
    ∃ hg : g < P.length, P[g].2 = σ := by
  simp only [Prog.schemes, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨hg, hp⟩ := List.getElem?_eq_some_iff.mp hp
  exact ⟨hg, by rw [hp]⟩

/-- The body of a global, typed at its scheme with all the globals. -/
theorem Prog.WF.body {P : Prog} (hP : P.WF) {g : Nat} (hg : g < P.length) :
    Typed P.schemes [] P[g].1 P[g].2 :=
  (hP g hg).weaken_globals fun g' σ h => by
    have hlt : g' < g := by
      have := (List.getElem?_eq_some_iff.mp h).1
      simp at this; omega
    rwa [List.getElem?_take_of_lt hlt] at h

theorem Step.typed {P : Prog} (hP : P.WF) {e e' : Tm} (h : Step P.bodies e e') :
    ∀ {Γ : List Ty} {t : Ty}, Typed P.schemes Γ e t → Typed P.schemes Γ e' t := by
  induction h with
  | beta => intro Γ t ht; cases ht with | app hf hx => cases hf with | lam hb => exact hb.inst hx
  | split =>
    intro Γ t ht; cases ht with | split he hc => cases he with | pair hx hy => exact hc.inst2 hx hy
  | caseL => intro Γ t ht; cases ht with | case he hl _ => cases he with | inl hx => exact hl.inst hx
  | caseR => intro Γ t ht; cases ht with | case he _ hr => cases he with | inr hx => exact hr.inst hx
  | let_ => intro Γ t ht; cases ht with | let_ he hc => exact hc.inst he
  | glob hg =>
    intro Γ t ht
    cases ht with
    | glob hσ =>
      rename_i σ θ
      obtain ⟨hlen, rfl⟩ := Prog.body_of hg
      obtain ⟨_, hσ'⟩ := Prog.scheme_of hσ
      have hb := (hP.body hlen).tsubst θ
      rw [hσ'] at hb
      exact hb.weaken_closed Γ
  | lam _ ih => intro Γ t ht; cases ht with | lam hb => exact .lam (ih hb)
  | appL _ ih => intro Γ t ht; cases ht with | app hf hx => exact .app (ih hf) hx
  | appR _ ih => intro Γ t ht; cases ht with | app hf hx => exact .app hf (ih hx)
  | pairL _ ih => intro Γ t ht; cases ht with | pair hx hy => exact .pair (ih hx) hy
  | pairR _ ih => intro Γ t ht; cases ht with | pair hx hy => exact .pair hx (ih hy)
  | splitE _ ih => intro Γ t ht; cases ht with | split he hc => exact .split (ih he) hc
  | splitC _ ih => intro Γ t ht; cases ht with | split he hc => exact .split he (ih hc)
  | inl _ ih => intro Γ t ht; cases ht with | inl hx => exact .inl (ih hx)
  | inr _ ih => intro Γ t ht; cases ht with | inr hx => exact .inr (ih hx)
  | caseE _ ih => intro Γ t ht; cases ht with | case he hl hr => exact .case (ih he) hl hr
  | caseL' _ ih => intro Γ t ht; cases ht with | case he hl hr => exact .case he (ih hl) hr
  | caseR' _ ih => intro Γ t ht; cases ht with | case he hl hr => exact .case he hl (ih hr)
  | letE _ ih => intro Γ t ht; cases ht with | let_ he hc => exact .let_ (ih he) hc
  | letC _ ih => intro Γ t ht; cases ht with | let_ he hc => exact .let_ he (ih hc)
  | recN => intro Γ t ht; cases ht with | rec_ _ hn _ => exact hn
  | recC =>
    intro Γ t ht
    cases ht with
    | rec_ hl hn hf =>
      cases hl with
      | cons hx hy => exact .app (.app (.app hf hx) hy) (.rec_ hy hn hf)
  | consL _ ih => intro Γ t ht; cases ht with | cons hx hy => exact .cons (ih hx) hy
  | consR _ ih => intro Γ t ht; cases ht with | cons hx hy => exact .cons hx (ih hy)
  | recL _ ih => intro Γ t ht; cases ht with | rec_ hl hn hf => exact .rec_ (ih hl) hn hf
  | recN' _ ih => intro Γ t ht; cases ht with | rec_ hl hn hf => exact .rec_ hl (ih hn) hf
  | recF _ ih => intro Γ t ht; cases ht with | rec_ hl hn hf => exact .rec_ hl hn (ih hf)

/-- A related term at the head of a substitution: a value is related to a
term that evaluates to a related value. -/
theorem E.of_value {G : List Tm} {t : Ty} {v x w : Tm} (ev : Eval G x w) (r : R G t v w) :
    E G t v x :=
  ⟨v, w, r.value.1.eval, ev, r⟩

/-- **Each reduction step is an equality.** -/
theorem Step.sound {P : Prog} (hP : P.WF) {e e' : Tm} (h : Step P.bodies e e') :
    ∀ {Γ : List Ty} {t : Ty}, Typed P.schemes Γ e t → Equiv P.bodies Γ e e' t := by
  have hG := hP.globOK
  induction h with
  | beta =>
    intro Γ t ht
    cases ht with
    | app hf hx =>
      cases hf with
      | lam hb =>
        intro θ γ₁ γ₂ hγ
        obtain ⟨v₁, v₂, ev₁, ev₂, rv⟩ := fundamental hG hx θ γ₁ γ₂ hγ
        obtain ⟨u₁, u₂, eu₁, eu₂, ru⟩ := fundamental hG hb θ _ _ (hγ.cons (E.of_value ev₂ rv))
        refine ⟨u₁, u₂, .app .lam ev₁ ?_, ?_, ru⟩
        · rw [Tm.subst_up_inst]; exact eu₁
        · rw [Tm.inst_subst]; exact eu₂
  | split =>
    intro Γ t ht
    cases ht with
    | split he hc =>
      cases he with
      | pair hx hy =>
        intro θ γ₁ γ₂ hγ
        obtain ⟨v₁, v₂, ev₁, ev₂, rv⟩ := fundamental hG hx θ γ₁ γ₂ hγ
        obtain ⟨w₁, w₂, ew₁, ew₂, rw⟩ := fundamental hG hy θ γ₁ γ₂ hγ
        obtain ⟨u₁, u₂, eu₁, eu₂, ru⟩ :=
          fundamental hG hc θ _ _ ((hγ.cons (E.of_value ev₂ rv)).cons (E.of_value ew₂ rw))
        refine ⟨u₁, u₂, .split (.pair ev₁ ew₁) ?_, ?_, ru⟩
        · rw [Tm.subst_up2_inst2]; exact eu₁
        · rw [Tm.inst2_subst]; exact eu₂
  | caseL =>
    intro Γ t ht
    cases ht with
    | case he hl _ =>
      cases he with
      | inl hx =>
        intro θ γ₁ γ₂ hγ
        obtain ⟨v₁, v₂, ev₁, ev₂, rv⟩ := fundamental hG hx θ γ₁ γ₂ hγ
        obtain ⟨u₁, u₂, eu₁, eu₂, ru⟩ := fundamental hG hl θ _ _ (hγ.cons (E.of_value ev₂ rv))
        refine ⟨u₁, u₂, .caseL (.inl ev₁) ?_, ?_, ru⟩
        · rw [Tm.subst_up_inst]; exact eu₁
        · rw [Tm.inst_subst]; exact eu₂
  | caseR =>
    intro Γ t ht
    cases ht with
    | case he _ hr =>
      cases he with
      | inr hx =>
        intro θ γ₁ γ₂ hγ
        obtain ⟨v₁, v₂, ev₁, ev₂, rv⟩ := fundamental hG hx θ γ₁ γ₂ hγ
        obtain ⟨u₁, u₂, eu₁, eu₂, ru⟩ := fundamental hG hr θ _ _ (hγ.cons (E.of_value ev₂ rv))
        refine ⟨u₁, u₂, .caseR (.inr ev₁) ?_, ?_, ru⟩
        · rw [Tm.subst_up_inst]; exact eu₁
        · rw [Tm.inst_subst]; exact eu₂
  | let_ =>
    intro Γ t ht
    cases ht with
    | let_ he hc =>
      intro θ γ₁ γ₂ hγ
      obtain ⟨v₁, v₂, ev₁, ev₂, rv⟩ := fundamental hG he θ γ₁ γ₂ hγ
      obtain ⟨u₁, u₂, eu₁, eu₂, ru⟩ := fundamental hG hc θ _ _ (hγ.cons (E.of_value ev₂ rv))
      refine ⟨u₁, u₂, .let_ ev₁ ?_, ?_, ru⟩
      · rw [Tm.subst_up_inst]; exact eu₁
      · rw [Tm.inst_subst]; exact eu₂
  | glob hg =>
    intro Γ t ht
    cases ht with
    | glob hσ =>
      rename_i σ θ'
      obtain ⟨hlen, rfl⟩ := Prog.body_of hg
      intro θ γ₁ γ₂ _
      obtain ⟨v₁, v₂, e₁, e₂, r⟩ := hG _ _ σ (fun n => (θ' n).subst θ) hσ
      rw [Ty.subst_subst]
      cases e₂ with
      | glob hg' eb =>
        rw [hg] at hg'; cases hg'
        exact ⟨v₁, v₂, e₁, by rw [(hP.body hlen).closed]; exact eb, r⟩
  | lam _ ih => intro Γ t ht; cases ht with | lam hb => exact compat_lam (ih hb)
  | appL _ ih =>
    intro Γ t ht; cases ht with | app hf hx => exact compat_app (ih hf) (fundamental hG hx)
  | appR _ ih =>
    intro Γ t ht; cases ht with | app hf hx => exact compat_app (fundamental hG hf) (ih hx)
  | pairL _ ih =>
    intro Γ t ht; cases ht with | pair hx hy => exact compat_pair (ih hx) (fundamental hG hy)
  | pairR _ ih =>
    intro Γ t ht; cases ht with | pair hx hy => exact compat_pair (fundamental hG hx) (ih hy)
  | splitE _ ih =>
    intro Γ t ht; cases ht with | split he hc => exact compat_split (ih he) (fundamental hG hc)
  | splitC _ ih =>
    intro Γ t ht; cases ht with | split he hc => exact compat_split (fundamental hG he) (ih hc)
  | inl _ ih => intro Γ t ht; cases ht with | inl hx => exact compat_inl (ih hx)
  | inr _ ih => intro Γ t ht; cases ht with | inr hx => exact compat_inr (ih hx)
  | caseE _ ih =>
    intro Γ t ht
    cases ht with
    | case he hl hr => exact compat_case (ih he) (fundamental hG hl) (fundamental hG hr)
  | caseL' _ ih =>
    intro Γ t ht
    cases ht with
    | case he hl hr => exact compat_case (fundamental hG he) (ih hl) (fundamental hG hr)
  | caseR' _ ih =>
    intro Γ t ht
    cases ht with
    | case he hl hr => exact compat_case (fundamental hG he) (fundamental hG hl) (ih hr)
  | letE _ ih =>
    intro Γ t ht; cases ht with | let_ he hc => exact compat_let (ih he) (fundamental hG hc)
  | letC _ ih =>
    intro Γ t ht; cases ht with | let_ he hc => exact compat_let (fundamental hG he) (ih hc)
  | recN =>
    intro Γ t ht
    cases ht with
    | rec_ _ hn _ =>
      intro θ γ₁ γ₂ hγ
      obtain ⟨v₁, v₂, ev₁, ev₂, rv⟩ := fundamental hG hn θ γ₁ γ₂ hγ
      exact ⟨v₁, v₂, .recN .nil ev₁, ev₂, rv⟩
  | recC =>
    intro Γ t ht
    cases ht with
    | rec_ hl hn hf =>
      cases hl with
      | cons hx hy =>
        intro θ γ₁ γ₂ hγ
        obtain ⟨v₁, _, ev₁, _, rv⟩ := fundamental hG hx θ γ₁ γ₂ hγ
        obtain ⟨w₁, _, ew₁, _, rw⟩ := fundamental hG hy θ γ₁ γ₂ hγ
        -- the function is applied to the values of the head and the tail
        have hhead := E.of_value ev₁ (rv.trans rv.symm)
        have htail := E.of_value ew₁ (rw.trans rw.symm)
        have hlist := rw.trans rw.symm
        simp only [Ty.subst, R] at hlist
        have hrest := E.rec_ (fundamental hG hn θ γ₁ γ₁ hγ.left) (fundamental hG hf θ γ₁ γ₁ hγ.left)
          hlist
        have whole :=
          (((fundamental hG hf θ γ₁ γ₁ hγ.left).app hhead).app htail).app (hrest.rec_of ew₁)
        have step := (((fundamental hG hf θ γ₁ γ₂ hγ).app (fundamental hG hx θ γ₁ γ₂ hγ)).app
          (fundamental hG hy θ γ₁ γ₂ hγ)).app (fundamental hG (.rec_ hy hn hf) θ γ₁ γ₂ hγ)
        obtain ⟨u₁, u₂, eu₁, eu₂, ru⟩ := whole.trans step
        exact ⟨u₁, u₂, .recC (.cons ev₁ ew₁) eu₁, eu₂, ru⟩
  | consL _ ih =>
    intro Γ t ht; cases ht with | cons hx hy => exact compat_cons (ih hx) (fundamental hG hy)
  | consR _ ih =>
    intro Γ t ht; cases ht with | cons hx hy => exact compat_cons (fundamental hG hx) (ih hy)
  | recL _ ih =>
    intro Γ t ht
    cases ht with
    | rec_ hl hn hf => exact compat_rec (ih hl) (fundamental hG hn) (fundamental hG hf)
  | recN' _ ih =>
    intro Γ t ht
    cases ht with
    | rec_ hl hn hf => exact compat_rec (fundamental hG hl) (ih hn) (fundamental hG hf)
  | recF _ ih =>
    intro Γ t ht
    cases ht with
    | rec_ hl hn hf => exact compat_rec (fundamental hG hl) (fundamental hG hn) (ih hf)

end Flick.PT
