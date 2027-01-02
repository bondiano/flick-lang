import Formal.Revision.Matches

/-!
# Matched programs compute values alike

`Run.alike`: where the definitions of two programs match pair by pair, a run of the one has a run
of the other beside it, for the same code at values alike.

A definition may reach itself, directly or through others. It is then compared with the pairs it
reaches taken as matched, itself among them. That is no circle: a run is finite, and each call in
it is a shorter run.
-/

namespace Flick.Contract

variable {P Q : Program} {S : Def → Prop} {R : Name → Prop} {A : Name → List Val → Prop}

/-- The environment of the arm that a pattern took. -/
theorem extend_alike {env env' bs cs : ValEnv} {xs ys : List Name}
    (h : AlikeAll P Q S R (env.map (·.2)) (env'.map (·.2))) (hb : bs.map (·.1) = xs)
    (hc : cs.map (·.1) = ys) (hbs : AlikeAll P Q S R (bs.map (·.2)) (cs.map (·.2))) :
    (extend bs env).map (·.1) = xs.reverse ++ env.map (·.1) ∧
      (extend cs env').map (·.1) = ys.reverse ++ env'.map (·.1) ∧
      AlikeAll P Q S R ((extend bs env).map (·.2)) ((extend cs env').map (·.2)) := by
  refine ⟨by simp [extend, ← hb], by simp [extend, ← hc], ?_⟩
  simpa [extend] using hbs.reverse.append h

/-- **Matched programs compute values alike.** A run of `P` that calls each function inside `A`
has a run of `Q` beside it, for the same code at values alike. -/
theorem Run.alike (hm : Matches P Q S R A) {j j' : Job} {v : Val} (h : Within A P j v)
    (hj : Alike.Job P Q S R j j') : ∃ w, Run Q j' w ∧ Alike P Q S R v w := by
  induction h generalizing j' with
  | var hx =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.var.injEq] at hc
    obtain ⟨w, hw, h⟩ := he.lookup hc hx
    exact ⟨w, .var hw, h⟩
  | int =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.int.injEq] at hc
    exact ⟨_, .int, hc ▸ .int⟩
  | bool =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.bool.injEq] at hc
    exact ⟨_, .bool, hc ▸ .bool⟩
  | unit =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq] at hc
    exact ⟨_, .unit, .unit⟩
  | con =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.con.injEq] at hc
    exact ⟨_, .con, hc ▸ .con .nil⟩
  | lam =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.lam.injEq] at hc
    exact ⟨_, .lam, .code rfl rfl (by simpa using hc) hs he⟩
  | add _ _ hr ih₁ ih₂ =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.add.injEq] at hc
    simp only [Term.refs, List.mem_append] at hs
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term _ _ hc.1 (fun d hd => hs d (.inl hd)) he)
    obtain ⟨_, h₂, h₂'⟩ := ih₂ (.term _ _ hc.2 (fun d hd => hs d (.inr hd)) he)
    obtain rfl := h₁'.eq _ (.inl rfl)
    obtain rfl := h₂'.eq _ (.inl rfl)
    exact ⟨_, .add h₁ h₂ hr, .int⟩
  | sub _ _ hr ih₁ ih₂ =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.sub.injEq] at hc
    simp only [Term.refs, List.mem_append] at hs
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term _ _ hc.1 (fun d hd => hs d (.inl hd)) he)
    obtain ⟨_, h₂, h₂'⟩ := ih₂ (.term _ _ hc.2 (fun d hd => hs d (.inr hd)) he)
    obtain rfl := h₁'.eq _ (.inl rfl)
    obtain rfl := h₂'.eq _ (.inl rfl)
    exact ⟨_, .sub h₁ h₂ hr, .int⟩
  | neg _ hr ih =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.neg.injEq] at hc
    obtain ⟨_, h, h'⟩ := ih (.term _ _ hc hs he)
    obtain rfl := h'.eq _ (.inl rfl)
    exact ⟨_, .neg h hr, .int⟩
  | cmp _ _ ih₁ ih₂ =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.cmp.injEq] at hc
    obtain ⟨rfl, hc₁, hc₂⟩ := hc
    simp only [Term.refs, List.mem_append] at hs
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term _ _ hc₁ (fun d hd => hs d (.inl hd)) he)
    obtain ⟨_, h₂, h₂'⟩ := ih₂ (.term _ _ hc₂ (fun d hd => hs d (.inr hd)) he)
    obtain rfl := h₁'.eq _ (.inl rfl)
    obtain rfl := h₂'.eq _ (.inl rfl)
    exact ⟨_, .cmp h₁ h₂, .bool⟩
  | boolEq _ _ ih₁ ih₂ =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.boolEq.injEq] at hc
    obtain ⟨rfl, hc₁, hc₂⟩ := hc
    simp only [Term.refs, List.mem_append] at hs
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term _ _ hc₁ (fun d hd => hs d (.inl hd)) he)
    obtain ⟨_, h₂, h₂'⟩ := ih₂ (.term _ _ hc₂ (fun d hd => hs d (.inr hd)) he)
    obtain rfl := h₁'.eq _ (.inl rfl)
    obtain rfl := h₂'.eq _ (.inl rfl)
    exact ⟨_, .boolEq h₁ h₂, .bool⟩
  | tagEq _ _ ih₁ ih₂ =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.tagEq.injEq] at hc
    obtain ⟨rfl, hc₁, hc₂⟩ := hc
    simp only [Term.refs, List.mem_append] at hs
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term _ _ hc₁ (fun d hd => hs d (.inl hd)) he)
    obtain ⟨_, h₂, h₂'⟩ := ih₂ (.term _ _ hc₂ (fun d hd => hs d (.inr hd)) he)
    obtain ⟨_, rfl, -⟩ := h₁'.con_left
    obtain ⟨_, rfl, -⟩ := h₂'.con_left
    exact ⟨_, .tagEq h₁ h₂, .bool⟩
  | not _ ih =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.not.injEq] at hc
    obtain ⟨_, h, h'⟩ := ih (.term _ _ hc hs he)
    obtain rfl := h'.eq _ (.inl rfl)
    exact ⟨_, .not h, .bool⟩
  | and _ ih =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.and.injEq] at hc
    next s' t' =>
    obtain ⟨w, h, h'⟩ := ih (.term _ (.ite s' t' (.bool false)) (by simp [Term.canon, hc])
      (by simpa [Term.refs] using hs) he)
    exact ⟨w, .and h, h'⟩
  | or _ ih =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.or.injEq] at hc
    next s' t' =>
    obtain ⟨w, h, h'⟩ := ih (.term _ (.ite s' (.bool true) t') (by simp [Term.canon, hc])
      (by simpa [Term.refs] using hs) he)
    exact ⟨w, .or h, h'⟩
  | @ite _ _ b _ _ _ _ _ _ ih₁ ih₂ =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.ite.injEq] at hc
    next c' t' e' =>
    simp only [Term.refs, List.mem_append] at hs
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term _ _ hc.1 (fun d hd => hs d (.inl (.inl hd))) he)
    obtain rfl := h₁'.eq _ (.inl rfl)
    obtain ⟨w, h₂, h₂'⟩ := ih₂ (.term _ (if b then t' else e') (by cases b <;> simp [hc])
      (fun d hd => by cases b <;> simp_all) he)
    exact ⟨w, .ite h₁ h₂, h₂'⟩
  | bind _ _ ih₁ ih₂ =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.bind.injEq] at hc
    simp only [Term.refs, List.mem_append] at hs
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term _ _ hc.2.1 (fun d hd => hs d (.inl hd)) he)
    obtain ⟨w, h₂, h₂'⟩ := ih₂ (.term (env' := (_, _) :: _) _ _ (by simpa using hc.2.2)
      (fun d hd => hs d (.inr hd)) (by simpa using .cons h₁' he))
    exact ⟨w, .bind h₁ h₂, h₂'⟩
  | case _ _ ih₁ ih₂ =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.case.injEq] at hc
    simp only [Term.refs, List.mem_append] at hs
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term _ _ hc.1 (fun d hd => hs d (.inl hd)) he)
    obtain ⟨w, h₂, h₂'⟩ := ih₂ (.arms h₁' hc.2 (fun d hd => hs d (.inr hd)) he)
    exact ⟨w, .case h₁ h₂, h₂'⟩
  | app _ _ _ ih₁ ih₂ ih₃ =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.app.injEq] at hc
    obtain ⟨hc₁, hc₂, rfl⟩ := hc
    simp only [Term.refs, List.mem_append] at hs
    obtain ⟨_, h₁, h₁'⟩ := ih₁ (.term _ _ hc₁ (fun d hd => hs d (.inl hd)) he)
    obtain ⟨_, h₂, h₂'⟩ := ih₂ (.term _ _ hc₂ (fun d hd => hs d (.inr hd)) he)
    obtain ⟨w, h₃, h₃'⟩ := ih₃ (.apply h₁' h₂')
    exact ⟨w, .app h₁ h₂ h₃, h₃'⟩
  | @fn f g _ _ hg hne =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.ref.injEq] at hc
    subst hc
    by_cases hR : R f
    · obtain ⟨g₁, g', hg₁, hg', hlen, -⟩ := hm.results f hR
      obtain rfl := Option.some.inj (hg.symm.trans hg₁)
      exact ⟨_, .fn hg' fun h => hne (List.length_eq_zero_iff.mp (by simp [← hlen, h])),
        .fn hR .nil⟩
    · obtain ⟨hr, u, hu, hc⟩ := hm.code (.value f) (hs _ (by simp [Term.refs]))
        (by simpa using hR) _ (by simp only [Program.code?, hg]; rfl)
      rcases hp : g.params with _ | ⟨p, ps⟩
      · exact absurd hp hne
      · simp only [hp, lams, List.map_cons, List.foldr_cons, Term.refs] at hc hr
        cases u <;> simp only [Term.canon, reduceCtorEq, Term.lam.injEq] at hc
        obtain ⟨w, hw, hseen⟩ := Run.ref_seen hu .lam
        exact ⟨w, hw, .seen (.code (by simp only [Val.view, hg, hp]; rfl) rfl
          (by simpa [bindAll, lams] using hc) hr .nil) hseen⟩
  | @const f g _ _ _ hg hnil hA hrun ih =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.ref.injEq] at hc
    subst hc
    by_cases hR : R f
    · obtain ⟨g₁, g', hg₁, hg', hlen, hres⟩ := hm.results f hR
      obtain rfl := Option.some.inj (hg.symm.trans hg₁)
      obtain ⟨w, hw, h⟩ := hres [] [] _ .nil hA (by simpa [hnil, bindAll] using hrun.run)
      have hnil' : g'.params = [] := List.length_eq_zero_iff.mp (by simp [hlen, hnil])
      exact ⟨w, .const hg' hnil' (by simpa [hnil', bindAll] using hw), h⟩
    · obtain ⟨hr, u, hu, hc⟩ := hm.code (.value f) (hs _ (by simp [Term.refs]))
        (by simpa using hR) g.body (by simp [Program.code?, hg, hnil, lams])
      obtain ⟨w, hw, h⟩ := ih (.term (env' := []) _ _ hc hr .nil)
      obtain ⟨w', hw', hseen⟩ := Run.ref_seen hu hw
      exact ⟨w', hw', h.seen hseen⟩
  | @value f _ _ _ _ hf hd hrun ih =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.ref.injEq] at hc
    subst hc
    have hR : ¬ R f := fun h => by obtain ⟨_, _, hg, -⟩ := hm.results f h; simp [hf] at hg
    obtain ⟨hr, u, hu, hc⟩ := hm.code (.value f) (hs _ (by simp [Term.refs]))
      (by simpa using hR) _ (by simpa only [Program.code?, hf] using hd)
    obtain ⟨w, hw, h⟩ := ih (.term (env' := []) _ _ hc hr .nil)
    obtain ⟨w', hw', hseen⟩ := Run.ref_seen hu hw
    exact ⟨w', hw', h.seen hseen⟩
  | @method f _ _ _ _ hd hrun ih =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.ref.injEq] at hc
    subst hc
    obtain ⟨hr, u, hu, hc⟩ := hm.code (.method f) (hs _ (by simp [Term.refs])) (by simp) _ hd
    obtain ⟨w, hw, h⟩ := ih (.term (env' := []) _ _ hc hr .nil)
    exact ⟨w, .method hu hw, h⟩
  | @operator f _ _ _ _ hd hrun ih =>
    cases hj with | term _ u hc hs he =>
    cases u <;> simp only [Term.canon, reduceCtorEq, Term.ref.injEq] at hc
    subst hc
    obtain ⟨hr, u, hu, hc⟩ := hm.code (.operator f) (hs _ (by simp [Term.refs])) (by simp) _ hd
    obtain ⟨w, hw, h⟩ := ih (.term (env' := []) _ _ hc hr .nil)
    exact ⟨w, .operator hu hw, h⟩
  | beta _ ih =>
    cases hj with | apply hf hu =>
    cases hf with | code hv hw hc hr he =>
    simp only [Val.view, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
    obtain ⟨r, h, h'⟩ := ih (.term (env' := (_, _) :: _) _ _ (by simpa using hc) hr
      (by simpa using .cons hu he))
    obtain ⟨r', h, hseen⟩ := Run.apply_seen hw h
    exact ⟨r', h, h'.seen hseen⟩
  | fill hlen =>
    cases hj with | apply hf hu =>
    obtain ⟨ws, rfl, hs⟩ := hf.con_left
    exact ⟨_, .fill (hs.length ▸ hlen), .con (hs.snoc hu)⟩
  | @more f g u vs hg hlen =>
    cases hj with | @apply _ _ _ u' hf hu =>
    cases hf with
    | fn hR hs =>
      obtain ⟨g₁, g', hg₁, hg', hlen', -⟩ := hm.results f hR
      obtain rfl := Option.some.inj (hg.symm.trans hg₁)
      exact ⟨_, .more hg' (by rw [hlen', ← hs.length]; exact hlen), .fn hR (hs.snoc hu)⟩
    | @code _ x' _ y' c' _ _ _ env' hv hw hc hr he =>
      obtain ⟨x, rest, hd, heq⟩ := Val.view_fn hg hv
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      have hl := congrArg List.length hd
      cases rest with
      | nil => simp at hl; omega
      | cons y rest =>
        simp only [lams, List.foldr_cons, Term.refs] at hc hr
        cases c' <;> simp only [Term.canon, reduceCtorEq, Term.lam.injEq] at hc
        obtain ⟨r', h, hseen⟩ := Run.apply_seen (u := u') hw .lam
        have hv : (Val.fn f (vs ++ [u])).view P =
            some (.wraps, (x', u) :: bindAll (g.params.map (·.1)) vs [], y, lams rest g.body) := by
          simp only [Val.view, hg, drop_snoc hd, bindAll_snoc hd]
        exact ⟨r', h, .seen
          (.code hv rfl (by simpa [lams] using hc) hr (by simpa using .cons hu he)) hseen⟩
  | @call f g u _ vs hg hlen hA hrun ih =>
    cases hj with | @apply _ _ _ u' hf hu =>
    cases hf with
    | fn hR hs =>
      obtain ⟨g₁, g', hg₁, hg', hlen', hres⟩ := hm.results f hR
      obtain rfl := Option.some.inj (hg.symm.trans hg₁)
      obtain ⟨w, hw, h⟩ := hres _ _ _ (hs.snoc hu) hA hrun.run
      exact ⟨w, .call hg' (by rw [hlen', ← hs.length]; exact hlen) hw, h⟩
    | @code _ x' _ y' c' _ _ _ env' hv hw hc hr he =>
      obtain ⟨x, rest, hd, heq⟩ := Val.view_fn hg hv
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      have hl := congrArg List.length hd
      cases rest with
      | cons y rest => simp at hl; omega
      | nil =>
        obtain ⟨r, h, h'⟩ := ih (.term (env' := (y', u') :: env') _ c'
          (by rw [bindAll_snoc hd]; simpa [lams] using hc) hr
          (by rw [bindAll_snoc hd]; simpa using .cons hu he))
        obtain ⟨r', h, hseen⟩ := Run.apply_seen hw h
        exact ⟨r', h, h'.seen hseen⟩
  | @hit _ t _ v p env bs rest hp _ ih =>
    cases hj with | @arms _ w _ _ env' _ us hv hc hs he =>
    rcases us with _ | ⟨⟨q, u⟩, us⟩
    · simp [Term.canonArms] at hc
    · simp only [Term.canonArms, List.cons.injEq, Prod.mk.injEq] at hc
      simp only [Term.refsArms, List.mem_append] at hs
      have hm := Pat.run_alike p hc.1.1 hv
      rw [hp] at hm
      generalize hq : q.run w = o at hm
      cases hm with | hit hb hc' hbs =>
      obtain ⟨h₁, h₂, h₃⟩ := extend_alike he hb hc' hbs
      obtain ⟨r, h, h'⟩ := ih (.term _ _ (by rw [h₁, h₂]; exact hc.1.2)
        (fun d hd => hs d (.inl hd)) h₃)
      exact ⟨r, .hit hq h, h'⟩
  | @miss _ v _ p t env rest hp _ ih =>
    cases hj with | @arms _ w _ _ env' _ us hv hc hs he =>
    rcases us with _ | ⟨⟨q, u⟩, us⟩
    · simp [Term.canonArms] at hc
    · simp only [Term.canonArms, List.cons.injEq, Prod.mk.injEq] at hc
      simp only [Term.refsArms, List.mem_append] at hs
      have hm := Pat.run_alike p hc.1.1 hv
      rw [hp] at hm
      generalize hq : q.run w = o at hm
      cases hm with | miss =>
      obtain ⟨r, h, h'⟩ := ih (.arms hv hc.2 (fun d hd => hs d (.inr hd)) he)
      exact ⟨r, .miss hq h, h'⟩

/-! ## Calls -/

/-- `v` is what the function value `f` gives at the arguments, one after another. -/
def Applied (P : Program) (f : Val) : List Val → Val → Prop
  | [], v => v = f
  | u :: us, v => ∃ g, Run P (.apply f u) g ∧ Applied P g us v

/-- `v` is the value of a call of the definition `d` at the arguments. -/
def Returns (P : Program) (d : Def) (vals : List Val) (v : Val) : Prop :=
  ∃ f, Run P (.term .wraps [] (.ref d)) f ∧ Applied P f vals v

theorem Applied.alike (hm : Matches P Q S R fun _ _ => True) : {vals ws : List Val} →
    {f f' v : Val} → AlikeAll P Q S R vals ws → Alike P Q S R f f' → Applied P f vals v →
    ∃ w, Applied Q f' ws w ∧ Alike P Q S R v w
  | [], _, _, f', _, .nil, hf, h => ⟨f', rfl, h ▸ hf⟩
  | u :: us, _, _, _, _, .cons hu hs, hf, ⟨g, hg, h⟩ => by
    obtain ⟨g', hg', halike⟩ := Run.alike hm (Within.all.mpr hg) (.apply hf hu)
    obtain ⟨w, hw, h'⟩ := Applied.alike hm hs halike h
    exact ⟨w, ⟨g', hg', hw⟩, h'⟩

theorem Returns.alike (hm : Matches P Q S R fun _ _ => True) {d : Def} (hd : S d)
    {vals ws : List Val} {v : Val} (hs : AlikeAll P Q S R vals ws) (h : Returns P d vals v) :
    ∃ w, Returns Q d ws w ∧ Alike P Q S R v w := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨f', hf', halike⟩ := Run.alike hm (Within.all.mpr hf)
    (.term (env' := []) _ (.ref d) rfl (by simpa [Term.refs] using hd) .nil)
  obtain ⟨w, hw, h'⟩ := Applied.alike hm hs halike h
  exact ⟨w, ⟨f', hf', hw⟩, h'⟩

end Flick.Contract
