import Formal.TypeIndex.Induction.Rule
import Formal.TypeIndex.Induction.SubstStep

/-!
# Soundness of the induction pilot

`replay_sound`: evidence that replays to `.proved` for a goal proves the goal at
every instance of its parameters by naturals, lists and terms. The conclusion is
declarative conversion (`Conv`) of the instances, so it says nothing that the
index calculus does not: induction adds no equation between open terms.
-/

namespace Flick.TypeIndex

/-- The values of a domain. The elements of a list are any terms. -/
inductive Value : Dom → Term → Prop where
  | zero : Value .nat (.ctor .zero [])
  | succ {n} : Value .nat n → Value .nat (.ctor .succ [n])
  | nil {k} : Value (.list k) (.ctor (.nil k) [])
  | cons {k x xs} : Value (.list k) xs → Value (.list k) (.ctor (.cons k) [x, xs])
  | any (t) : Value .any t

theorem Value.ofNat : ∀ n : Nat, Value .nat (ofNat n)
  | 0 => .zero
  | n + 1 => .succ (Value.ofNat n)

theorem Value.ofList (k : IndexKind) : ∀ xs : List Term, Value (.list k) (ofList k xs)
  | [] => .nil
  | _ :: xs => .cons (Value.ofList k xs)

/-- Whether `σ` gives each parameter a value of its domain. -/
def Instance (ctx : List Dom) (σ : Nat → Term) : Prop :=
  ∀ i d, ctx[i]? = some d → Value d (σ i)

/-- The meaning of a statement. -/
def Statement.Holds (E : Env) (s : Statement) : Prop :=
  ∀ σ, Instance s.params σ → Conv E (s.left.subst σ) (s.right.subst σ)

def HypHolds (E : Env) (σ : Nat → Term) : Option Hyp → Prop
  | none => True
  | some h => Conv E (h.left.subst σ) (h.right.subst σ)

/-- `σ` with `x := t`. -/
def upd (σ : Nat → Term) (x : Nat) (t : Term) (i : Nat) : Term :=
  if i = x then t else σ i

private theorem subst_single (σ : Nat → Term) (x : Nat) (v t : Term) :
    (t.subst (single x v)).subst σ = t.subst (upd σ x (v.subst σ)) := by
  rw [Term.subst_comp]
  congr 1
  funext i
  simp only [single, upd]
  split <;> rfl

theorem Instance.upd {ctx : List Dom} {σ : Nat → Term} (h : Instance ctx σ) {x : Nat} {t : Term}
    (ht : ∀ d, ctx[x]? = some d → Value d t) : Instance ctx (upd σ x t) := by
  intro i d hi
  simp only [TypeIndex.upd]
  split
  · rename_i hx; subst hx; exact ht d hi
  · exact h i d hi

/-- A normal form that `isValue` accepts is a value at every instance. -/
theorem isValue_sound {ctx : List Dom} {σ : Nat → Term} (hσ : Instance ctx σ)
    (d : Dom) (t : Term) : isValue ctx d t = true → Value d (t.subst σ) := by
  fun_induction isValue ctx d t <;> intro h
  case case1 d i =>
    cases d with
    | any => exact .any _
    | nat | list _ => exact hσ i _ (by simpa using h)
  case case2 d =>
    cases d with
    | any => exact .any _
    | nat => exact .zero
    | list _ => cases h
  case case3 d n ih =>
    cases d with
    | any => exact .any _
    | nat => exact .succ (ih (by simpa using h))
    | list _ => simp at h
  case case4 d k =>
    cases d with
    | any => exact .any _
    | nat => cases h
    | list l =>
      have : l = k := by simpa using h
      exact this ▸ .nil
  case case5 d k x t ih =>
    cases d with
    | any => exact .any _
    | nat => simp at h
    | list l =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Dom.list.injEq, reduceCtorEq,
        false_or] at h
      obtain ⟨rfl, ht⟩ := h
      exact .cons (ih ht)
  case case6 => exact (beq_iff_eq.mp h) ▸ .any _

section
variable {K : Known}

private theorem defs_conv (hEqs : checkCertEqs K.env K.equations = true) {t nf : Term}
    {tr : List TraceStep} (h : normTraced K.defs K.fuel t = .ok nf tr) : Conv K.env t nf := by
  simp only [checkCertEqs, Bool.and_eq_true] at hEqs
  exact Conv.liftEnv (E₁ := K.defs) (E₂ := K.env) rfl (certEnv_lookupEq_sound hEqs.2)
    (normTraced_conv h)

/-- The arguments of a lemma convert to values of its parameters. -/
private theorem argValues_sound (hEqs : checkCertEqs K.env K.equations = true) {ctx : List Dom} :
    ∀ {ds : List Dom} {ts nfs : List Term},
      argValues K.defs K.fuel ctx ds ts = (.proved, nfs) →
      ds.length = nfs.length ∧ ts.length = nfs.length ∧
        ∀ (i : Nat) (t nf : Term), ts[i]? = some t → nfs[i]? = some nf →
          Conv K.env t nf ∧ ∀ d, ds[i]? = some d → isValue ctx d nf = true := by
  intro ds
  induction ds with
  | nil =>
    intro ts nfs h
    cases ts <;> simp [argValues] at h
    subst h
    simp
  | cons d ds ih =>
    intro ts nfs h
    cases ts with
    | nil => simp [argValues] at h
    | cons t ts =>
      simp only [argValues] at h
      split at h <;> try cases h
      rename_i nf tr hnf
      split at h <;> try cases h
      rename_i hv
      split at h
      · rename_i nfs' hrest
        cases h
        obtain ⟨h1, h2, h3⟩ := ih hrest
        refine ⟨by simp [h1], by simp [h2], ?_⟩
        intro i u w hu hw
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hu hw
          subst hu hw
          exact ⟨defs_conv hEqs hnf, fun d' hd => by
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
            exact hd ▸ hv⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at hu hw ⊢
          exact h3 i u w hu hw
      · rename_i hstop
        exact (hstop _ h).elim

private theorem envSubst_subst (σ : Nat → Term) (args : List Term) (i : Nat) :
    (envSubst args i).subst σ =
      match args[i]? with
      | some t => t.subst σ
      | none => σ (i - args.length) := by
  simp only [envSubst]
  cases args[i]? <;> rfl

/-- What a branch of an elimination assigns: the recursive field takes the slot
of the parameter, the head of a list the new one. -/
private theorem ind_sound {ctx : List Dom} {x : Nat} {d : Dom} {l r : Term}
    (hl : l.scoped ctx.length = true) (hr : r.scoped ctx.length = true)
    (hx : ctx[x]? = some d)
    (hBranches : ∀ c ∈ d.cases x ctx.length, ∀ σ, Instance (ctx ++ c.added) σ →
      HypHolds K.env σ (if c.recursive then some ⟨x, l, r⟩ else none) →
      Conv K.env ((l.subst (single x c.value)).subst σ) ((r.subst (single x c.value)).subst σ))
    (hd : d ≠ .any) :
    ∀ {v : Term}, Value d v → ∀ {σ}, Instance ctx σ →
      Conv K.env (l.subst (upd σ x v)) (r.subst (upd σ x v)) := by
  intro v hv
  have hxlt : x < ctx.length := (List.getElem?_eq_some_iff.mp hx).1
  induction hv with
  | any => exact (hd rfl).elim
  | zero =>
    intro σ hσ
    have h := hBranches ⟨.zero, .ctor .zero [], [], false⟩ (by simp [Dom.cases]) σ
      (by simpa using hσ) trivial
    simpa [subst_single, Term.subst, substList] using h
  | @succ n hn ih =>
    intro σ hσ
    have hσ' : Instance ctx (upd σ x n) :=
      hσ.upd fun d hd => by rw [hx] at hd; cases hd; exact hn
    have h := hBranches ⟨.succ, .ctor .succ [.var x], [], true⟩ (by simp [Dom.cases]) (upd σ x n)
      (by simpa using hσ') (ih hx hBranches hd hσ)
    simp only [subst_single, Term.subst, substList] at h
    have hupd : ∀ t, upd (upd σ x n) x t = upd σ x t := by
      intro t; funext i; simp only [upd]; split <;> rfl
    simpa [hupd, upd] using h
  | @nil k =>
    intro σ hσ
    have h := hBranches ⟨.nil, .ctor (.nil k) [], [], false⟩ (by simp [Dom.cases]) σ
      (by simpa using hσ) trivial
    simpa [subst_single, Term.subst, substList] using h
  | @cons k y ys hys ih =>
    intro σ hσ
    let τ := upd (upd σ x ys) ctx.length y
    have hbase : Instance ctx (upd σ x ys) :=
      hσ.upd fun d hd => by rw [hx] at hd; cases hd; exact hys
    have hτ : Instance (ctx ++ [.any]) τ := by
      intro i d hi
      by_cases hlt : i < ctx.length
      · rw [List.getElem?_append_left hlt] at hi
        have : i ≠ ctx.length := by omega
        simpa [τ, upd, this] using hbase i d hi
      · rw [List.getElem?_append_right (by omega)] at hi
        have h0 : i - ctx.length = 0 := by
          by_cases h0 : i - ctx.length = 0
          · exact h0
          · rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
        rw [h0] at hi
        cases hi
        exact .any _
    have below : ∀ t : Term, t.scoped ctx.length = true → t.subst τ = t.subst (upd σ x ys) :=
      fun t ht => Term.subst_ext (fun i hi => by
        have : i ≠ ctx.length := by omega
        simp [τ, upd, this]) t ht
    have h := hBranches ⟨.cons, .ctor (.cons k) [.var ctx.length, .var x], [.any], true⟩
      (by simp [Dom.cases]) τ hτ (by
        show Conv K.env (l.subst τ) (r.subst τ)
        rw [below l hl, below r hr]
        exact ih hx hBranches hd hσ)
    simp only [subst_single, Term.subst, substList] at h
    have hval : Term.ctor (.cons k) [τ ctx.length, τ x] = .ctor (.cons k) [y, ys] := by
      have : x ≠ ctx.length := by omega
      simp [τ, upd, this]
    rw [hval] at h
    have goal : ∀ t : Term, t.scoped ctx.length = true →
        t.subst (upd τ x (.ctor (.cons k) [y, ys])) =
          t.subst (upd σ x (.ctor (.cons k) [y, ys])) :=
      fun t ht => Term.subst_ext (fun i hi => by
        have : i ≠ ctx.length := by omega
        simp only [τ, upd, this, ↓reduceIte]
        split <;> rfl) t ht
    rwa [goal l hl, goal r hr] at h

mutual
  /-- **A checked proof holds at every instance of its parameters.** -/
  theorem checkProof_sound (hE : K.env.Closed)
      (hEqs : checkCertEqs K.env K.equations = true)
      (hLemmas : ∀ s ∈ K.lemmas, s.Holds K.env) :
      ∀ (p : Proof) {ctx : List Dom} {hyp : Option Hyp} {l r : Term},
        checkProof K ctx hyp l r p = .proved →
        ∀ σ, Instance ctx σ → HypHolds K.env σ hyp → Conv K.env (l.subst σ) (r.subst σ)
    | .conv trL trR, ctx, hyp, l, r, h, σ, _, _ => (checkConv_conv h).subst hE σ
    | .symm p, ctx, hyp, l, r, h, σ, hσ, hh =>
      .symm (checkProof_sound hE hEqs hLemmas p (by simpa [checkProof] using h) σ hσ hh)
    | .trans mid p q, ctx, hyp, l, r, h, σ, hσ, hh => by
      simp only [checkProof] at h
      split at h
      · rename_i hp
        exact .trans (checkProof_sound hE hEqs hLemmas p hp σ hσ hh)
          (checkProof_sound hE hEqs hLemmas q h σ hσ hh)
      · rename_i hstop; exact (hstop h).elim
    | .cong context a b p, ctx, hyp, l, r, h, σ, hσ, hh => by
      simp only [checkProof] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, termEq_iff] at hc
        rw [hc.1, hc.2]
        have hab := checkProof_sound hE hEqs hLemmas p h σ hσ hh
        simp only [substOne]
        rw [Term.subst_comp, Term.subst_comp]
        refine Conv.subst_conv hE (fun i => ?_) context
        rw [envSubst_subst, envSubst_subst]
        cases i with
        | zero => exact hab
        | succ i => exact .refl _
      · cases h
    | .hyp index, ctx, hyp, l, r, h, σ, _, hh => by
      simp only [checkProof] at h
      split at h
      · split at h
        · rename_i hc
          simp only [Bool.and_eq_true, termEq_iff] at hc
          rw [hc.1.2, hc.2]
          exact hh
        · cases h
      · cases h
    | .use i args, ctx, hyp, l, r, h, σ, hσ, _ => by
      simp only [checkProof] at h
      split at h
      · rename_i s hs
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, termEq_iff] at hc
          rw [hc.1, hc.2]
          obtain ⟨nfs, hargs⟩ : ∃ nfs, argValues K.defs K.fuel ctx s.params args =
              (.proved, nfs) := ⟨_, Prod.ext h rfl⟩
          obtain ⟨hlen, hlen', hall⟩ := argValues_sound hEqs hargs
          have hholds := hLemmas s (List.mem_of_getElem? hs)
          have hconv : ∀ t : Term, Conv K.env ((t.subst (envSubst args)).subst σ)
              ((t.subst (envSubst nfs)).subst σ) := by
            intro t
            rw [Term.subst_comp, Term.subst_comp]
            refine Conv.subst_conv hE (fun j => ?_) t
            rw [envSubst_subst, envSubst_subst]
            by_cases hj : j < nfs.length
            · rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (hlen' ▸ hj)]
              exact (hall j _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)).1.subst hE σ
            · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega), hlen']
              exact .refl _
          have hinst : Instance s.params fun j => (envSubst nfs j).subst σ := by
            intro j d hd
            have hj : j < nfs.length := hlen ▸ (List.getElem?_eq_some_iff.mp hd).1
            show Value d ((envSubst nfs j).subst σ)
            rw [envSubst_subst, List.getElem?_eq_getElem hj]
            exact isValue_sound hσ d _
              ((hall j _ _ (List.getElem?_eq_getElem (hlen' ▸ hj)) (List.getElem?_eq_getElem hj)).2 d hd)
          have hlemma := hholds _ hinst
          rw [← Term.subst_comp, ← Term.subst_comp] at hlemma
          exact .trans (hconv _) (.trans hlemma (.symm (hconv _)))
        · cases h
      · cases h
    | .ind x branches, ctx, hyp, l, r, h, σ, hσ, _ => by
      simp only [checkProof] at h
      split at h
      · rename_i d hx
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
          have hv := hσ x d hx
          have := ind_sound (K := K) hc.1.2 hc.2 hx
            (checkBranches_sound hE hEqs hLemmas branches h) hc.1.1 hv hσ
          have hself : upd σ x (σ x) = σ := by
            funext i; simp only [upd]; split
            · rename_i hi; rw [hi]
            · rfl
          rwa [hself] at this
        · cases h
      · cases h

  theorem checkBranches_sound (hE : K.env.Closed)
      (hEqs : checkCertEqs K.env K.equations = true)
      (hLemmas : ∀ s ∈ K.lemmas, s.Holds K.env) :
      ∀ (bs : Branches) {ctx : List Dom} {x : Nat} {l r : Term} {cs : List Case},
        checkBranches K ctx x l r cs bs = .proved →
        ∀ c ∈ cs, ∀ σ, Instance (ctx ++ c.added) σ →
          HypHolds K.env σ (if c.recursive then some ⟨x, l, r⟩ else none) →
          Conv K.env ((l.subst (single x c.value)).subst σ) ((r.subst (single x c.value)).subst σ)
    | .nil, _, _, _, _, [], _, _, hc, _, _, _ => by cases hc
    | .nil, _, _, _, _, _ :: _, h, _, _, _, _, _ => by simp [checkBranches] at h
    | .cons _ _ _, _, _, _, _, [], h, _, _, _, _, _ => by simp [checkBranches] at h
    | .cons tag p rest, ctx, x, l, r, c :: cs, h, c', hc', σ, hσ, hh => by
      simp only [checkBranches] at h
      split at h
      · split at h
        · rename_i hp
          rcases List.mem_cons.mp hc' with rfl | hmem
          · exact checkProof_sound hE hEqs hLemmas p hp σ hσ hh
          · exact checkBranches_sound hE hEqs hLemmas rest h c' hmem σ hσ hh
        · rename_i hstop; exact (hstop h).elim
      · cases h
end
end

/-- **Soundness of replayed evidence (`replay_sound`)**: a goal its evidence proves
holds at every instance of its parameters. -/
theorem replay_sound {E : Env} (hE : E.Closed) {fuel : Nat} {evidence : Evidence}
    {goal : Statement} (h : replay E fuel evidence goal = .proved) : goal.Holds E := by
  simp only [replay] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, Option.map_eq_some_iff] at hc
    obtain ⟨hEqs, last, hlast, rfl⟩ := hc
    have go : ∀ (ls : List IndexLemma) (before : List Statement),
        (∀ s ∈ before, s.Holds E) →
        checkLemmas E fuel evidence.equations before ls = .proved →
        ∀ l ∈ ls, l.statement.Holds E := by
      intro ls
      induction ls with
      | nil => intro _ _ _ l hl; cases hl
      | cons l rest ih =>
        intro before hBefore hcheck l' hl'
        simp only [checkLemmas] at hcheck
        split at hcheck <;> try cases hcheck
        split at hcheck
        · rename_i hp
          have hl : l.statement.Holds E := fun σ hσ =>
            checkProof_sound (K := ⟨E, fuel, evidence.equations, before⟩) hE hEqs hBefore
              l.proof hp σ hσ trivial
          rcases List.mem_cons.mp hl' with rfl | hmem
          · exact hl
          · refine ih (before ++ [l.statement]) ?_ hcheck l' hmem
            intro s hs
            rcases List.mem_append.mp hs with hs | hs
            · exact hBefore s hs
            · exact List.mem_singleton.mp hs ▸ hl
        · rename_i hstop; exact (hstop hcheck).elim
    exact go evidence.lemmas [] (by simp) h last (List.mem_of_getLast? hlast)
  · cases h

end Flick.TypeIndex
