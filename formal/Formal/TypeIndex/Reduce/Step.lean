import Formal.TypeIndex.Reduce.PrimsErase

namespace Flick.TypeIndex

/-! ## Declarative Single-Step Reduction (`Step`) and Kind Preservation -/

private theorem drop_eq_cons_of_lt {α : Type} :
    ∀ (xs : List α) (n : Nat) (h : n < xs.length),
      xs.drop n = xs[n] :: xs.drop (n + 1)
  | [], _, h => by simp at h
  | x :: _, 0, _ => rfl
  | _ :: xs, n + 1, h => drop_eq_cons_of_lt xs n (by simp at h; omega)

private theorem take_succ_eq_append {α : Type} :
    ∀ (xs : List α) (n : Nat) (h : n < xs.length),
      xs.take (n + 1) = xs.take n ++ [xs[n]]
  | [], _, h => by simp at h
  | x :: _, 0, _ => rfl
  | x :: xs, n + 1, h => by
    simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
    rw [take_succ_eq_append xs n (by simp at h; omega)]

mutual
  /-- Small-step reduction `Step E t₁ t₂` of the higher-order index calculus. -/
  inductive Step (E : Env) : Term → Term → Prop where
    | beta {hint dom body arg} :
        Step E (.app (.lam hint dom body) arg) (substOne arg body)
    | appCtor {c args arg fks rk} :
        ctorSig E c = some (fks, rk) →
        args.length < fks.length →
        Step E (.app (.ctor c args) arg) (.ctor c (args ++ [arg]))
    | appCall {name args arg eq} :
        E.lookupEq name = some eq →
        args.length < eq.paramKinds.length →
        Step E (.app (.call name args) arg) (.call name (args ++ [arg]))
    | appPrim {op args arg} :
        args.length < op.paramKinds.length →
        Step E (.app (.prim op args) arg) (.prim op (args ++ [arg]))
    | letBeta {hint val body} :
        Step E (.letIn hint val body) (substOne val body)
    | ifYes {y n} :
        Step E (.if_ (.ctor .yes []) y n) y
    | ifNo {y n} :
        Step E (.if_ (.ctor .no []) y n) n
    | matchYes {scrut p b rest bs} :
        matchPat p scrut = .yes bs →
        Step E (.match_ scrut ((p, b) :: rest)) (substBindings bs b)
    | matchApart {scrut p b rest} :
        matchPat p scrut = .apart →
        Step E (.match_ scrut ((p, b) :: rest)) (.match_ scrut rest)
    | callBeta {name args eq bs} :
        E.lookupEq name = some eq →
        args.length = eq.paramKinds.length →
        matchPatList eq.params args = .yes bs →
        Step E (.call name args) (substBindings bs eq.body)
    | primBeta {op args res} :
        args.length = op.paramKinds.length →
        evalPrimStep op args = .ok res →
        Step E (.prim op args) res
    | appL {fn fn' arg} :
        Step E fn fn' → Step E (.app fn arg) (.app fn' arg)
    | appR {fn arg arg'} :
        Step E arg arg' → Step E (.app fn arg) (.app fn arg')
    | ifCond {c c' y n} :
        Step E c c' → Step E (.if_ c y n) (.if_ c' y n)
    | matchScrut {s s' arms} :
        Step E s s' → Step E (.match_ s arms) (.match_ s' arms)
    | ctorCong {c args args'} :
        StepList E args args' → Step E (.ctor c args) (.ctor c args')
    | callCong {name args args'} :
        StepList E args args' → Step E (.call name args) (.call name args')
    | primCong {op args args'} :
        StepList E args args' → Step E (.prim op args) (.prim op args')
    | recClosedCong {fs fs'} :
        StepFields E fs fs' → Step E (.recClosed fs) (.recClosed fs')

  inductive StepList (E : Env) : List Term → List Term → Prop where
    | head {t t' rest} :
        Step E t t' → StepList E (t :: rest) (t' :: rest)
    | tail {t rest rest'} :
        StepList E rest rest' → StepList E (t :: rest) (t :: rest')

  inductive StepFields (E : Env) : List (String × Term) → List (String × Term) → Prop where
    | head {l t t' rest} :
        Step E t t' → StepFields E ((l, t) :: rest) ((l, t') :: rest)
    | tail {l t rest rest'} :
        StepFields E rest rest' → StepFields E ((l, t) :: rest) ((l, t) :: rest')
end

theorem StepList.length_eq {E : Env} :
    ∀ {ts₁ ts₂ : List Term}, StepList E ts₁ ts₂ → ts₁.length = ts₂.length
  | _, _, .head _ => rfl
  | _, _, .tail h => by simp [StepList.length_eq h]

/-- **Kind preservation (`Step.preserves_kind`)**: every single-step reduction
in a valid environment `E` preserves kinding under matchability subkinding
(`Arrow <= Fun`). -/
theorem Step.preserves_kind {E : Env} {Γ : List IndexKind}
    {t₁ t₂ : Term} {k : IndexKind}
    (hValid : E.Valid) (hStep : Step E t₁ t₂) (hKind : HasKind E Γ t₁ k) :
    HasKind E Γ t₂ k := by
  refine (@Step.rec E
    (fun t₁ t₂ _ => ∀ {Γ : List IndexKind} {k : IndexKind},
      HasKind E Γ t₁ k → HasKind E Γ t₂ k)
    (fun ts₁ ts₂ _ => ∀ {Γ : List IndexKind} {ks : List IndexKind},
      HasKindList E Γ ts₁ ks → HasKindList E Γ ts₂ ks)
    (fun fs₁ fs₂ _ => ∀ {Γ : List IndexKind},
      HasKindFields E Γ fs₁ → HasKindFields E Γ fs₂)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ hStep) hKind
  · -- beta
    intro hint dom body arg Γ k hk
    obtain ⟨a, b, hfn, harg, hsubBk⟩ := HasKind.inv_app hk
    obtain ⟨cod, hbody, hsubLam⟩ := HasKind.inv_lam hfn
    obtain ⟨hsubADom, hsubCodB⟩ := Subkind.fun_inv hsubLam
    have hargDom : HasKind E Γ arg dom := .sub harg hsubADom
    have hsubst : HasKind E Γ (substOne arg body) cod := HasKind.substOne hargDom hbody
    exact .sub hsubst (hsubCodB.trans hsubBk)
  · -- appCtor
    intro c args arg fks rk hsig hlt Γ k hk
    obtain ⟨dom, cod, hfn, harg, hsubCodK⟩ := HasKind.inv_app hk
    obtain ⟨fks', rk', hsig', _, hargs, hsubCtor⟩ := HasKind.inv_ctor hfn
    rw [hsig] at hsig'
    simp only [Option.some.injEq, Prod.mk.injEq] at hsig'
    obtain ⟨rfl, rfl⟩ := hsig'
    rw [drop_eq_cons_of_lt fks args.length hlt] at hsubCtor
    simp only [ctorArrowKind, List.foldr] at hsubCtor
    obtain ⟨hsubDom, hsubRest⟩ := Subkind.arrow_fun_inv hsubCtor
    have hargFk : HasKind E Γ arg fks[args.length] := .sub harg hsubDom
    have happ : HasKindList E Γ (args ++ [arg]) (fks.take (args.length + 1)) := by
      rw [take_succ_eq_append fks args.length hlt]
      exact HasKindList.append hargs (.cons hargFk .nil)
    have hlen' : (args ++ [arg]).length = args.length + 1 := by simp
    have hctor' : HasKind E Γ (.ctor c (args ++ [arg]))
        (ctorArrowKind (fks.drop (args.length + 1)) rk) := by
      have h1 := HasKind.ctor (E := E) (Γ := Γ) (c := c) (args := args ++ [arg]) hsig
        (by omega) (by rw [hlen']; exact happ)
      simpa [hlen'] using h1
    exact .sub hctor' (hsubRest.trans hsubCodK)
  · -- appCall
    intro name args arg eq heq hlt Γ k hk
    obtain ⟨dom, cod, hfn, harg, hsubCodK⟩ := HasKind.inv_app hk
    obtain ⟨eq', heq', _, hargs, hsubCall⟩ := HasKind.inv_call hfn
    rw [heq] at heq'
    injection heq' with heqEq
    subst heqEq
    rw [drop_eq_cons_of_lt eq.paramKinds args.length hlt] at hsubCall
    simp only [funArrowKind, List.foldr] at hsubCall
    obtain ⟨hsubDom, hsubRest⟩ := Subkind.fun_inv hsubCall
    have hargPk : HasKind E Γ arg eq.paramKinds[args.length] := .sub harg hsubDom
    have happ : HasKindList E Γ (args ++ [arg]) (eq.paramKinds.take (args.length + 1)) := by
      rw [take_succ_eq_append eq.paramKinds args.length hlt]
      exact HasKindList.append hargs (.cons hargPk .nil)
    have hlen' : (args ++ [arg]).length = args.length + 1 := by simp
    have hcall' : HasKind E Γ (.call name (args ++ [arg]))
        (funArrowKind (eq.paramKinds.drop (args.length + 1)) eq.retKind) := by
      have h1 := HasKind.call (E := E) (Γ := Γ) (name := name) (args := args ++ [arg]) heq
        (by omega) (by rw [hlen']; exact happ)
      simpa [hlen'] using h1
    exact .sub hcall' (hsubRest.trans hsubCodK)
  · -- appPrim
    intro op args arg hlt Γ k hk
    obtain ⟨dom, cod, hfn, harg, hsubCodK⟩ := HasKind.inv_app hk
    obtain ⟨_, hargs, hsubPrim⟩ := HasKind.inv_prim hfn
    rw [drop_eq_cons_of_lt op.paramKinds args.length hlt] at hsubPrim
    simp only [funArrowKind, List.foldr] at hsubPrim
    obtain ⟨hsubDom, hsubRest⟩ := Subkind.fun_inv hsubPrim
    have hargPk : HasKind E Γ arg op.paramKinds[args.length] := .sub harg hsubDom
    have happ : HasKindList E Γ (args ++ [arg]) (op.paramKinds.take (args.length + 1)) := by
      rw [take_succ_eq_append op.paramKinds args.length hlt]
      exact HasKindList.append hargs (.cons hargPk .nil)
    have hlen' : (args ++ [arg]).length = args.length + 1 := by simp
    have hltArity : args.length < op.arity := by
      simpa [primOp_paramKinds_length] using hlt
    have hprim' : HasKind E Γ (.prim op (args ++ [arg]))
        (funArrowKind (op.paramKinds.drop (args.length + 1)) op.retKind) := by
      have h1 := HasKind.prim (E := E) (Γ := Γ) (op := op) (args := args ++ [arg])
        (by rw [hlen']; omega) (by rw [hlen']; exact happ)
      simpa [hlen'] using h1
    exact .sub hprim' (hsubRest.trans hsubCodK)
  · -- letBeta
    intro _ val body Γ k hk
    obtain ⟨a, b, hv, hb, hsub⟩ := HasKind.inv_letIn hk
    exact .sub (HasKind.substOne hv hb) hsub
  · -- ifYes
    intro y n Γ k hk
    obtain ⟨b, _, hy, _, hsub⟩ := HasKind.inv_if hk
    exact .sub hy hsub
  · -- ifNo
    intro y n Γ k hk
    obtain ⟨b, _, _, hn, hsub⟩ := HasKind.inv_if hk
    exact .sub hn hsub
  · -- matchYes
    intro scrut p b rest bs hMatch Γ k hk
    obtain ⟨sk, rk, hscrut, harms, hsub⟩ := HasKind.inv_match hk
    cases harms with
    | cons hp hb _ =>
      have hbs := matchPat_preserves_kind hp hscrut hMatch
      exact .sub (HasKind.substBindings hbs hb) hsub
  · -- matchApart
    intro scrut p b rest _ Γ k hk
    obtain ⟨sk, rk, hscrut, harms, hsub⟩ := HasKind.inv_match hk
    cases harms with
    | cons _ _ hrest =>
      exact .sub (.match_ hscrut hrest) hsub
  · -- callBeta
    intro name args eq bs heq hlen hMatch Γ k hk
    obtain ⟨eq', heq', _, hargs, hsub⟩ := HasKind.inv_call hk
    rw [heq] at heq'
    injection heq' with heqEq
    subst heqEq
    have hEqValid := hValid.eqs_ok name eq heq
    obtain ⟨bks, hpats, hbody⟩ := hEqValid.body_typed
    have hargsFull : HasKindList E Γ args eq.paramKinds := by
      rw [hlen, List.take_length] at hargs
      exact hargs
    have hbs := matchPatList_preserves_kind hpats hargsFull hMatch
    have hsubRet : Subkind eq.retKind k := by
      rw [hlen, List.drop_length] at hsub
      simpa [funArrowKind] using hsub
    exact .sub (HasKind.substBindings_closed hbs hbody) hsubRet
  · -- primBeta
    intro op args res hlen hEval Γ k hk
    obtain ⟨_, hargs, hsub⟩ := HasKind.inv_prim hk
    have hargsFull : HasKindList E Γ args op.paramKinds := by
      rw [hlen, List.take_length] at hargs
      exact hargs
    have hres := evalPrimStep_preserves_kind hargsFull hEval
    have hsubRet : Subkind op.retKind k := by
      rw [hlen, List.drop_length] at hsub
      simpa [funArrowKind] using hsub
    exact .sub hres hsubRet
  · -- appL
    intro fn fn' arg _ ih Γ k hk
    obtain ⟨dom, cod, hfn, harg, hsub⟩ := HasKind.inv_app hk
    exact .sub (.app (ih hfn) harg) hsub
  · -- appR
    intro fn arg arg' _ ih Γ k hk
    obtain ⟨dom, cod, hfn, harg, hsub⟩ := HasKind.inv_app hk
    exact .sub (.app hfn (ih harg)) hsub
  · -- ifCond
    intro c c' y n _ ih Γ k hk
    obtain ⟨b, hc, hy, hn, hsub⟩ := HasKind.inv_if hk
    exact .sub (.if_ (ih hc) hy hn) hsub
  · -- matchScrut
    intro s s' arms _ ih Γ k hk
    obtain ⟨sk, rk, hs, harms, hsub⟩ := HasKind.inv_match hk
    exact .sub (.match_ (ih hs) harms) hsub
  · -- ctorCong
    intro c args args' hstepL ih Γ k hk
    obtain ⟨fks, rk, hsig, hlen, hargs, hsub⟩ := HasKind.inv_ctor hk
    have hlenEq := StepList.length_eq hstepL
    have hargs' := ih hargs
    rw [hlenEq] at hlen hargs' hsub
    exact .sub (.ctor hsig hlen hargs') hsub
  · -- callCong
    intro name args args' hstepL ih Γ k hk
    obtain ⟨eq, heq, hlen, hargs, hsub⟩ := HasKind.inv_call hk
    have hlenEq := StepList.length_eq hstepL
    have hargs' := ih hargs
    rw [hlenEq] at hlen hargs' hsub
    exact .sub (.call heq hlen hargs') hsub
  · -- primCong
    intro op args args' hstepL ih Γ k hk
    obtain ⟨hlen, hargs, hsub⟩ := HasKind.inv_prim hk
    have hlenEq := StepList.length_eq hstepL
    have hargs' := ih hargs
    rw [hlenEq] at hlen hargs' hsub
    exact .sub (.prim hlen hargs') hsub
  · -- recClosedCong
    intro fs fs' _ ih Γ k hk
    obtain ⟨hfs, rfl⟩ := HasKind.inv_recClosed hk
    exact .recClosed (ih hfs)
  · -- StepList.head
    intro t t' rest _ ih Γ ks hlist
    cases hlist with
    | cons ht hrest => exact .cons (ih ht) hrest
  · -- StepList.tail
    intro t rest rest' _ ih Γ ks hlist
    cases hlist with
    | cons ht hrest => exact .cons ht (ih hrest)
  · -- StepFields.head
    intro l t t' rest _ ih Γ hfs
    cases hfs with
    | cons ht hrest => exact .cons (ih ht) hrest
  · -- StepFields.tail
    intro l t rest rest' _ ih Γ hfs
    cases hfs with
    | cons ht hrest => exact .cons ht (ih hrest)

/-! ## Declarative Conversion (`Conv`) -/

mutual
  /-- Declarative equational conversion `Conv E t₁ t₂`: reflexive, symmetric,
  transitive, α-invariant, and congruent closure of `Step E`. -/
  inductive Conv (E : Env) : Term → Term → Prop where
    | refl (t : Term) : Conv E t t
    | symm {t₁ t₂} : Conv E t₁ t₂ → Conv E t₂ t₁
    | trans {t₁ t₂ t₃} : Conv E t₁ t₂ → Conv E t₂ t₃ → Conv E t₁ t₃
    | alpha {t₁ t₂} : AlphaEquiv t₁ t₂ → Conv E t₁ t₂
    | step {t₁ t₂} : Step E t₁ t₂ → Conv E t₁ t₂
    | ctor {c args₁ args₂} :
        ConvList E args₁ args₂ → Conv E (.ctor c args₁) (.ctor c args₂)
    | call {name args₁ args₂} :
        ConvList E args₁ args₂ → Conv E (.call name args₁) (.call name args₂)
    | prim {op args₁ args₂} :
        ConvList E args₁ args₂ → Conv E (.prim op args₁) (.prim op args₂)
    | lam {hint dom b₁ b₂} :
        Conv E b₁ b₂ → Conv E (.lam hint dom b₁) (.lam hint dom b₂)
    | app {f₁ f₂ a₁ a₂} :
        Conv E f₁ f₂ → Conv E a₁ a₂ → Conv E (.app f₁ a₁) (.app f₂ a₂)
    | letIn {hint v₁ v₂ b₁ b₂} :
        Conv E v₁ v₂ → Conv E b₁ b₂ → Conv E (.letIn hint v₁ b₁) (.letIn hint v₂ b₂)
    | if_ {c₁ c₂ y₁ y₂ n₁ n₂} :
        Conv E c₁ c₂ → Conv E y₁ y₂ → Conv E n₁ n₂ →
        Conv E (.if_ c₁ y₁ n₁) (.if_ c₂ y₂ n₂)
    | match_ {s₁ s₂ arms₁ arms₂} :
        Conv E s₁ s₂ → ConvArms E arms₁ arms₂ →
        Conv E (.match_ s₁ arms₁) (.match_ s₂ arms₂)
    | recClosed {fs₁ fs₂} :
        ConvFields E fs₁ fs₂ → Conv E (.recClosed fs₁) (.recClosed fs₂)

  inductive ConvList (E : Env) : List Term → List Term → Prop where
    | nil : ConvList E [] []
    | cons {t₁ t₂ ts₁ ts₂} :
        Conv E t₁ t₂ → ConvList E ts₁ ts₂ → ConvList E (t₁ :: ts₁) (t₂ :: ts₂)

  inductive ConvArms (E : Env) : List (Pat × Term) → List (Pat × Term) → Prop where
    | nil : ConvArms E [] []
    | cons {p b₁ b₂ r₁ r₂} :
        Conv E b₁ b₂ → ConvArms E r₁ r₂ → ConvArms E ((p, b₁) :: r₁) ((p, b₂) :: r₂)

  inductive ConvFields (E : Env) : List (String × Term) → List (String × Term) → Prop where
    | nil : ConvFields E [] []
    | cons {l t₁ t₂ r₁ r₂} :
        Conv E t₁ t₂ → ConvFields E r₁ r₂ → ConvFields E ((l, t₁) :: r₁) ((l, t₂) :: r₂)
end

theorem ConvList.refl (E : Env) : ∀ ts : List Term, ConvList E ts ts
  | [] => .nil
  | t :: ts => .cons (.refl t) (ConvList.refl E ts)

theorem ConvList.trans {E : Env} :
    ∀ {ts₁ ts₂ ts₃ : List Term}, ConvList E ts₁ ts₂ → ConvList E ts₂ ts₃ → ConvList E ts₁ ts₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ r₁, .cons h₂ r₂ => .cons (.trans h₁ h₂) (ConvList.trans r₁ r₂)

theorem ConvArms.refl (E : Env) : ∀ arms : List (Pat × Term), ConvArms E arms arms
  | [] => .nil
  | (_, b) :: rest => .cons (.refl b) (ConvArms.refl E rest)

theorem ConvFields.refl (E : Env) : ∀ fs : List (String × Term), ConvFields E fs fs
  | [] => .nil
  | (_, t) :: rest => .cons (.refl t) (ConvFields.refl E rest)


end Flick.TypeIndex
