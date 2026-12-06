import Formal.TypeIndex.Kinding.Subst

namespace Flick.TypeIndex

/-! ## Inversion Lemmas Modulo Subkinding -/

private theorem inv_lam_aux {E : Env} {Γ : List IndexKind} {hint : String}
    {dom : IndexKind} {body : Term} :
    ∀ {t : Term} {k : IndexKind}, HasKind E Γ t k → t = .lam hint dom body →
      ∃ cod, HasKind E (dom :: Γ) body cod ∧ Subkind (.fun dom cod) k
  | _, _, .lam hbody, ht => by
    injection ht with _ hdom hbd; subst hdom hbd
    exact ⟨_, hbody, .refl _⟩
  | _, _, .sub h1 hsub, ht => by
    obtain ⟨cod, hbody, hsub1⟩ := inv_lam_aux h1 ht
    exact ⟨cod, hbody, hsub1.trans hsub⟩
  | _, _, .var _, ht | _, _, .ctor .., ht | _, _, .call .., ht | _, _, .prim .., ht
  | _, _, .app .., ht | _, _, .letIn .., ht | _, _, .if_ .., ht | _, _, .match_ .., ht
  | _, _, .sym _, ht | _, _, .chr _, ht | _, _, .int _, ht | _, _, .recClosed _, ht => by
    cases ht

theorem HasKind.inv_lam {E : Env} {Γ : List IndexKind} {hint : String}
    {dom : IndexKind} {body : Term} {k : IndexKind}
    (h : HasKind E Γ (.lam hint dom body) k) :
    ∃ cod, HasKind E (dom :: Γ) body cod ∧ Subkind (.fun dom cod) k :=
  inv_lam_aux h rfl

private theorem inv_app_aux {E : Env} {Γ : List IndexKind} {fn arg : Term} :
    ∀ {t : Term} {k : IndexKind}, HasKind E Γ t k → t = .app fn arg →
      ∃ dom cod, HasKind E Γ fn (.fun dom cod) ∧ HasKind E Γ arg dom ∧ Subkind cod k
  | _, _, .app hf ha, ht => by
    injection ht with hfn harg; subst hfn harg
    exact ⟨_, _, hf, ha, .refl _⟩
  | _, _, .sub h1 hsub, ht => by
    obtain ⟨dom, cod, hf, ha, hsub1⟩ := inv_app_aux h1 ht
    exact ⟨dom, cod, hf, ha, hsub1.trans hsub⟩
  | _, _, .var _, ht | _, _, .ctor .., ht | _, _, .call .., ht | _, _, .prim .., ht
  | _, _, .lam .., ht | _, _, .letIn .., ht | _, _, .if_ .., ht | _, _, .match_ .., ht
  | _, _, .sym _, ht | _, _, .chr _, ht | _, _, .int _, ht | _, _, .recClosed _, ht => by
    cases ht

theorem HasKind.inv_app {E : Env} {Γ : List IndexKind} {fn arg : Term} {k : IndexKind}
    (h : HasKind E Γ (.app fn arg) k) :
    ∃ dom cod, HasKind E Γ fn (.fun dom cod) ∧ HasKind E Γ arg dom ∧ Subkind cod k :=
  inv_app_aux h rfl

private theorem inv_letIn_aux {E : Env} {Γ : List IndexKind} {hint : String} {val body : Term} :
    ∀ {t : Term} {k : IndexKind}, HasKind E Γ t k → t = .letIn hint val body →
      ∃ a b, HasKind E Γ val a ∧ HasKind E (a :: Γ) body b ∧ Subkind b k
  | _, _, .letIn hv hb, ht => by
    injection ht with _ hval hbd; subst hval hbd
    exact ⟨_, _, hv, hb, .refl _⟩
  | _, _, .sub h1 hsub, ht => by
    obtain ⟨a, b, hv, hb, hsub1⟩ := inv_letIn_aux h1 ht
    exact ⟨a, b, hv, hb, hsub1.trans hsub⟩
  | _, _, .var _, ht | _, _, .ctor .., ht | _, _, .call .., ht | _, _, .prim .., ht
  | _, _, .lam .., ht | _, _, .app .., ht | _, _, .if_ .., ht | _, _, .match_ .., ht
  | _, _, .sym _, ht | _, _, .chr _, ht | _, _, .int _, ht | _, _, .recClosed _, ht => by
    cases ht

theorem HasKind.inv_letIn {E : Env} {Γ : List IndexKind} {hint : String}
    {val body : Term} {k : IndexKind}
    (h : HasKind E Γ (.letIn hint val body) k) :
    ∃ a b, HasKind E Γ val a ∧ HasKind E (a :: Γ) body b ∧ Subkind b k :=
  inv_letIn_aux h rfl

private theorem inv_if_aux {E : Env} {Γ : List IndexKind} {c y n : Term} :
    ∀ {t : Term} {k : IndexKind}, HasKind E Γ t k → t = .if_ c y n →
      ∃ b, HasKind E Γ c .truth ∧ HasKind E Γ y b ∧ HasKind E Γ n b ∧ Subkind b k
  | _, _, .if_ hc hy hn, ht => by
    injection ht with hc' hy' hn'; subst hc' hy' hn'
    exact ⟨_, hc, hy, hn, .refl _⟩
  | _, _, .sub h1 hsub, ht => by
    obtain ⟨b, hc, hy, hn, hsub1⟩ := inv_if_aux h1 ht
    exact ⟨b, hc, hy, hn, hsub1.trans hsub⟩
  | _, _, .var _, ht | _, _, .ctor .., ht | _, _, .call .., ht | _, _, .prim .., ht
  | _, _, .lam .., ht | _, _, .app .., ht | _, _, .letIn .., ht | _, _, .match_ .., ht
  | _, _, .sym _, ht | _, _, .chr _, ht | _, _, .int _, ht | _, _, .recClosed _, ht => by
    cases ht

theorem HasKind.inv_if {E : Env} {Γ : List IndexKind} {c y n : Term} {k : IndexKind}
    (h : HasKind E Γ (.if_ c y n) k) :
    ∃ b, HasKind E Γ c .truth ∧ HasKind E Γ y b ∧ HasKind E Γ n b ∧ Subkind b k :=
  inv_if_aux h rfl

private theorem inv_match_aux {E : Env} {Γ : List IndexKind}
    {scrut : Term} {arms : List (Pat × Term)} :
    ∀ {t : Term} {k : IndexKind}, HasKind E Γ t k → t = .match_ scrut arms →
      ∃ sk rk, HasKind E Γ scrut sk ∧ HasKindArms E Γ sk rk arms ∧ Subkind rk k
  | _, _, .match_ hs harms, ht => by
    injection ht with hs' ha'; subst hs' ha'
    exact ⟨_, _, hs, harms, .refl _⟩
  | _, _, .sub h1 hsub, ht => by
    obtain ⟨sk, rk, hs, harms, hsub1⟩ := inv_match_aux h1 ht
    exact ⟨sk, rk, hs, harms, hsub1.trans hsub⟩
  | _, _, .var _, ht | _, _, .ctor .., ht | _, _, .call .., ht | _, _, .prim .., ht
  | _, _, .lam .., ht | _, _, .app .., ht | _, _, .letIn .., ht | _, _, .if_ .., ht
  | _, _, .sym _, ht | _, _, .chr _, ht | _, _, .int _, ht | _, _, .recClosed _, ht => by
    cases ht

theorem HasKind.inv_match {E : Env} {Γ : List IndexKind}
    {scrut : Term} {arms : List (Pat × Term)} {k : IndexKind}
    (h : HasKind E Γ (.match_ scrut arms) k) :
    ∃ sk rk, HasKind E Γ scrut sk ∧ HasKindArms E Γ sk rk arms ∧ Subkind rk k :=
  inv_match_aux h rfl

private theorem inv_ctor_aux {E : Env} {Γ : List IndexKind} {c : Ctor} {args : List Term} :
    ∀ {t : Term} {k : IndexKind}, HasKind E Γ t k → t = .ctor c args →
      ∃ fks rk,
        ctorSig E c = Option.some (fks, rk) ∧
        args.length ≤ fks.length ∧
        HasKindList E Γ args (fks.take args.length) ∧
        Subkind (ctorArrowKind (fks.drop args.length) rk) k
  | _, _, .ctor hsig hlen hargs, ht => by
    injection ht with hc hargs'; subst hc hargs'
    exact ⟨_, _, hsig, hlen, hargs, .refl _⟩
  | _, _, .sub h1 hsub, ht => by
    obtain ⟨fks, rk, hsig, hlen, hargs, hsub1⟩ := inv_ctor_aux h1 ht
    exact ⟨fks, rk, hsig, hlen, hargs, hsub1.trans hsub⟩
  | _, _, .var _, ht | _, _, .call .., ht | _, _, .prim .., ht | _, _, .lam .., ht
  | _, _, .app .., ht | _, _, .letIn .., ht | _, _, .if_ .., ht | _, _, .match_ .., ht
  | _, _, .sym _, ht | _, _, .chr _, ht | _, _, .int _, ht | _, _, .recClosed _, ht => by
    cases ht

theorem HasKind.inv_ctor {E : Env} {Γ : List IndexKind}
    {c : Ctor} {args : List Term} {k : IndexKind}
    (h : HasKind E Γ (.ctor c args) k) :
    ∃ fks rk,
      ctorSig E c = Option.some (fks, rk) ∧
      args.length ≤ fks.length ∧
      HasKindList E Γ args (fks.take args.length) ∧
      Subkind (ctorArrowKind (fks.drop args.length) rk) k :=
  inv_ctor_aux h rfl

private theorem inv_call_aux {E : Env} {Γ : List IndexKind} {name : String} {args : List Term} :
    ∀ {t : Term} {k : IndexKind}, HasKind E Γ t k → t = .call name args →
      ∃ eq,
        E.lookupEq name = Option.some eq ∧
        args.length ≤ eq.paramKinds.length ∧
        HasKindList E Γ args (eq.paramKinds.take args.length) ∧
        Subkind (funArrowKind (eq.paramKinds.drop args.length) eq.retKind) k
  | _, _, .call heq hlen hargs, ht => by
    injection ht with hn hargs'; subst hn hargs'
    exact ⟨_, heq, hlen, hargs, .refl _⟩
  | _, _, .sub h1 hsub, ht => by
    obtain ⟨eq, heq, hlen, hargs, hsub1⟩ := inv_call_aux h1 ht
    exact ⟨eq, heq, hlen, hargs, hsub1.trans hsub⟩
  | _, _, .var _, ht | _, _, .ctor .., ht | _, _, .prim .., ht | _, _, .lam .., ht
  | _, _, .app .., ht | _, _, .letIn .., ht | _, _, .if_ .., ht | _, _, .match_ .., ht
  | _, _, .sym _, ht | _, _, .chr _, ht | _, _, .int _, ht | _, _, .recClosed _, ht => by
    cases ht

theorem HasKind.inv_call {E : Env} {Γ : List IndexKind}
    {name : String} {args : List Term} {k : IndexKind}
    (h : HasKind E Γ (.call name args) k) :
    ∃ eq,
      E.lookupEq name = Option.some eq ∧
      args.length ≤ eq.paramKinds.length ∧
      HasKindList E Γ args (eq.paramKinds.take args.length) ∧
      Subkind (funArrowKind (eq.paramKinds.drop args.length) eq.retKind) k :=
  inv_call_aux h rfl

private theorem inv_prim_aux {E : Env} {Γ : List IndexKind} {op : PrimOp} {args : List Term} :
    ∀ {t : Term} {k : IndexKind}, HasKind E Γ t k → t = .prim op args →
      args.length ≤ op.paramKinds.length ∧
        HasKindList E Γ args (op.paramKinds.take args.length) ∧
        Subkind (funArrowKind (op.paramKinds.drop args.length) op.retKind) k
  | _, _, .prim hlen hargs, ht => by
    injection ht with hop hargs'; subst hop hargs'
    exact ⟨hlen, hargs, .refl _⟩
  | _, _, .sub h1 hsub, ht => by
    obtain ⟨hlen, hargs, hsub1⟩ := inv_prim_aux h1 ht
    exact ⟨hlen, hargs, hsub1.trans hsub⟩
  | _, _, .var _, ht | _, _, .ctor .., ht | _, _, .call .., ht | _, _, .lam .., ht
  | _, _, .app .., ht | _, _, .letIn .., ht | _, _, .if_ .., ht | _, _, .match_ .., ht
  | _, _, .sym _, ht | _, _, .chr _, ht | _, _, .int _, ht | _, _, .recClosed _, ht => by
    cases ht

theorem HasKind.inv_prim {E : Env} {Γ : List IndexKind}
    {op : PrimOp} {args : List Term} {k : IndexKind}
    (h : HasKind E Γ (.prim op args) k) :
    args.length ≤ op.paramKinds.length ∧
      HasKindList E Γ args (op.paramKinds.take args.length) ∧
      Subkind (funArrowKind (op.paramKinds.drop args.length) op.retKind) k :=
  inv_prim_aux h rfl

private theorem inv_recClosed_aux {E : Env} {Γ : List IndexKind} {fs : List (String × Term)} :
    ∀ {t : Term} {k : IndexKind}, HasKind E Γ t k → t = .recClosed fs →
      HasKindFields E Γ fs ∧ k = .type
  | _, _, .recClosed hfs, ht => by
    injection ht with hfs'; subst hfs'
    exact ⟨hfs, rfl⟩
  | _, _, .sub h1 hsub, ht => by
    obtain ⟨hfs, hk⟩ := inv_recClosed_aux h1 ht
    subst hk
    exact ⟨hfs, Subkind.eq_of_type hsub⟩
  | _, _, .var _, ht | _, _, .ctor .., ht | _, _, .call .., ht | _, _, .prim .., ht
  | _, _, .lam .., ht | _, _, .app .., ht | _, _, .letIn .., ht | _, _, .if_ .., ht
  | _, _, .match_ .., ht | _, _, .sym _, ht | _, _, .chr _, ht | _, _, .int _, ht => by
    cases ht

theorem HasKind.inv_recClosed {E : Env} {Γ : List IndexKind}
    {fs : List (String × Term)} {k : IndexKind}
    (h : HasKind E Γ (.recClosed fs) k) :
    HasKindFields E Γ fs ∧ k = .type :=
  inv_recClosed_aux h rfl


end Flick.TypeIndex
