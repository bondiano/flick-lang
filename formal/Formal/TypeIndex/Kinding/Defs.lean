import Formal.TypeIndex.Kinding.Subkind

namespace Flick.TypeIndex

/-! ## Pattern and Term Kinding -/

mutual
  /-- `PatHasKind E p scrutKind bindKinds` checks pattern `p` against `scrutKind`
  and yields the kinds `bindKinds` of its outer-to-inner bindings. -/
  inductive PatHasKind (E : Env) : Pat → IndexKind → List IndexKind → Prop where
    | any {k} : PatHasKind E .any k []
    | var {hint k} : PatHasKind E (.var hint) k [k]
    | or {p₁ p₂ k} :
        PatHasKind E p₁ k [] → PatHasKind E p₂ k [] →
        PatHasKind E (.or p₁ p₂) k []
    | zero : PatHasKind E (.ctor .zero []) .nat []
    | succ {p bs} :
        PatHasKind E p .nat bs →
        PatHasKind E (.ctor .succ [p]) .nat bs
    | nil {k} : PatHasKind E (.ctor .nil []) (.list k) []
    | cons {p₁ p₂ k b₁ b₂} :
        PatHasKind E p₁ k b₁ →
        PatHasKind E p₂ (.list k) b₂ →
        PatHasKind E (.ctor .cons [p₁, p₂]) (.list k) (b₁ ++ b₂)
    | pair {p₁ p₂ k1 k2 b₁ b₂} :
        PatHasKind E p₁ k1 b₁ →
        PatHasKind E p₂ k2 b₂ →
        PatHasKind E (.ctor .pair [p₁, p₂]) (.tuple k1 k2) (b₁ ++ b₂)
    | some {p k bs} :
        PatHasKind E p k bs →
        PatHasKind E (.ctor .some [p]) (.option k) bs
    | none {k} : PatHasKind E (.ctor .none []) (.option k) []
    | yes : PatHasKind E (.ctor .yes []) .truth []
    | no : PatHasKind E (.ctor .no []) .truth []
    | named {name fs sig bs} :
        E.lookupCtor name = Option.some sig →
        fs.length ≤ sig.fieldKinds.length →
        PatListHasKind E fs (sig.fieldKinds.take fs.length) bs →
        PatHasKind E (.ctor (.named name) fs)
          (ctorArrowKind (sig.fieldKinds.drop fs.length) sig.resKind) bs
    | sym (s : List Char) : PatHasKind E (.sym s) .symbol []
    | chr (c : Char) : PatHasKind E (.chr c) .char []
    | int {n k} : (k = .int ∨ k = .nat) → PatHasKind E (.int n) k []

  inductive PatListHasKind (E : Env) : List Pat → List IndexKind → List IndexKind → Prop where
    | nil : PatListHasKind E [] [] []
    | cons {p ps k ks b₁ b₂} :
        PatHasKind E p k b₁ →
        PatListHasKind E ps ks b₂ →
        PatListHasKind E (p :: ps) (k :: ks) (b₁ ++ b₂)
end

mutual
  theorem PatHasKind.binds_length {E : Env} {p : Pat} {k : IndexKind} {bs : List IndexKind}
      (h : PatHasKind E p k bs) : bs.length = p.binds := by
    cases h with
    | any | zero | nil | none | yes | no | sym _ | chr _ | int _ => rfl
    | var => rfl
    | or _ _ => rfl
    | succ hp =>
      simp [Pat.binds, patListBinds, PatHasKind.binds_length hp]
    | cons h1 h2 =>
      simp [Pat.binds, patListBinds, PatHasKind.binds_length h1, PatHasKind.binds_length h2]
    | pair h1 h2 =>
      simp [Pat.binds, patListBinds, PatHasKind.binds_length h1, PatHasKind.binds_length h2]
    | some hp =>
      simp [Pat.binds, patListBinds, PatHasKind.binds_length hp]
    | named _ _ hfs =>
      simp [Pat.binds, PatListHasKind.binds_length hfs]

  theorem PatListHasKind.binds_length {E : Env} {ps : List Pat} {ks bs : List IndexKind}
      (h : PatListHasKind E ps ks bs) : bs.length = patListBinds ps := by
    cases h with
    | nil => rfl
    | cons hp hps =>
      simp [patListBinds, PatHasKind.binds_length hp, PatListHasKind.binds_length hps]
end

mutual
  /-- Kinding judgment `HasKind E Γ t k` (`Γ[0]` is innermost de Bruijn binder). -/
  inductive HasKind (E : Env) : List IndexKind → Term → IndexKind → Prop where
    | var {Γ : List IndexKind} {i : Nat} {k : IndexKind} :
        Γ[i]? = Option.some k → HasKind E Γ (.var i) k
    | ctor {Γ c args fks rk} :
        ctorSig E c = Option.some (fks, rk) →
        args.length ≤ fks.length →
        HasKindList E Γ args (fks.take args.length) →
        HasKind E Γ (.ctor c args) (ctorArrowKind (fks.drop args.length) rk)
    | call {Γ name args eq} :
        E.lookupEq name = Option.some eq →
        args.length ≤ eq.paramKinds.length →
        HasKindList E Γ args (eq.paramKinds.take args.length) →
        HasKind E Γ (.call name args)
          (funArrowKind (eq.paramKinds.drop args.length) eq.retKind)
    | prim {Γ op args} :
        args.length ≤ op.paramKinds.length →
        HasKindList E Γ args (op.paramKinds.take args.length) →
        HasKind E Γ (.prim op args)
          (funArrowKind (op.paramKinds.drop args.length) op.retKind)
    | lam {Γ hint dom body cod} :
        HasKind E (dom :: Γ) body cod →
        HasKind E Γ (.lam hint dom body) (.fun dom cod)
    | app {Γ fn arg dom cod} :
        HasKind E Γ fn (.fun dom cod) →
        HasKind E Γ arg dom →
        HasKind E Γ (.app fn arg) cod
    | letIn {Γ hint val body a b} :
        HasKind E Γ val a →
        HasKind E (a :: Γ) body b →
        HasKind E Γ (.letIn hint val body) b
    | if_ {Γ c y n k} :
        HasKind E Γ c .truth →
        HasKind E Γ y k →
        HasKind E Γ n k →
        HasKind E Γ (.if_ c y n) k
    | match_ {Γ scrut arms sk rk} :
        HasKind E Γ scrut sk →
        HasKindArms E Γ sk rk arms →
        HasKind E Γ (.match_ scrut arms) rk
    | sym {Γ} (s : List Char) : HasKind E Γ (.sym s) .symbol
    | chr {Γ} (c : Char) : HasKind E Γ (.chr c) .char
    | int {Γ} (n : Int) : HasKind E Γ (.int n) .int
    | recClosed {Γ fs} :
        HasKindFields E Γ fs →
        HasKind E Γ (.recClosed fs) .type
    | sub {Γ t k₁ k₂} :
        HasKind E Γ t k₁ → Subkind k₁ k₂ → HasKind E Γ t k₂

  inductive HasKindList (E : Env) :
      List IndexKind → List Term → List IndexKind → Prop where
    | nil {Γ} : HasKindList E Γ [] []
    | cons {Γ t ts k ks} :
        HasKind E Γ t k →
        HasKindList E Γ ts ks →
        HasKindList E Γ (t :: ts) (k :: ks)

  inductive HasKindArms (E : Env) :
      List IndexKind → IndexKind → IndexKind → List (Pat × Term) → Prop where
    | nil {Γ sk rk} : HasKindArms E Γ sk rk []
    | cons {Γ sk rk p b rest bks} :
        PatHasKind E p sk bks →
        HasKind E (bks.reverse ++ Γ) b rk →
        HasKindArms E Γ sk rk rest →
        HasKindArms E Γ sk rk ((p, b) :: rest)

  inductive HasKindFields (E : Env) :
      List IndexKind → List (String × Term) → Prop where
    | nil {Γ} : HasKindFields E Γ []
    | cons {Γ l t rest} :
        HasKind E Γ t .type →
        HasKindFields E Γ rest →
        HasKindFields E Γ ((l, t) :: rest)
end

/-- Well-formedness of a single `type let` equation in `E`. -/
structure Equation.Valid (E : Env) (eq : Equation) : Prop where
  params_len : eq.params.length = eq.paramKinds.length
  body_typed : ∃ bindKinds,
    PatListHasKind E eq.params eq.paramKinds bindKinds ∧
    HasKind E bindKinds.reverse eq.body eq.retKind
  rec_admitted : eq.recursive = true → admitsRec eq.name eq.paramKinds.length eq.body = true

/-- Well-formedness of a static index environment `E`. -/
structure Env.Valid (E : Env) : Prop where
  kinds_ok : checkKindDecls E.kinds = true
  eqs_ok : ∀ name eq, E.lookupEq name = Option.some eq → Equation.Valid E eq

theorem ofNat_hasKind (E : Env) (Γ : List IndexKind) (n : Nat) :
    HasKind E Γ (ofNat n) .nat := by
  induction n with
  | zero =>
    exact HasKind.ctor (c := .zero) (args := []) (fks := []) (rk := .nat) rfl (Nat.le_refl 0) .nil
  | succ m ih =>
    exact HasKind.ctor (c := .succ) (args := [ofNat m]) (fks := [.nat]) (rk := .nat)
      rfl (Nat.le_refl 1) (.cons ih .nil)

theorem ofList_hasKind {E : Env} {Γ : List IndexKind} {k : IndexKind} {ts : List Term}
    (h : ∀ t ∈ ts, HasKind E Γ t k) :
    HasKind E Γ (ofList k ts) (.list k) := by
  induction ts with
  | nil =>
    exact HasKind.ctor (c := .nil k) (args := []) (fks := []) (rk := .list k)
      rfl (Nat.le_refl 0) .nil
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    exact HasKind.ctor (c := .cons k) (args := [x, ofList k xs])
      (fks := [k, .list k]) (rk := .list k) rfl (Nat.le_refl 2) (.cons hx (.cons hxs .nil))


end Flick.TypeIndex
