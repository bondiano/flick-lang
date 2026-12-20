import Formal.UnifiedEffects.Soundness

/-!
# Contract witnesses for unified effects (`#2275` / ERGO-05)

Concrete checked witnesses for:
- Polymorphic `apply` instantiated at both `Stage.pure` (`none; none`) and
  `{State; E}` (`poly_apply_pure_and_effectful`)
- Pure `provide`, `try`, and `await` with empty residual rows
  (`pure_provide_and_try`)
- `Layer.succeed` with `ServiceImplIn ri S` (`ri ⊆ IO`) blocking `IO` leakage
  into `Stage.pure` and `{State}` (`layer_succeed_no_io_leak`)
- Unified `mut s` + `passes r` algebra (`local_state_passes_unified`)
-/

namespace Flick.UnifiedEffects

variable {G : USig}

/-- Polymorphic `apply : ∀ a b r e. (a ->{r; e} b) -> a ->{r; e} b` bound via
`letGen` can be called BOTH with a pure callback at `Stage.pure` (empty row
instantiation) AND with a `{State; E}` callback at `⟨Row.state, Row.svc E⟩`. -/
theorem poly_apply_pure_and_effectful (E : Name) (hE : G.errPayload E = some (.base .int)) :
    let applyTm : UTm := .lam (.lam (.app (.var 1) (.var 0)))
    let pureCall : UTm := .letGen applyTm (.app (.app (.var 0) (.lam (.var 0))) (.lit (.int 42)))
    let effCall : UTm := .letGen applyTm (.app (.app (.var 0) (.lam (.raise E (.var 0)))) (.lit (.int 42)))
    UTyp G [] [] pureCall (.base .int) Stage.pure ∧
    UTyp G [] [] effCall (.base .int) ⟨Row.state, Row.svc E⟩ := by
  let applySch : UScheme :=
    .poly (.arrow (.arrow (.tvar 0) ⟨.var 0, .var 1⟩ (.tvar 1)) Stage.pure
      (.arrow (.tvar 0) ⟨.var 0, .var 1⟩ (.tvar 1)))
  have happly : ∀ σt σr, UTyp G [] [] (.lam (.lam (.app (.var 1) (.var 0)))) (applySch.inst σt σr) Stage.pure := by
    intro σt σr
    refine .lam (.lam ?_)
    exact .app (.var (i := 1) (s := .mono _) (σt := σt) (σr := σr) rfl)
      (.var (i := 0) (s := .mono _) (σt := σt) (σr := σr) rfl) (Stage.le_refl _)
  constructor
  · refine .letGen (s := applySch) happly ?_
    have hinst : applySch.inst (fun _ => .base .int) (fun _ => Row.none) =
        .arrow (.arrow (.base .int) Stage.pure (.base .int)) Stage.pure
          (.arrow (.base .int) Stage.pure (.base .int)) := by
      simp [applySch, UScheme.inst, UTy.subst, Stage.subst, Stage.pure, Row.subst_none, Row.subst_var]
    have hvar : UTyp G [] [applySch] (.var 0)
        (.arrow (.arrow (.base .int) Stage.pure (.base .int)) Stage.pure
          (.arrow (.base .int) Stage.pure (.base .int))) Stage.pure :=
      hinst ▸ UTyp.var (i := 0) (s := applySch) (σt := fun _ => .base .int) (σr := fun _ => Row.none) rfl
    have hid : UTyp G [] [applySch] (.lam (.var 0)) (.arrow (.base .int) Stage.pure (.base .int)) Stage.pure :=
      .lam (.var (i := 0) (s := .mono (.base .int)) (σt := UTy.tvar) (σr := Row.var) rfl)
    exact .app (.app hvar hid (Stage.le_refl _)) .lit (Stage.le_refl _)
  · refine .letGen (s := applySch) happly ?_
    let φe : Stage := ⟨Row.state, Row.svc E⟩
    let σr : Nat → Row := fun n => match n with | 0 => Row.state | _ => Row.svc E
    have hinst : applySch.inst (fun _ => .base .int) σr =
        .arrow (.arrow (.base .int) φe (.base .int)) Stage.pure
          (.arrow (.base .int) φe (.base .int)) := by
      simp [applySch, φe, σr, UScheme.inst, UTy.subst, Stage.subst, Stage.pure, Row.subst_none, Row.subst_var]
    have hvar : UTyp G [] [applySch] (.var 0)
        (.arrow (.arrow (.base .int) φe (.base .int)) Stage.pure
          (.arrow (.base .int) φe (.base .int))) φe :=
      hinst ▸ UTyp.var (i := 0) (s := applySch) (σt := fun _ => .base .int) (σr := σr) rfl
    have hfn : UTyp G [] [applySch] (.lam (.raise E (.var 0))) (.arrow (.base .int) φe (.base .int)) φe :=
      .lam (.raise hE (.var (i := 0) (s := .mono (.base .int)) (σt := UTy.tvar) (σr := Row.var) rfl) (Row.sub_refl _))
    exact .app (.app hvar hfn (Stage.pure_le _)) .lit (Stage.le_refl _)

/-- Under unified effects, `provide`, `try`, and `await` with empty residual rows
type at `Stage.pure` and evaluate using only `.pure` steps. -/
theorem pure_provide_and_try (S E : Name)
    (hS : G.svcOp S = some (.base .int, .base .int))
    (hE : G.errPayload E = some (.base .int))
    (roots : URoots) :
    let eProv : UTm := .provide S (.lam (.var 0)) (.perform S (.lit (.int 42)))
    let eTry : UTm := .try_ E (.raise E (.lit (.int 42))) (.lam (.var 0))
    let eAwait : UTm := .await (.task (.lit (.int 42)))
    UTyp G [] [] eProv (.base .int) Stage.pure ∧
    UTyp G [] [] eTry (.base .int) Stage.pure ∧
    UTyp G [] [] eAwait (.base .int) Stage.pure ∧
    USteps roots (· = .pure) [] eProv [] (.lit (.int 42)) ∧
    USteps roots (· = .pure) [] eTry [] (.lit (.int 42)) ∧
    USteps roots (· = .pure) [] eAwait [] (.lit (.int 42)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact .provide hS (.lam (.var (i := 0) (s := .mono (.base .int)) (σt := UTy.tvar) (σr := Row.var) rfl))
      (Row.none_sub _) (.perform hS .lit (Row.sub_union_left _ _))
  · exact .try_ hE (.raise hE .lit (Row.sub_union_left _ _))
      (.lam (.var (i := 0) (s := .mono (.base .int)) (σt := UTy.tvar) (σr := Row.var) rfl))
  · exact .await (.task .lit) (Stage.le_refl _)
  · refine .step (.head (E := []) (fun _ h => nomatch h)
      (.provideHandle (Ei := []) .lam (fun _ h => nomatch h) (fun _ h => nomatch h) .lit)) rfl ?_
    refine .step (.head (E := [.provideBody S (.lam (.var 0))])
      (fun F hF => by cases List.mem_singleton.mp hF; exact .lam) (.beta .lit)) rfl ?_
    exact .step (.head (E := []) (fun _ h => nomatch h) (.provideVal .lam .lit)) rfl .refl
  · refine .step (.head (E := []) (fun _ h => nomatch h) (.tryCatch .lit)) rfl ?_
    exact .step (.head (E := []) (fun _ h => nomatch h) (.beta .lit)) rfl .refl
  · exact .step (.head (E := []) (fun _ h => nomatch h) .awaitV) rfl .refl

/-- `Layer.succeed` preserves `T2a`: a pure mock layer can be provided at
`Stage.pure`, whereas an `IO` layer cannot be provided at `Stage.pure` or
`{State}`. -/
theorem layer_succeed_no_io_leak (S : Name)
    (hS : G.svcOp S = some (.base .int, .base .int)) :
    let pureMock : UTm := .provideLayer (.layerSucceed S (.lam (.var 0))) (.perform S (.lit (.int 1)))
    let ioLive : UTm := .provideLayer (.layerSucceed S (.lam (.hostOp (.var 0)))) (.perform S (.lit (.int 1)))
    UTyp G [] [] pureMock (.base .int) Stage.pure ∧
    (¬ UTyp G [] [] ioLive (.base .int) Stage.pure) ∧
    (¬ UTyp G [] [] ioLive (.base .int) ⟨Row.state, Row.none⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · exact .provideLayer hS
      (.layerSucceed hS (.lam (.var (i := 0) (s := .mono (.base .int)) (σt := UTy.tvar) (σr := Row.var) rfl)) (Row.none_sub _))
      (Row.none_sub _) (.perform hS .lit (Row.sub_union_left _ _))
  · intro h
    obtain ⟨S', a, b, ri, hS', hl, hri, _⟩ := inv_provideLayer h
    obtain ⟨a', b', ri', hS'', hle, hi, _⟩ := inv_layerSucceed hl
    obtain ⟨ri₂, _, _, heq, hriSub, _, _⟩ := hle.inv_layer
    cases heq
    obtain ⟨_, _, _, heq2, hb⟩ := inv_lam hi
    cases heq2
    obtain ⟨_, _, hio⟩ := inv_hostOp hb
    exact hri _ (hriSub _ (hio _ (.inr (.inr rfl))))
  · intro h
    obtain ⟨S', a, b, ri, hS', hl, hri, _⟩ := inv_provideLayer h
    obtain ⟨a', b', ri', hS'', hle, hi, _⟩ := inv_layerSucceed hl
    obtain ⟨ri₂, _, _, heq, hriSub, _, _⟩ := hle.inv_layer
    cases heq
    obtain ⟨_, _, _, heq2, hb⟩ := inv_lam hi
    cases heq2
    obtain ⟨_, _, hio⟩ := inv_hostOp hb
    rcases hri _ (hriSub _ (hio _ (.inr (.inr rfl)))) with h1 | h2
    · cases h1
    · cases h2

/-! ## Unified local-state (`mut s` + `passes r`) algebra -/

/-- Unified effect atoms for scoped `mut s` and `passes r`: no separate opaque
`runtime` atom — empty list `[]` IS pure, while `alloc`/`state`/`io` are
explicit and survive `mut s` discharge. -/
inductive ULocalEff where
  | mutS (region : Nat)
  | alloc
  | state
  | io
  | svc (id : Nat)
  | error (tag : Nat)
  | call (row : Nat)
  deriving DecidableEq

def dischargeMut (s : Nat) (es : List ULocalEff) : List ULocalEff :=
  es.filter (· != .mutS s)

def instCall (r : Nat) (rs : List ULocalEff) : List ULocalEff → List ULocalEff
  | [] => []
  | x :: rest => (if x = .call r then rs else [x]) ++ instCall r rs rest

/-- Under unified effects, a `passes r` function instantiated with a pure
callback (`[]`) and no unhandled errors is completely pure (`[]`), instantiated
with `[.mutS s]` discharges cleanly to `[]`, while `alloc`/`state`/`io` survive
both instantiation and `mut s` discharge. -/
theorem local_state_passes_unified (r s : Nat) (body : List ULocalEff) :
    ((∀ x ∈ body, x = .call r) →
      instCall r [] body = [] ∧ dischargeMut s (instCall r [.mutS s] body) = []) ∧
    (∀ (k : ULocalEff), (k = .alloc ∨ k = .state ∨ k = .io) →
      k ∈ body → ∀ rs, k ∈ dischargeMut s (instCall r rs body)) := by
  constructor
  · intro hp
    constructor
    · induction body with
      | nil => rfl
      | cons y rest ih =>
        have hy : y = .call r := hp y List.mem_cons_self
        subst hy
        simpa [instCall] using ih (fun z hz => hp z (List.mem_cons_of_mem _ hz))
    · induction body with
      | nil => rfl
      | cons y rest ih =>
        have hy : y = .call r := hp y List.mem_cons_self
        subst hy
        simpa [instCall, dischargeMut] using ih (fun z hz => hp z (List.mem_cons_of_mem _ hz))
  · intro k hk hmem rs
    have hin : k ∈ instCall r rs body := by
      induction body with
      | nil => cases hmem
      | cons y rest ih =>
        simp only [instCall, List.mem_append]
        rcases List.mem_cons.mp hmem with rfl | hrest
        · left
          have hne : k ≠ .call r := by rcases hk with rfl | rfl | rfl <;> intro hc <;> cases hc
          simp [hne]
        · right; exact ih hrest
    have hnem : (k != .mutS s) = true := by rcases hk with rfl | rfl | rfl <;> rfl
    exact List.mem_filter.mpr ⟨hin, hnem⟩

end Flick.UnifiedEffects
