import Formal.UnifiedEffects.Rows

/-!
# Unified-effect core calculus (`#2275` / ERGO-05)

Syntax, operational semantics (with step labels `pure`, `alloc`, `state`, `io`,
`root S`), subtyping (`ULe`), and typing (`UTyp`) where `a ->{none; none} b`
and `a -> b` are definitionally the same type, while `Ref`, `lazy`/`force`, and
impure `foreign` calls carry explicit `Alloc ⊆ State ⊆ IO` requirements.
-/

namespace Flick.UnifiedEffects

inductive Base where
  | unit
  | bool
  | int
  deriving DecidableEq, Repr

inductive Lit where
  | unit
  | bool (b : Bool)
  | int (n : Int)
  deriving DecidableEq, Repr

def Lit.base : Lit → Base
  | .unit => .unit
  | .bool _ => .bool
  | .int _ => .int

/-- Types of the unified-effect core calculus. Type variables (`tvar`) and row
variables (`Row.var`) are instantiated by parallel substitutions `(σt, σr)`. -/
inductive UTy where
  | base (b : Base)
  | tvar (n : Nat)
  | arrow (a : UTy) (φ : Stage) (b : UTy)
  | ref (t : UTy)
  | eff (r e : Row) (t : UTy)
  | lazy (r e : Row) (t : UTy)
  | layer (ri e ro : Row)

/-- **Definitional identity of pure and empty-row arrows.** -/
theorem arrow_empty_eq_pure (a b : UTy) :
    UTy.arrow a (Stage.rt Row.none Row.none) b = UTy.arrow a Stage.pure b := rfl

/-- Parallel substitution of type variables and row variables. -/
def UTy.subst (σt : Nat → UTy) (σr : Nat → Row) : UTy → UTy
  | .base b => .base b
  | .tvar n => σt n
  | .arrow a φ b => .arrow (a.subst σt σr) (φ.subst σr) (b.subst σt σr)
  | .ref t => .ref (t.subst σt σr)
  | .eff r e t => .eff (Row.subst σr r) (Row.subst σr e) (t.subst σt σr)
  | .lazy r e t => .lazy (Row.subst σr r) (Row.subst σr e) (t.subst σt σr)
  | .layer ri e ro => .layer (Row.subst σr ri) (Row.subst σr e) (Row.subst σr ro)

/-- A type scheme: either a monomorphic binder (`mono t`, no variables
instantiated) or a polymorphic binder (`poly body`, quantified over type and
row variables). -/
inductive UScheme where
  | mono (t : UTy)
  | poly (body : UTy)

def UScheme.inst (s : UScheme) (σt : Nat → UTy) (σr : Nat → Row) : UTy :=
  match s with
  | .mono t => t
  | .poly b => b.subst σt σr

/-- Service and error signatures for declared user services and errors. -/
structure USig where
  svcOp : Name → Option (UTy × UTy)
  errPayload : Name → Option UTy

/-- Terms of the unified-effect core calculus (de Bruijn indices for locals). -/
inductive UTm where
  | var (i : Nat)
  | lit (l : Lit)
  | lam (b : UTm)
  | app (f e : UTm)
  | let_ (e b : UTm)
  | letGen (e b : UTm)
  | loc (l : Nat)
  | refMake (e : UTm)
  | refGet (e : UTm)
  | refSet (r v : UTm)
  | task (e : UTm)
  | await (e : UTm)
  | lazy (e : UTm)
  | force (e : UTm)
  | settle (l : Nat) (e : UTm)
  | raise (E : Name) (e : UTm)
  | try_ (E : Name) (body h : UTm)
  | perform (S : Name) (e : UTm)
  | provide (S : Name) (impl body : UTm)
  | hostOp (e : UTm)
  | layerSucceed (S : Name) (impl : UTm)
  | layerVal (S : Name) (impl : UTm)
  | provideLayer (layer body : UTm)

/-- Values of the unified-effect core calculus. -/
inductive UVal : UTm → Prop where
  | lit {l} : UVal (.lit l)
  | lam {b} : UVal (.lam b)
  | loc {l} : UVal (.loc l)
  | task {e} : UVal (.task e)
  | layerVal {S impl} : UVal impl → UVal (.layerVal S impl)

def UTm.rename (ξ : Nat → Nat) : UTm → UTm
  | .var i => .var (ξ i)
  | .lit l => .lit l
  | .lam b => .lam (b.rename fun i => match i with | 0 => 0 | n + 1 => ξ n + 1)
  | .app f e => .app (f.rename ξ) (e.rename ξ)
  | .let_ e b => .let_ (e.rename ξ) (b.rename fun i => match i with | 0 => 0 | n + 1 => ξ n + 1)
  | .letGen e b => .letGen (e.rename ξ) (b.rename fun i => match i with | 0 => 0 | n + 1 => ξ n + 1)
  | .loc l => .loc l
  | .refMake e => .refMake (e.rename ξ)
  | .refGet e => .refGet (e.rename ξ)
  | .refSet r v => .refSet (r.rename ξ) (v.rename ξ)
  | .task e => .task (e.rename ξ)
  | .await e => .await (e.rename ξ)
  | .lazy e => .lazy (e.rename ξ)
  | .force e => .force (e.rename ξ)
  | .settle l e => .settle l (e.rename ξ)
  | .raise E e => .raise E (e.rename ξ)
  | .try_ E body h => .try_ E (body.rename ξ) (h.rename ξ)
  | .perform S e => .perform S (e.rename ξ)
  | .provide S impl body => .provide S (impl.rename ξ) (body.rename ξ)
  | .hostOp e => .hostOp (e.rename ξ)
  | .layerSucceed S impl => .layerSucceed S (impl.rename ξ)
  | .layerVal S impl => .layerVal S (impl.rename ξ)
  | .provideLayer layer body => .provideLayer (layer.rename ξ) (body.rename ξ)

def liftSub (σ : Nat → UTm) : Nat → UTm
  | 0 => .var 0
  | n + 1 => (σ n).rename (· + 1)

def UTm.subst (σ : Nat → UTm) : UTm → UTm
  | .var i => σ i
  | .lit l => .lit l
  | .lam b => .lam (b.subst (liftSub σ))
  | .app f e => .app (f.subst σ) (e.subst σ)
  | .let_ e b => .let_ (e.subst σ) (b.subst (liftSub σ))
  | .letGen e b => .letGen (e.subst σ) (b.subst (liftSub σ))
  | .loc l => .loc l
  | .refMake e => .refMake (e.subst σ)
  | .refGet e => .refGet (e.subst σ)
  | .refSet r v => .refSet (r.subst σ) (v.subst σ)
  | .task e => .task (e.subst σ)
  | .await e => .await (e.subst σ)
  | .lazy e => .lazy (e.subst σ)
  | .force e => .force (e.subst σ)
  | .settle l e => .settle l (e.subst σ)
  | .raise E e => .raise E (e.subst σ)
  | .try_ E body h => .try_ E (body.subst σ) (h.subst σ)
  | .perform S e => .perform S (e.subst σ)
  | .provide S impl body => .provide S (impl.subst σ) (body.subst σ)
  | .hostOp e => .hostOp (e.subst σ)
  | .layerSucceed S impl => .layerSucceed S (impl.subst σ)
  | .layerVal S impl => .layerVal S (impl.subst σ)
  | .provideLayer layer body => .provideLayer (layer.subst σ) (body.subst σ)

/-- Substitute index 0 with `v`, shifting higher indices down by 1. -/
def subst0 (v : UTm) : Nat → UTm
  | 0 => v
  | n + 1 => .var n

/-- Heap cell: either a mutable `Ref` cell or a `Lazy` cell. -/
inductive Cell where
  | refVal (v : UTm)
  | lazyPending (e : UTm)
  | lazyRunning (e : UTm)
  | lazyDone (v : UTm)

/-- Store typing entry distinguishing `Ref` locations from `Lazy` locations. -/
inductive CellTy where
  | ref (t : UTy)
  | lazy (r e : Row) (t : UTy)

/-- Observable step labels separating pure evaluation from `Alloc`, `State`,
`IO`, and unhandled user service operations. -/
inductive ULbl where
  | pure
  | alloc
  | state
  | io
  | root (s : Name)
  deriving DecidableEq, Repr

/-- Root provider environment: user service handlers and the host `IO` primitive. -/
structure URoots where
  svc : Name → Option UTm
  host : UTm → UTm

/-- Call-by-value evaluation frames. -/
inductive UFrame where
  | appL (e : UTm)
  | appR (f : UTm)
  | let_ (b : UTm)
  | letGen (b : UTm)
  | refMake
  | refGet
  | refSetL (v : UTm)
  | refSetR (r : UTm)
  | await
  | force
  | settle (n : Nat)
  | raise (E : Name)
  | try_ (E : Name) (h : UTm)
  | perform (S : Name)
  | provideImpl (S : Name) (body : UTm)
  | provideBody (S : Name) (impl : UTm)
  | hostOp
  | layerSucceed (S : Name)
  | provideLayer (body : UTm)

def UFrame.ok : UFrame → Prop
  | .appR f => UVal f
  | .refSetR r => UVal r
  | .provideBody _ impl => UVal impl
  | _ => True

def UFrame.plug (F : UFrame) (x : UTm) : UTm :=
  match F with
  | .appL e => .app x e
  | .appR f => .app f x
  | .let_ b => .let_ x b
  | .letGen b => .letGen x b
  | .refMake => .refMake x
  | .refGet => .refGet x
  | .refSetL v => .refSet x v
  | .refSetR r => .refSet r x
  | .await => .await x
  | .force => .force x
  | .settle n => .settle n x
  | .raise E => .raise E x
  | .try_ E h => .try_ E x h
  | .perform S => .perform S x
  | .provideImpl S body => .provide S x body
  | .provideBody S impl => .provide S impl x
  | .hostOp => .hostOp x
  | .layerSucceed S => .layerSucceed S x
  | .provideLayer body => .provideLayer x body

def UFrame.isTry : UFrame → Bool
  | .try_ _ _ => true
  | _ => false

def UFrame.handles (S : Name) : UFrame → Bool
  | .provideBody S' _ => S == S'
  | _ => false

def UFrame.isSettle : UFrame → Bool
  | .settle _ => true
  | _ => false

def plugE : List UFrame → UTm → UTm
  | [], e => e
  | F :: E, e => plugE E (F.plug e)

def OkE (E : List UFrame) : Prop := ∀ F ∈ E, F.ok

/-- Head reduction rules with explicit effect labels. Pure head steps never
modify the store (`μ' = μ`), including `await (task e)`, `try` handling an
error, and `provide` answering a user service. -/
inductive UHead (roots : URoots) : ULbl → List Cell → UTm → List Cell → UTm → Prop where
  | beta {μ b v} : UVal v → UHead roots .pure μ (.app (.lam b) v) μ (b.subst (subst0 v))
  | letVal {μ v b} : UVal v → UHead roots .pure μ (.let_ v b) μ (b.subst (subst0 v))
  | letGenVal {μ v b} : UVal v → UHead roots .pure μ (.letGen v b) μ (b.subst (subst0 v))
  -- `Ref`: `Alloc` / `State`
  | refMakeV {μ v} : UVal v →
      UHead roots .alloc μ (.refMake v) (μ ++ [.refVal v]) (.loc μ.length)
  | refGetV {μ n v} : μ[n]? = some (.refVal v) →
      UHead roots .state μ (.refGet (.loc n)) μ v
  | refSetV {μ n v} : UVal v → n < μ.length → (∃ w, μ[n]? = some (.refVal w)) →
      UHead roots .state μ (.refSet (.loc n) v) (μ.set n (.refVal v)) (.lit .unit)
  -- `task` / `await`: pure unwrapping
  | awaitV {μ e} : UHead roots .pure μ (.await (.task e)) μ e
  -- `lazy` / `force` / `settle`: `Alloc` / `State`
  | lazyV {μ e} : UHead roots .alloc μ (.lazy e) (μ ++ [.lazyPending e]) (.loc μ.length)
  | forcePending {μ n e} : μ[n]? = some (.lazyPending e) →
      UHead roots .state μ (.force (.loc n)) (μ.set n (.lazyRunning e)) (.settle n e)
  | forceDone {μ n v} : μ[n]? = some (.lazyDone v) →
      UHead roots .state μ (.force (.loc n)) μ v
  | settleV {μ n v} : UVal v → n < μ.length →
      UHead roots .state μ (.settle n v) (μ.set n (.lazyDone v)) v
  | settleRaise {μ n E v} : UVal v → n < μ.length →
      UHead roots .state μ (.settle n (.raise E v)) (μ.set n (.lazyPending (.raise E v))) (.raise E v)
  -- `try` / `raise`: pure error handling and propagation
  | tryVal {μ E v h} : UVal v → UHead roots .pure μ (.try_ E v h) μ v
  | tryCatch {μ E v h} : UVal v → UHead roots .pure μ (.try_ E (.raise E v) h) μ (.app h v)
  | tryPass {μ E E' v h} : E ≠ E' → UVal v →
      UHead roots .pure μ (.try_ E (.raise E' v) h) μ (.raise E' v)
  | raiseFrame {μ} {F : UFrame} {E v} : F.ok → F.isTry = false → F.isSettle = false → UVal v →
      UHead roots .pure μ (F.plug (.raise E v)) μ (.raise E v)
  -- `provide` / `layer` / `perform`
  | provideVal {μ S impl v} : UVal impl → UVal v →
      UHead roots .pure μ (.provide S impl v) μ v
  | provideHandle {μ S impl} {Ei : List UFrame} {v} : UVal impl → OkE Ei →
      (∀ F ∈ Ei, F.handles S = false) → UVal v →
      UHead roots .pure μ (.provide S impl (plugE Ei (.perform S v))) μ
        (.provide S impl (plugE Ei (.app impl v)))
  | layerSucceedV {μ S impl} : UVal impl →
      UHead roots .pure μ (.layerSucceed S impl) μ (.layerVal S impl)
  | provideLayerV {μ S impl body} : UVal impl →
      UHead roots .pure μ (.provideLayer (.layerVal S impl) body) μ (.provide S impl body)
  -- Host / unannotated `foreign` IO call
  | hostOpV {μ v} : UVal v → UVal (roots.host v) →
      UHead roots .io μ (.hostOp v) μ (roots.host v)

/-- Contextual small-step semantics. Unhandled `perform S v` invokes `roots.svc S`
with label `.root S` only when no enclosing frame in `E` handles `S`. -/
inductive UStep (roots : URoots) : ULbl → List Cell → UTm → List Cell → UTm → Prop where
  | head {E : List UFrame} {l μ e μ' e'} : OkE E → UHead roots l μ e μ' e' →
      UStep roots l μ (plugE E e) μ' (plugE E e')
  | performRoot {E : List UFrame} {S v f μ} : OkE E → (∀ F ∈ E, F.handles S = false) →
      UVal v → roots.svc S = some f →
      UStep roots (.root S) μ (plugE E (.perform S v)) μ (plugE E (.app f v))

/-- Multi-step reduction where every step satisfies label predicate `Q`. -/
inductive USteps (roots : URoots) (Q : ULbl → Prop) :
    List Cell → UTm → List Cell → UTm → Prop where
  | refl {μ e} : USteps roots Q μ e μ e
  | step {l μ e μ₁ e₁ μ' e'} : UStep roots l μ e μ₁ e₁ → Q l →
      USteps roots Q μ₁ e₁ μ' e' → USteps roots Q μ e μ' e'

/-- Subtyping: arrows are contravariant in parameter, covariant in unified stage
and return; `Eff` and `Layer` are covariant in their rows. -/
inductive ULe : UTy → UTy → Prop where
  | refl {t} : ULe t t
  | trans {a b c} : ULe a b → ULe b c → ULe a c
  | arrow {a a' φ₁ φ₂ b b'} : ULe a' a → φ₁.le φ₂ → ULe b b' →
      ULe (.arrow a φ₁ b) (.arrow a' φ₂ b')
  | eff {r₁ r₂ e₁ e₂ t₁ t₂} : Row.Sub r₁ r₂ → Row.Sub e₁ e₂ → ULe t₁ t₂ →
      ULe (.eff r₁ e₁ t₁) (.eff r₂ e₂ t₂)
  | layer {ri₁ ri₂ e₁ e₂ ro₁ ro₂} : Row.Sub ri₁ ri₂ → Row.Sub e₁ e₂ → Row.Sub ro₂ ro₁ →
      ULe (.layer ri₁ e₁ ro₁) (.layer ri₂ e₂ ro₂)

/-- Typing rules of the unified-effect core calculus (`Ψ; Γ ⊢ e : t ! φ`). -/
inductive UTyp (G : USig) : List CellTy → List UScheme → UTm → UTy → Stage → Prop where
  | var {Ψ Γ i s σt σr φ} : Γ[i]? = some s → UTyp G Ψ Γ (.var i) (s.inst σt σr) φ
  | lit {Ψ Γ l φ} : UTyp G Ψ Γ (.lit l) (.base l.base) φ
  | lam {Ψ Γ a b t φb φ} : UTyp G Ψ (UScheme.mono a :: Γ) b t φb →
      UTyp G Ψ Γ (.lam b) (.arrow a φb t) φ
  | app {Ψ Γ f e a φf t φ} : UTyp G Ψ Γ f (.arrow a φf t) φ → UTyp G Ψ Γ e a φ → φf.le φ →
      UTyp G Ψ Γ (.app f e) t φ
  | let_ {Ψ Γ e a b t φ} : UTyp G Ψ Γ e a φ → UTyp G Ψ (UScheme.mono a :: Γ) b t φ →
      UTyp G Ψ Γ (.let_ e b) t φ
  /-- Generalization (`Let-Gen`): requires `e` to be typed at
  `Stage.pure = ⟨Row.none, Row.none⟩`, rejecting `Ref.make` (`Alloc`) and
  `lazy` (`Alloc`), while admitting pure `await`/`try`/`provide` and empty-row
  polymorphic calls. -/
  | letGen {Ψ Γ e s b t φ} : (∀ σt σr, UTyp G Ψ Γ e (s.inst σt σr) Stage.pure) →
      UTyp G Ψ (s :: Γ) b t φ →
      UTyp G Ψ Γ (.letGen e b) t φ
  | locRef {Ψ Γ n t φ} : Ψ[n]? = some (.ref t) → UTyp G Ψ Γ (.loc n) (.ref t) φ
  | locLazy {Ψ Γ n r e t φ} : Ψ[n]? = some (.lazy r e t) → UTyp G Ψ Γ (.loc n) (.lazy r e t) φ
  /-- `Ref.make` requires `Alloc` (`⊆ State ⊆ IO`). -/
  | refMake {Ψ Γ e t φ} : UTyp G Ψ Γ e t φ → Row.Sub Row.alloc φ.svc →
      UTyp G Ψ Γ (.refMake e) (.ref t) φ
  /-- `Ref.get` requires `State` (`⊆ IO`). -/
  | refGet {Ψ Γ e t φ} : UTyp G Ψ Γ e (.ref t) φ → Row.Sub Row.state φ.svc →
      UTyp G Ψ Γ (.refGet e) t φ
  /-- `Ref.set` requires `State` (`⊆ IO`). -/
  | refSet {Ψ Γ r v t φ} : UTyp G Ψ Γ r (.ref t) φ → UTyp G Ψ Γ v t φ →
      Row.Sub Row.state φ.svc →
      UTyp G Ψ Γ (.refSet r v) (.base .unit) φ
  /-- `task` is a pure value constructor. -/
  | task {Ψ Γ e t r er φ} : UTyp G Ψ Γ e t ⟨r, er⟩ →
      UTyp G Ψ Γ (.task e) (.eff r er t) φ
  /-- `await` runs the task's rows directly: pure when `r = none, er = none`. -/
  | await {Ψ Γ e r er t φ} : UTyp G Ψ Γ e (.eff r er t) φ → (Stage.rt r er).le φ →
      UTyp G Ψ Γ (.await e) t φ
  /-- `lazy` allocates a memoized cell, requiring `Alloc`. -/
  | lazy {Ψ Γ e t r er φ} : UTyp G Ψ Γ e t ⟨r, er⟩ → Row.Sub Row.alloc φ.svc →
      UTyp G Ψ Γ (.lazy e) (.lazy r er t) φ
  /-- `force` reads/mutates the cell (`State`) and runs its initializer rows. -/
  | force {Ψ Γ e r er t φ} : UTyp G Ψ Γ e (.lazy r er t) φ →
      Row.Sub Row.state φ.svc → (Stage.rt r er).le φ →
      UTyp G Ψ Γ (.force e) t φ
  | settle {Ψ Γ n e r er t φ} : Ψ[n]? = some (.lazy r er t) → UTyp G Ψ Γ e t ⟨φ.svc, er⟩ →
      Row.Sub Row.state φ.svc → Row.Sub er φ.err →
      UTyp G Ψ Γ (.settle n e) t φ
  /-- `raise E v` requires `E` in the error row. -/
  | raise {Ψ Γ E a e t φ} : G.errPayload E = some a → UTyp G Ψ Γ e a φ →
      Row.Sub (Row.svc E) φ.err →
      UTyp G Ψ Γ (.raise E e) t φ
  /-- `try E body h` discharges error `E` from `body`. -/
  | try_ {Ψ Γ E a body h t φ} : G.errPayload E = some a →
      UTyp G Ψ Γ body t ⟨φ.svc, Row.union (Row.svc E) φ.err⟩ →
      UTyp G Ψ Γ h (.arrow a φ t) φ →
      UTyp G Ψ Γ (.try_ E body h) t φ
  /-- `perform S v` requires user service `S` in the service row. -/
  | perform {Ψ Γ S a b e φ} : G.svcOp S = some (a, b) → UTyp G Ψ Γ e a φ →
      Row.Sub (Row.svc S) φ.svc →
      UTyp G Ψ Γ (.perform S e) b φ
  /-- `provide S impl body` discharges user service `S` when `impl` has ambient
  row `ri ⊆ φ.svc`. Pure when `ri = none` and `body` only needed `S`. -/
  | provide {Ψ Γ S a b ri impl body t φ} : G.svcOp S = some (a, b) →
      UTyp G Ψ Γ impl (.arrow a ⟨ri, Row.none⟩ b) φ →
      Row.Sub ri φ.svc →
      UTyp G Ψ Γ body t ⟨Row.union (Row.svc S) φ.svc, φ.err⟩ →
      UTyp G Ψ Γ (.provide S impl body) t φ
  /-- `Layer.succeed S impl` accepts `ServiceImplIn ri S` with `ri ⊆ IO` and
  produces `Layer ri none {S}`, preventing `IO` from leaking into pure stages. -/
  | layerSucceed {Ψ Γ S a b ri impl φ} : G.svcOp S = some (a, b) →
      UTyp G Ψ Γ impl (.arrow a ⟨ri, Row.none⟩ b) φ →
      Row.Sub ri Row.io →
      UTyp G Ψ Γ (.layerSucceed S impl) (.layer ri Row.none (Row.svc S)) φ
  | layerVal {Ψ Γ S a b ri impl φ} : G.svcOp S = some (a, b) → UVal impl →
      UTyp G Ψ Γ impl (.arrow a ⟨ri, Row.none⟩ b) Stage.pure →
      Row.Sub ri Row.io →
      UTyp G Ψ Γ (.layerVal S impl) (.layer ri Row.none (Row.svc S)) φ
  | provideLayer {Ψ Γ S a b ri layer body t φ} : G.svcOp S = some (a, b) →
      UTyp G Ψ Γ layer (.layer ri Row.none (Row.svc S)) φ →
      Row.Sub ri φ.svc →
      UTyp G Ψ Γ body t ⟨Row.union (Row.svc S) φ.svc, φ.err⟩ →
      UTyp G Ψ Γ (.provideLayer layer body) t φ
  /-- Unannotated host / `foreign` call requires `IO`. -/
  | hostOp {Ψ Γ e φ} : UTyp G Ψ Γ e (.base .int) φ → Row.Sub Row.io φ.svc →
      UTyp G Ψ Γ (.hostOp e) (.base .int) φ
  /-- Type and stage subsumption. -/
  | sub {Ψ Γ e t₁ t₂ φ₁ φ₂} : UTyp G Ψ Γ e t₁ φ₁ → ULe t₁ t₂ → φ₁.le φ₂ →
      UTyp G Ψ Γ e t₂ φ₂

end Flick.UnifiedEffects
