import Formal.Elab.Hyp

/-!
# Quantified superclass elaboration: syntax, closure, entailment, equivalence, and strict policy

Conservative extension of `Formal/Elab/Syntax.lean` for quantified superclass constraints
`∀ α₀ … α_{k-1}. P̄ ⇒ H` (`docs/formal/elaboration.md` §4.2, issue #1976).

- `QSpec`: de Bruijn quantified constraint scheme (`0 … k-1` bound; `n + k` free scope vars).
- `SuperDecl`: either a plain superclass `S` or a quantified superclass `QSpec`.
- `QDict`: dictionary terms extended with `lam n b` (`Dict::Lambda` / `lamsC n`).
- `QPath`: structured transitive closure path (`base`, `super`, `quant`) evaluating to direct
  `qapps`/`.slot` evidence without spurious wrapper lambdas.
- `QClo`, `QCloQ`: atomic and transitive quantified superclass closure of `Δ`
  (covering plain-to-quantified, quantified-to-plain, and quantified-to-quantified projections).
- `QEnt`, `StrictQEnt`: declarative quantified entailment and strict overlap-rejection entailment
  (rejecting distinct quant-vs-quant, quant-vs-global, and quant-vs-structural overlaps rather
  than applying an arbitrary tie-breaker).
- `QRed`, `QRedStar`, `QEqv`: operational beta/slot normalization vs semantic dictionary
  equivalence.
-/

namespace Flick.Elab

/-- A quantified constraint specification `∀ α₀ … α_{k-1}. premises ⇒ head`.
Bound type variables are de Bruijn indices `0 … k-1`; outer/free variables
(such as enclosing class parameters before instantiation) are shifted by `k`. -/
structure QSpec where
  k : Nat
  premises : List Cn
  head : Cn
  deriving DecidableEq

/-- A superclass declaration on a class: either plain `S` or quantified `∀ᾱ. P̄ ⇒ H`. -/
inductive SuperDecl where
  | plain (sup : Cn)
  | quant (spec : QSpec)
  deriving DecidableEq

/-- Rename type variables inside a constraint. -/
def Cn.ren (ξ : Nat → Nat) (c : Cn) : Cn :=
  ⟨c.cls, c.args.map (·.ren ξ)⟩

/-- Instantiate the `k` bound type variables `0 … k-1` by `ts 0 … ts (k-1)` and shift
outer free variables `n + k` back down to `n`. -/
def instQ (k : Nat) (ts : Nat → Ty) : Nat → Ty :=
  fun n => if n < k then ts n else .var (n - k)

/-- Combined substitution for a quantified instance slot with `k` bound variables:
maps bound variables `0 … k-1` to `ts` and shifted outer variables `n + k` to `σ n`. -/
def quantSubst (k : Nat) (ts σ : Nat → Ty) : Nat → Ty :=
  fun n => if n < k then ts n else σ (n - k)

/-- Capture-avoiding substitution of outer free variables in a `QSpec`. -/
def QSpec.subst (θ : Nat → Ty) (qs : QSpec) : QSpec :=
  ⟨qs.k, qs.premises.map (·.subst (liftTy qs.k θ)), qs.head.subst (liftTy qs.k θ)⟩

/-- Instantiate a `QSpec`'s bound variables `0 … qs.k - 1` using `ts`. -/
def QSpec.instPremises (qs : QSpec) (ts : Nat → Ty) : List Cn :=
  qs.premises.map (·.subst (instQ qs.k ts))

/-- Instantiate a `QSpec`'s head at `ts`. -/
def QSpec.instHead (qs : QSpec) (ts : Nat → Ty) : Cn :=
  qs.head.subst (instQ qs.k ts)

/-- Capture-avoiding composition of an outer quantified spec `qs₁` with an inner quantified
superclass `qs₂` of `qs₁.head`. Bound indices `0 … qs₂.k - 1` are the inner binders,
`qs₂.k … qs₂.k + qs₁.k - 1` are the outer binders, and `qs₂.k + qs₁.k …` are free variables. -/
def QSpec.compose (qs₁ qs₂ : QSpec) : QSpec :=
  ⟨qs₂.k + qs₁.k, qs₁.premises.map (Cn.ren (· + qs₂.k)) ++ qs₂.premises, qs₂.head⟩

/-- Dictionary terms with `n`-ary dictionary lambda (`Dict::Lambda` / `lamsC n`) and
binary dictionary application (`Dict::Apply` / `appsC`). -/
inductive QDict where
  | var (k : Nat)
  | slot (d : QDict) (i : Nat)
  | inst (I : Nat)
  | strct (C : Nat) (τ : Ty)
  | prim (p : Nat) (q : Cn)
  | ap (d e : QDict)
  | lam (n : Nat) (body : QDict)
  deriving DecidableEq

/-- Embed a plain `Dict` into `QDict`. -/
def Dict.toQDict : Dict → QDict
  | .var k => .var k
  | .slot d i => .slot d.toQDict i
  | .inst I => .inst I
  | .strct C τ => .strct C τ
  | .prim p q => .prim p q
  | .ap d e => .ap d.toQDict e.toQDict

/-- Left-associated dictionary application spine `f d₁ … dₙ`. -/
def qapps (f : QDict) (ds : List QDict) : QDict :=
  ds.foldl .ap f

/-- Rename dictionary variables under binders using `liftN`. -/
def QDict.ren (ξ : Nat → Nat) : QDict → QDict
  | .var k => .var (ξ k)
  | .slot d i => .slot (d.ren ξ) i
  | .inst I => .inst I
  | .strct C τ => .strct C τ
  | .prim p q => .prim p q
  | .ap d e => .ap (d.ren ξ) (e.ren ξ)
  | .lam n b => .lam n (b.ren (liftN n ξ))

/-- Lift a dictionary substitution past `n` dictionary lambda binders (capture-avoiding). -/
def liftD (n : Nat) (ρ : Nat → QDict) : Nat → QDict :=
  fun k => if k < n then .var k else (ρ (k - n)).ren (· + n)

/-- Capture-avoiding parallel dictionary substitution. -/
def QDict.subst (ρ : Nat → QDict) : QDict → QDict
  | .var k => ρ k
  | .slot d i => .slot (d.subst ρ) i
  | .inst I => .inst I
  | .strct C τ => .strct C τ
  | .prim p q => .prim p q
  | .ap d e => .ap (d.subst ρ) (e.subst ρ)
  | .lam n b => .lam n (b.subst (liftD n ρ))

/-- Dictionary variable `k` occurs free in `d`. -/
def QDict.Occ (k : Nat) : QDict → Prop
  | .var j => j = k
  | .slot d _ => d.Occ k
  | .inst _ | .strct _ _ | .prim _ _ => False
  | .ap d e => d.Occ k ∨ e.Occ k
  | .lam n b => b.Occ (k + n)

/-- Instance `J` is referenced syntactically inside `d`. -/
def QDict.UsesInst (J : Nat) : QDict → Prop
  | .var _ | .strct _ _ | .prim _ _ => False
  | .inst I => I = J
  | .slot d _ => d.UsesInst J
  | .ap d e => d.UsesInst J ∨ e.UsesInst J
  | .lam _ b => b.UsesInst J

/-- Argument substitution for an instance's context `δ₀, δ₁, …`. -/
def argsQ (ds : List QDict) : Nat → QDict :=
  fun k => ds.getD k (.var 0)

/-- Instantiate `es.length` dictionary lambda binders with `es`, shifting outer variables down. -/
def dinst (es : List QDict) : Nat → QDict :=
  fun k => if h : k < es.length then es[k] else .var (k - es.length)

/-- Combine `es` (for `0 … es.length - 1`) with an outer substitution `ρ` (for `k + es.length`). -/
def appendD (es : List QDict) (ρ : Nat → QDict) : Nat → QDict :=
  fun k => if h : k < es.length then es[k] else ρ (k - es.length)

/-- A structured quantified superclass evidence path from `Δ`:
- `base d i n`: project quantified slot `i` from atomic `d` and apply `n` premise dictionaries;
- `super p i`: project plain superclass slot `i` from the result of `p`;
- `quant p i n₁ n₂`: evaluate `p` on the first `n₁` premises, project quantified slot `i`,
  and apply the remaining `n₂` premises. -/
inductive QPath where
  | base (d : QDict) (i : Nat) (n : Nat)
  | super (p : QPath) (i : Nat)
  | quant (p : QPath) (i : Nat) (n₁ n₂ : Nat)
  deriving DecidableEq

/-- Evaluate a `QPath` on solved premise dictionaries `es`. -/
def QPath.eval : QPath → List QDict → QDict
  | .base d i _, es => qapps (.slot d i) es
  | .super p i, es => .slot (p.eval es) i
  | .quant p i n₁ _, es => qapps (.slot (p.eval (es.take n₁)) i) (es.drop n₁)

/-- Substitute dictionary variables inside a `QPath`. -/
def QPath.subst (ρ : Nat → QDict) : QPath → QPath
  | .base d i n => .base (d.subst ρ) i n
  | .super p i => .super (p.subst ρ) i
  | .quant p i n₁ n₂ => .quant (p.subst ρ) i n₁ n₂

/-- Total number of premise dictionaries expected by a `QPath`. -/
def QPath.arity : QPath → Nat
  | .base _ _ n => n
  | .super p _ => p.arity
  | .quant _ _ n₁ n₂ => n₁ + n₂

/-- Bound dictionary variables `[.var off, .var (off + 1), …, .var (off + count - 1)]`. -/
def bvars (off count : Nat) : List QDict :=
  (List.range count).map fun j => .var (off + j)

/-- Convert a `QPath` into an explicit `QDict.lam` abstraction of arity `p.arity`. -/
def QPath.toLam (p : QPath) : QDict :=
  .lam p.arity ((p.subst fun k => .var (k + p.arity)).eval (bvars 0 p.arity))

/-- An instance `instance ctx ⇒ C head` with its plain and quantified superclass slot bodies. -/
structure QInst where
  cls : Nat
  head : List Ty
  ctx : List Cn
  slots : List QDict

/-- Embed a plain `Inst` into `QInst`. -/
def Inst.toQInst (ins : Inst) : QInst where
  cls := ins.cls
  head := ins.head
  ctx := ins.ctx
  slots := ins.slots.map Dict.toQDict

/-- A program with both plain and quantified superclass declarations. -/
structure QProg where
  supers : Nat → List SuperDecl
  insts : Nat → Option QInst
  structC : Nat → Bool
  fields : Ty → Option (List Ty)
  primC : Nat → Bool
  prims : Cn → Option Nat
  dataVar : Nat → Nat → Variance := fun _ _ => .inv
  clsVar : Nat → Nat → Variance := fun _ _ => .inv

/-- Projection of variance and compiler-class metadata onto `Prog` so `Cn.Serves` and
all existing variance lemmas from `Formal/Elab/Variance/` apply directly without duplication. -/
def QProg.asVarEnv (P : QProg) : Prog where
  supers _ := []
  insts _ := none
  structC := P.structC
  fields := P.fields
  primC := P.primC
  prims := P.prims
  methods _ := none
  consts _ := none
  ctors _ := none
  dataVar := P.dataVar
  clsVar := P.clsVar

/-- Conservative embedding of a plain `Prog` into `QProg`. -/
def Prog.toQProg (P : Prog) : QProg where
  supers C := (P.supers C).map SuperDecl.plain
  insts I := (P.insts I).map Inst.toQInst
  structC := P.structC
  fields := P.fields
  primC := P.primC
  prims := P.prims
  dataVar := P.dataVar
  clsVar := P.clsVar

/-- `H` serves `Q` under `P`'s inferred data and class variances (identical to `Cn.Serves`). -/
abbrev QServes (P : QProg) (Q H : Cn) : Prop :=
  Cn.Serves P.asVarEnv Q H

/-- The `i`-th plain superclass of `Q = C τ̄`, instantiated at `Q.args`. -/
def QProg.plainSuper (P : QProg) (Q : Cn) (i : Nat) : Option Cn :=
  match (P.supers Q.cls)[i]? with
  | some (.plain S₀) => some (S₀.subst (params Q.args))
  | _ => none

/-- The `i`-th quantified superclass of `Q = C τ̄`, capture-avoidingly instantiated at `Q.args`. -/
def QProg.quantSuper (P : QProg) (Q : Cn) (i : Nat) : Option QSpec :=
  match (P.supers Q.cls)[i]? with
  | some (.quant qs₀) => some (qs₀.subst (params Q.args))
  | _ => none

end Flick.Elab
