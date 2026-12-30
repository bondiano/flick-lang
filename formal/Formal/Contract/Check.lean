import Formal.Contract.Facts

/-!
# The checker of a contract's certificate

`flick-core/src/logic/contract/verify`: it runs the clauses and the body on unknown arguments and
takes one part of the certificate for each thing it must know. It searches for nothing. Here are
`split` and `arms` (`branch.rs`), `apply` and `call` (`calls.rs`), the evaluator and `checkFn`
(`mod.rs`); `Facts.lean` has what they ask of a certificate.

Rust passes each function what is to follow; here a function gives the paths it reaches, in the
same order, so the first failure is the same one. Two things differ, and each refuses more:

- `fuel` stands for Rust's budgets of steps and depth. A certificate that Rust accepts within
  its depth is accepted here with that fuel.
- An argument of a call and the result of a body are checked against the types of the contract.
  Rust relies on the type checker there.
-/

namespace Flick.Contract

open Flick.Omega

variable (K : Known)

/-! ## Branches -/

/-- One path for each constructor of the type, with unknown fields. -/
def split (id : Nat) (d : Name) (args : List Ty) (st : State) (cert : Cert) : Paths Next :=
  match K.data d with
  | none => .refuse .type
  | some decl =>
    if decl.recursive then .refuse .type else
    match cert with
    | .cases branches =>
      if branches.length = decl.ctors.length then
        Paths.each (decl.ctors.zip branches) fun ((k, ts), found, cert) =>
          if found = k then do
            let (vs, st) ← Paths.of (st.freshAll (Ty.insts decl.params args ts))
            pure (st.refine id (.data d k ts.length) vs, cert)
          else .invalid (.constructorName found k)
      else .invalid (.constructorCount branches.length decl.ctors.length)
    | _ => .invalid .constructors

/-- `if c then t else e`, where `c` has the value `v`. -/
def choose (ev : Eval) (v : Sym) (t e : Term) (env : Env) (m : Mode) (st : State) (cert : Cert) :
    Paths Out := do
  match ← Paths.of (st.formula v) with
  | .tt => ev t env m st cert
  | .ff => ev e env m st cert
  | f =>
    match cert with
    | .branch yes no =>
      .both
        (do let (st, cert) ← assume K f true st yes; ev t env m st cert)
        (do let (st, cert) ← assume K f false st no; ev e env m st cert)
    | _ => .invalid .ifBranches

/-- `u == v` by constructor. -/
def tagEq (eq : Bool) (u v : Sym) : Nat → State → Cert → Paths Out
  | 0, _, _ => .fail .exhausted
  | fuel + 1, st, cert =>
    match st.head u, st.head v with
    | .sym id (.data d args), _ | _, .sym id (.data d args) => do
      let (st, cert) ← split K id d args st cert
      tagEq eq u v fuel st cert
    | .con c _, .con d _ => pure (.bool ((c == d) == eq), st, cert)
    | _, _ => .refuse .opaque

/-- The first arm that takes `v`. -/
def arms (ev : Eval) (v : Sym) (env : Env) (m : Mode) :
    Nat → List (Pat × Term) → State → Cert → Paths Out
  | 0, _, _, _ => .fail .exhausted
  | _ + 1, [], st, cert =>
    match cert with
    | .dead l => if st.refuted K.maxIndex l then .closed else .invalid .fallthroughLive
    | _ => .invalid .fallthrough
  | fuel + 1, (p, t) :: rest, st, cert => do
    match ← Paths.of (p.symRun st v) with
    | .no => arms ev v env m fuel rest st cert
    | .split (.data id d args) => do
      let (st, cert) ← split K id d args st cert
      arms ev v env m fuel ((p, t) :: rest) st cert
    | .split (.tuple id args) => do
      let (vs, st) ← Paths.of (st.freshAll args)
      arms ev v env m fuel ((p, t) :: rest) (st.refine id (.tuple args.length) vs) cert
    | .split (.bool id) =>
      match cert with
      | .branch yes no =>
        .both
          (arms ev v env m fuel ((p, t) :: rest) (st.setBool id true) yes)
          (arms ev v env m fuel ((p, t) :: rest) (st.setBool id false) no)
      | _ => .invalid .boolBranches
    | .yes names conds =>
      match conj conds with
      | none => ev t (extend names env) m st cert
      | some f =>
        match cert with
        | .branch yes no =>
          .both
            (do let (st, cert) ← assume K f true st yes; ev t (extend names env) m st cert)
            (do let (st, cert) ← assume K f false st no; arms ev v env m fuel rest st cert)
        | _ => .invalid .patternBranches

/-! ## Clauses and calls -/

/-- The paths on which the clause is true. -/
def assumeClause (ev : Eval) (env : Env) : Term → State → Cert → Paths Next
  | .and a b, st, cert => do
    let (st, cert) ← assumeClause ev env a st cert
    assumeClause ev env b st cert
  | t, st, cert => do
    let (v, st, cert) ← ev t env .clause st cert
    assume K (← Paths.of (st.formula v)) true st cert

def assumeClauses (ev : Eval) (env : Env) : List Term → State → Cert → Paths Next
  | [], st, cert => pure (st, cert)
  | t :: ts, st, cert => do
    let (st, cert) ← assumeClause K ev env t st cert
    assumeClauses ev env ts st cert

/-- One goal takes the certificate, more take one part each. -/
def each (one : Term → Cert → Paths Unit) (what : Obligation) (count : Nat → Nat → Obligation)
    (ts : List Term) (cert : Cert) : Except Failure Unit :=
  match ts, cert with
  | [], .leaf .trivial => .ok ()
  | [], _ => .error (.invalid what)
  | [t], cert => (one t cert).verdict
  | ts, .all parts =>
    if parts.length = ts.length then
      (Paths.each (ts.zip parts) fun (t, cert) => one t cert).verdict
    else .error (.invalid (count parts.length ts.length))
  | _, _ => .error (.invalid what)

/-- The clause is true on the path. -/
def goalClause (ev : Eval) (env : Env) (st : State) (t : Term) (cert : Cert) : Paths Unit := do
  let (v, st, cert) ← ev t env .clause st cert
  goal K (← Paths.of (st.formula v)) true st cert

/-- What a call does once the function has all its arguments. -/
abbrev Call := Name → Spec → List Sym → Mode → State → Cert → Paths Out

/-- The function at one more argument. -/
def apply (ev : Eval) (call : Call) (f arg : Sym) (m : Mode) (st : State) (cert : Cert) :
    Paths Out :=
  match st.head f with
  | .clo helper env x t =>
    ev t ((x, arg) :: env) (if helper && m = .clause then .helper else m) st cert
  | .con c args =>
    if args.length < c.arity then pure (.con c (args ++ [arg]), st, cert)
    else .refuse .unknownFunction
  | .fn f args =>
    match K.spec f with
    | none => .refuse (.unverified f)
    | some g =>
      if args.length + 1 < g.params.length then pure (.fn f (args ++ [arg]), st, cert)
      else call f g (args ++ [arg]) m st cert
  | _ => .refuse .unknownFunction

/-- The paths on which the predicates are true of the result. -/
def assumeResult (ev : Eval) (call : Call) (env : Env) (result : Sym) :
    List Term → State → Cert → Paths Next
  | [], st, cert => pure (st, cert)
  | .lam x t :: rest, st, cert => do
    let (st, cert) ← assumeClause K ev ((x, result) :: env) t st cert
    assumeResult ev call env result rest st cert
  | t :: rest, st, cert => do
    let (f, st, cert) ← ev t env .clause st cert
    let (v, st, cert) ← apply K ev call f result .clause st cert
    let (st, cert) ← assume K (← Paths.of (st.formula v)) true st cert
    assumeResult ev call env result rest st cert

/-- The predicate is true of the result on the path. -/
def goalResult (ev : Eval) (call : Call) (env : Env) (result : Sym) (st : State) (t : Term)
    (cert : Cert) : Paths Unit := do
  let (f, st, cert) ← ev t env .clause st cert
  let (v, st, cert) ← apply K ev call f result .clause st cert
  goal K (← Paths.of (st.formula v)) true st cert

/-- A call of a checked function: its preconditions hold here, its postconditions are all that
is known of the result. `inner` is the call with less fuel, for a predicate that calls. -/
def callWith (ev : Eval) (inner : Call) : Call := fun f g args m st cert => do
  if Sym.escapesAny args then .refuse .escapes else
  if !Sym.fitAll K.data args (g.params.map (·.2)) then .fail .mistyped else
  match cert with
  | .call found pre post =>
    if found = f then do
      let pre ← Paths.of (if m = .body then .ok pre else takeRanges K st (Sym.intsOf args) pre)
      let env := bindAll (g.params.map (·.1)) args []
      Paths.of (each (goalClause K ev env st) .preconditions .preconditionCount g.requires pre)
      let (result, st) ← Paths.of (st.fresh g.result)
      let (st, cert) ← assumeResult K ev inner env result g.ensures st post
      pure (result, st, cert)
    else .invalid (.callee found f)
  | _ => .invalid .call

def call (ev : Eval) : Nat → Call
  | 0 => fun _ _ _ _ _ _ => .fail .exhausted
  | fuel + 1 => callWith K ev (call ev fuel)

/-- The value of a definition without a contract. -/
def define (ev : Eval) (d : Def) (m : Mode) (st : State) (cert : Cert) : Paths Out :=
  match K.defs d with
  | some t => ev t [] m st cert
  | none => .refuse (.undefined d)

/-- The mode for the code of a name: a function of the program is a helper in a clause. -/
def Mode.under (m : Mode) : Mode := if m = .body then .body else .helper

/-- The value of a name of the project. -/
def unfold (ev : Eval) (fuel : Nat) (d : Def) (m : Mode) (st : State) (cert : Cert) : Paths Out :=
  match d with
  | .operator _ => define K ev d m st cert
  | .method _ => define K ev d m.under st cert
  | .value f =>
    match K.spec f with
    | some g => if g.params = [] then call K ev fuel f g [] m st cert else pure (.fn f [], st, cert)
    | none =>
      if K.contracted f then .refuse (.unverified f)
      else define K ev d m.under st cert

/-! ## The evaluator -/

def evalWith (ev : Eval) (fuel : Nat) : Eval := fun t env m st cert =>
  match t with
  | .var x =>
    match env.lookup x with
    | some v => pure (v, st, cert)
    | none => .refuse .unbound
  | .int n =>
    if m = .body ∧ ¬(-2147483648 ≤ n ∧ n ≤ 2147483647) then .refuse .literal
    else pure (.int ⟨[], n⟩, st, cert)
  | .bool b => pure (.bool b, st, cert)
  | .unit => pure (.unit, st, cert)
  | .con c => pure (.con c [], st, cert)
  | .lam x t => pure (.clo (m = .helper) env x t, st, cert)
  | .add a b => do
    let (u, st, cert) ← ev a env m st cert
    let (v, st, cert) ← ev b env m st cert
    let f ← Paths.of (st.int u)
    let g ← Paths.of (st.int v)
    arithmetic K m (plus f g) st cert
  | .sub a b => do
    let (u, st, cert) ← ev a env m st cert
    let (v, st, cert) ← ev b env m st cert
    let f ← Paths.of (st.int u)
    let g ← Paths.of (st.int v)
    arithmetic K m (minus f g) st cert
  | .neg a => do
    let (u, st, cert) ← ev a env m st cert
    let f ← Paths.of (st.int u)
    arithmetic K m f.neg st cert
  | .cmp op a b => do
    let (u, st, cert) ← ev a env m st cert
    let (v, st, cert) ← ev b env m st cert
    let f ← Paths.of (st.int u)
    let g ← Paths.of (st.int v)
    pure (← Paths.of (checked (op.form f g)), st, cert)
  | .boolEq eq a b => do
    let (u, st, cert) ← ev a env m st cert
    let (v, st, cert) ← ev b env m st cert
    let f ← Paths.of (st.formula u)
    let g ← Paths.of (st.formula v)
    pure ((Formula.mkEq eq f g).toSym, st, cert)
  | .tagEq eq a b => do
    let (u, st, cert) ← ev a env m st cert
    let (v, st, cert) ← ev b env m st cert
    tagEq K eq u v fuel st cert
  | .not a => do
    let (u, st, cert) ← ev a env m st cert
    pure ((← Paths.of (st.formula u)).mkNot.toSym, st, cert)
  | .and a b => do
    let (u, st, cert) ← ev a env m st cert
    choose K ev u b (.bool false) env m st cert
  | .or a b => do
    let (u, st, cert) ← ev a env m st cert
    choose K ev u (.bool true) b env m st cert
  | .ite c t e => do
    let (u, st, cert) ← ev c env m st cert
    choose K ev u t e env m st cert
  | .bind x a b => do
    let (u, st, cert) ← ev a env m st cert
    ev b ((x, u) :: env) m st cert
  | .case s cases => do
    let (u, st, cert) ← ev s env m st cert
    arms K ev u env m fuel cases st cert
  | .app f a false => do
    let (u, st, cert) ← ev f env m st cert
    let (v, st, cert) ← ev a env m st cert
    apply K ev (call K ev fuel) u v m st cert
  | .app f a true => do
    let (v, st, cert) ← ev a env m st cert
    let (u, st, cert) ← ev f env m st cert
    apply K ev (call K ev fuel) u v m st cert
  | .ref d => unfold K ev fuel d m st cert

def eval : Nat → Eval
  | 0 => fun _ _ _ _ _ => .fail .exhausted
  | fuel + 1 => evalWith K (eval fuel) fuel

/-- Whether a path got from the clauses to the body. Where none did, the contract promises
nothing, for no arguments satisfy it (`FLICK-T146`). -/
inductive Coverage where
  | vacuous
  | reached
  deriving DecidableEq, Repr

/-- The parameters as unknowns, and the paths on which each `require` is true. -/
def opening (fuel : Nat) (g : Spec) (cert : Cert) : Except Failure (Env × Paths Next) := do
  let (args, st) ← ({} : State).freshAll (g.params.map (·.2))
  let env := bindAll (g.params.map (·.1)) args []
  .ok (env, assumeClauses K (eval K fuel) env g.requires st cert)

/-- The body on one of these paths: a value of the result's type that satisfies each `ensure`. -/
def closing (fuel : Nat) (g : Fn) (env : Env) (start : Next) : Paths Unit := do
  let ev := eval K fuel
  let (v, st, cert) ← ev g.body env .body start.1 start.2
  if v.escapes then .refuse .escapes else
  if !v.fits K.data g.result then .fail .mistyped else
  Paths.of (each (goalResult K ev (call K ev fuel) env v st) .postconditions
    .postconditionCount g.ensures cert)

/-- **The checker**: whether `cert` proves the contract of `g`. -/
def checkFn (fuel : Nat) (g : Fn) (cert : Cert) : Except Failure Coverage := do
  let (env, start) ← opening K fuel g.toSpec cert
  (start >>= closing K fuel g env).verdict
  .ok (match start with
    | [] => .vacuous
    | _ => .reached)

end Flick.Contract
