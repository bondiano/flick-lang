import Formal.Contract.State

/-!
# A certificate and the facts it settles

`flick-core/src/logic/contract/verify`: `assume` (`mod.rs`), `goal` (`prove.rs`) and the range
of a result (`ops.rs`). Each takes its part off the certificate and searches for nothing.
-/

namespace Flick.Contract

open Flick.Omega

/-- The proof tree of a contract: `PathCert`. -/
inductive Cert where
  /-- The path is impossible. -/
  | dead (leaf : Leaf)
  | range (cert : RangeCert) (next : Cert)
  | call (f : Name) (pre post : Cert)
  | branch (yes no : Cert)
  | cases (branches : List (Name × Cert))
  | all (parts : List Cert)
  | leaf (leaf : Leaf)
  deriving Repr

/-- What the checker reads: no body of a function with a contract. -/
structure Known where
  maxIndex : Nat
  data : Name → Option Decl
  defs : Def → Option Term
  /-- Whether the function has a contract. -/
  contracted : Name → Bool
  /-- The contracts checked before. -/
  spec : Name → Option Spec

/-- How `+`, `-` and negation are read. -/
inductive Mode where
  /-- Each result needs a range certificate. -/
  | body
  /-- Over the integers. -/
  | clause
  /-- In a definition a clause unfolds: refused. -/
  | helper
  deriving DecidableEq, Repr

abbrev Next := State × Cert
abbrev Out := Sym × State × Cert
/-- The evaluator with less fuel. -/
abbrev Eval := Term → Env → Mode → State → Cert → Paths Out

variable (K : Known)

/-! ## Assumptions -/

/-- The path goes on, or the certificate shows here that it is impossible. -/
def step (st : State) (cert : Cert) : Paths Next :=
  match cert with
  | .dead leaf => if st.refuted K.maxIndex leaf then .closed else pure (st, cert)
  | _ => pure (st, cert)

/-- A condition that is false as written. -/
def contradiction : Cert → Paths Next
  | .dead .trivial => .closed
  | _ => .invalid .contradiction

def assumeGe (f : Linear) (st : State) (cert : Cert) : Paths Next :=
  if f.coeffs = [] then
    if 0 ≤ f.constant then pure (st, cert) else contradiction cert
  else step K (st.assume f) cert

def assumeEq (f : Linear) (holds : Bool) (st : State) (cert : Cert) : Paths Next :=
  if f.coeffs = [] then
    if decide (f.constant = 0) = holds then pure (st, cert) else contradiction cert
  else if holds then do
    let n ← Paths.of (checked f.neg)
    step K ((st.assume f).assume n) cert
  else
    match cert with
    | .branch yes no => do
      let gt ← Paths.of (checked (f.addConst (-1)))
      let lt ← Paths.of (checked (notGe f))
      .both (assumeGe K gt st yes) (assumeGe K lt st no)
    | _ => .invalid .neBranches

/-- The paths on which `f` has the value. -/
def assume : Formula → Bool → State → Cert → Paths Next
  | .tt, b, st, cert => if b then pure (st, cert) else contradiction cert
  | .ff, b, st, cert => if b then contradiction cert else pure (st, cert)
  | .not f, b, st, cert => assume f (!b) st cert
  | .atom id, b, st, cert =>
    match st.bool? id with
    | some c => if c = b then pure (st, cert) else contradiction cert
    | none => pure (st.setBool id b, cert)
  | .ge f, true, st, cert => assumeGe K f st cert
  | .ge f, false, st, cert => do assumeGe K (← Paths.of (checked (notGe f))) st cert
  | .eq f, b, st, cert => assumeEq K f b st cert
  | .and f g, true, st, cert => do
    let (st, cert) ← assume f true st cert
    assume g true st cert
  | .or f g, false, st, cert => do
    let (st, cert) ← assume f false st cert
    assume g false st cert
  | .or f g, true, st, cert =>
    match cert with
    | .branch yes no => .both (assume f true st yes) do
        let (st, cert) ← assume f false st no
        assume g true st cert
    | _ => .invalid .orBranches
  | .and f g, false, st, cert =>
    match cert with
    | .branch yes no => .both (assume f false st yes) do
        let (st, cert) ← assume f true st no
        assume g false st cert
    | _ => .invalid .andBranches

/-! ## Goals -/

/-- The path is impossible, so the goal holds on it. -/
def impossible (st : State) : Cert → Paths Unit
  | .leaf l => if st.refuted K.maxIndex l then pure () else .invalid .impossible
  | _ => .invalid .leaf

def tautology : Cert → Paths Unit
  | .leaf .trivial => pure ()
  | _ => .invalid .tautology

def goalGe (f : Linear) (st : State) (cert : Cert) : Paths Unit :=
  match cert with
  | .leaf l => do
    let denied ← Paths.of (checked (notGe f))
    if st.path.refutes K.maxIndex denied l then pure () else .invalid .fact
  | _ => .invalid .leaf

def goalEq (f : Linear) (holds : Bool) (st : State) (cert : Cert) : Paths Unit :=
  if f.coeffs = [] then
    if decide (f.constant = 0) = holds then tautology cert else impossible K st cert
  else do
    let n ← Paths.of (checked f.neg)
    if holds then
      match cert with
      | .all [ge, le] => do
        Paths.of (goalGe K f st ge).verdict
        goalGe K n st le
      | _ => .invalid .conjunction
    else
      match cert with
      | .leaf l =>
        if ((st.assume f).assume n).refuted K.maxIndex l then pure () else .invalid .ne
      | _ => .invalid .leaf

/-- Whether `f` has the value on every point of the path. -/
def goal : Formula → Bool → State → Cert → Paths Unit
  | .tt, b, st, cert => if b then tautology cert else impossible K st cert
  | .ff, b, st, cert => if b then impossible K st cert else tautology cert
  | .not f, b, st, cert => goal f (!b) st cert
  | .atom id, b, st, cert => if st.bool? id = some b then tautology cert else impossible K st cert
  | .ge f, true, st, cert => goalGe K f st cert
  | .ge f, false, st, cert => do goalGe K (← Paths.of (checked (notGe f))) st cert
  | .eq f, b, st, cert => goalEq K f b st cert
  | .and f g, true, st, cert =>
    match cert with
    | .all [left, right] => do
      Paths.of (goal f true st left).verdict
      goal g true st right
    | _ => .invalid .conjunction
  | .or f g, false, st, cert =>
    match cert with
    | .all [left, right] => do
      Paths.of (goal f false st left).verdict
      goal g false st right
    | _ => .invalid .conjunction
  | .or f g, true, st, cert => do
    let (st, cert) ← assume K f false st cert
    goal g true st cert
  | .and f g, false, st, cert => do
    let (st, cert) ← assume K f true st cert
    goal g false st cert

/-! ## Arithmetic -/

/-- Takes the proof that `f` is an `Int` off the certificate. -/
def takeRange (what : Obligation) (f : Linear) (st : State) : Cert → Except Failure Cert
  | .range cert next =>
    match outside f with
    | none => .error .exhausted
    | some (low, high) =>
      if st.path.refutes K.maxIndex low cert.lower then
        if st.path.refutes K.maxIndex high cert.upper then .ok next
        else .error (.invalid .upperBound)
      else .error (.invalid .lowerBound)
  | _ => .error (.invalid what)

def takeRanges (st : State) : List Linear → Cert → Except Failure Cert
  | [], cert => .ok cert
  | f :: fs, cert => do takeRanges st fs (← takeRange K .argument f st cert)

/-- The result of `+`, `-` or a negation. -/
def arithmetic (m : Mode) (f : Option Linear) (st : State) (cert : Cert) : Paths Out := do
  let f ← Paths.of (checked f)
  match m with
  | .body => do
    let cert ← Paths.of (takeRange K .range f st cert)
    pure (.int f, st, cert)
  | .clause => pure (.int f, st, cert)
  | .helper => .refuse .helperArithmetic

end Flick.Contract
