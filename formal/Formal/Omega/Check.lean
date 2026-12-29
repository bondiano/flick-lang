/-!
# The checker of linear-arithmetic certificates (`docs/formal/proofs.md`)

The certificate language of `flick-core/src/logic/omega/mod.rs`, whole: a positive
combination, a division with the constant rounded down, a fresh variable, a split and a
negative constant. `check` answers as the Rust `check` does, step by step. The search that
finds a certificate (`search.rs`) is no part of it: nothing here says a refutation is found.

**Numbers.** A coefficient is an `i128` in Rust, and every operation on one that can overflow
is a checked one. Here it is an `Int`, and `i128` is the check: it gives `none` outside
`[-2^127, 2^127 - 1]`, and a `none` refuses the certificate, at the operation that gives it
in Rust. The unchecked operations there, `%`, `/` and `div_euclid` by a positive divisor,
never overflow (`i128_ediv`). An index of a variable is a `usize`, whose largest value
`maxIndex` depends on the host; a certificate whose fresh variables run past it is refused.

**Terms.** Rust finds the place of a term by a binary search in a vector it keeps sorted.
`addTerm` finds the same place from the left.
-/

namespace Flick.Omega

def i128Min : Int := -170141183460469231731687303715884105728
def i128Max : Int := 170141183460469231731687303715884105727

/-- The result of a checked operation: `none` where it overflows. -/
def i128 (n : Int) : Option Int :=
  if i128Min ≤ n ∧ n ≤ i128Max then some n else none

/-- Variables with their coefficients. -/
abbrev Terms := List (Nat × Int)

/-- `sum of coeffs + constant`, read as a fact `>= 0`. -/
structure Linear where
  coeffs : Terms
  constant : Int
  deriving DecidableEq, Repr

/-- `terms` with one more term, added to the one of the same variable. -/
def addTerm : Terms → Nat × Int → Option Terms
  | [], t => some [t]
  | (y, b) :: rest, (x, a) =>
    if x = y then do some ((y, ← i128 (b + a)) :: rest)
    else if x < y then some ((x, a) :: (y, b) :: rest)
    else do some ((y, b) :: (← addTerm rest (x, a)))

/-- Each coefficient by a checked operation. -/
def mapCoeffs (g : Int → Option Int) : Terms → Option Terms
  | [] => some []
  | (x, a) :: rest => do some ((x, ← g a) :: (← mapCoeffs g rest))

/-- Whether every variable is one of the first `vars`. -/
def below (vars : Nat) (terms : Terms) : Bool := terms.all fun t => decide (t.1 < vars)

namespace Linear

/-- Terms in any order and repeated, with no zero coefficient kept. -/
def new (terms : Terms) (constant : Int) : Option Linear := do
  let coeffs ← terms.foldlM addTerm []
  some ⟨coeffs.filter fun t => decide (t.2 ≠ 0), constant⟩

def neg (f : Linear) : Option Linear := do
  let coeffs ← mapCoeffs (fun a => i128 (-a)) f.coeffs
  some ⟨coeffs, ← i128 (-f.constant)⟩

/-- One more part of a combination: its coefficient must be positive. -/
def addPart (sum : Terms × Int) (part : Linear × Int) : Option (Terms × Int) := do
  guard (0 < part.2)
  let terms ← mapCoeffs (fun a => i128 (a * part.2)) part.1.coeffs
  let constant ← i128 (part.1.constant * part.2)
  some (sum.1 ++ terms, ← i128 (sum.2 + constant))

def combine (parts : List (Linear × Int)) : Option Linear := do
  let sum ← parts.foldlM addPart ([], 0)
  new sum.1 sum.2

/-- `f / d`, the constant rounded down: `d` is positive and divides every coefficient. -/
def tighten (f : Linear) (d : Int) : Option Linear := do
  guard (0 < d ∧ f.coeffs.all fun t => decide (t.2 % d = 0))
  some ⟨f.coeffs.map fun t => (t.1, t.2 / d), f.constant / d⟩

/-- A constant below zero. -/
def absurd (f : Linear) : Bool := f.coeffs.isEmpty && decide (f.constant < 0)

end Linear

inductive Step where
  /-- A positive combination of facts, by index. -/
  | comb (parts : List (Nat × Int))
  /-- A fact divided by `d`, its constant rounded down. -/
  | tighten (fact : Nat) (d : Int)
  /-- The next variable `s` with `m * s = form`: the facts `eq` and `neg` are `e` and `-e`,
  and `m` divides `form - e`. -/
  | fresh (eq neg : Nat) (m : Int) (form : Linear)
  deriving DecidableEq, Repr

inductive Proof where
  /-- The fact is a constant below zero. -/
  | absurd (fact : Nat)
  /-- The facts of the steps, in order, then the rest of the proof. -/
  | derive (steps : List Step) (rest : Proof)
  /-- `form >= 0` refuted by the first, `-form - 1 >= 0` by the second. -/
  | split (form : Linear) (left right : Proof)
  deriving DecidableEq, Repr

/-- The facts one step adds, and the number of variables after it. -/
def derive (maxIndex : Nat) (facts : List Linear) (vars : Nat) :
    Step → Option (List Linear × Nat)
  | .comb parts => do
    let parts ← parts.mapM fun p => do some ((← facts[p.1]?), p.2)
    some ([← Linear.combine parts], vars)
  | .tighten i d => do some ([← (← facts[i]?).tighten d], vars)
  | .fresh eq neg m form => do
    let e ← facts[eq]?
    let n ← facts[neg]?
    let back ← e.neg
    guard (0 < m ∧ back = n ∧ below vars form.coeffs)
    let f ← Linear.combine [(form, 1)]
    let diff ← Linear.new (f.coeffs ++ back.coeffs) (← i128 (f.constant + back.constant))
    guard (diff.constant % m = 0 ∧ diff.coeffs.all fun t => decide (t.2 % m = 0))
    guard (vars + 1 ≤ maxIndex)
    let opposite ← form.neg
    let up ← Linear.new (opposite.coeffs ++ [(vars, m)]) (← i128 (-form.constant))
    let down ← Linear.new (form.coeffs ++ [(vars, ← i128 (-m))]) form.constant
    some ([up, down], vars + 1)

/-- The facts and the number of variables after the steps. -/
def deriveAll (maxIndex : Nat) : List Linear → Nat → List Step → Option (List Linear × Nat)
  | facts, vars, [] => some (facts, vars)
  | facts, vars, step :: rest => do
    let (new, vars) ← derive maxIndex facts vars step
    deriveAll maxIndex (facts ++ new) vars rest

/-- `-form - 1`, the other half of a split. -/
def Linear.other (form : Linear) : Option Linear := do
  let n ← form.neg
  Linear.new n.coeffs (← i128 (n.constant - 1))

def refutes (maxIndex : Nat) (facts : List Linear) (vars : Nat) : Proof → Bool
  | .absurd i => match facts[i]? with
    | some f => f.absurd
    | none => false
  | .derive steps rest => match deriveAll maxIndex facts vars steps with
    | some (facts, vars) => refutes maxIndex facts vars rest
    | none => false
  | .split form left right =>
    below vars form.coeffs && match form.other with
    | some other => refutes maxIndex (facts ++ [form]) vars left &&
        refutes maxIndex (facts ++ [other]) vars right
    | none => false

/-- Whether `proof` refutes `hyps` over the variables `0 … vars - 1`. -/
def check (maxIndex : Nat) (hyps : List Linear) (vars : Nat) (proof : Proof) : Bool :=
  hyps.all (fun h => below vars h.coeffs) && refutes maxIndex hyps vars proof

end Flick.Omega
