import FormalCert.Gen.Induction
import Formal.TypeIndex.Examples.MapLaws
import Formal.TypeIndex.Replicate.NatBoundary

/-!
# What the evidence of index induction says

The generated replays (`FormalCert.Gen.Induction`) read as laws of naturals and
lists, and the boundary of the rule:

- `add_zero_right`, `vec_add_zero`, `down_zero`, `map_id`, `add_comm`: the lemmas at
  every value of their parameters.
- `add_zero_right_open`: outside a proof `Add n 0` and `n` stay different normal
  forms. A lemma is no rule of reduction.
- `exhausted`: a reduction that runs out of fuel proves nothing.
- `stale_definition`: evidence over the old body of a definition is refused where the
  definition changed.
- `induction_domains`: the kinds a proof may eliminate are strictly positive, with the
  field a hypothesis is about their only recursive one.
-/

namespace Flick.TypeIndex.Gen.Induction

private theorem nat_instance (n : Nat) (rest : Nat → Term) :
    Instance [.nat] fun i => if i = 0 then ofNat n else rest i := by
  intro i d h
  cases i with
  | zero => cases h; exact .ofNat n
  | succ i => simp at h

/-- `Add n 0` is `n`, for every natural `n`. -/
theorem add_zero_right (n : Nat) :
    Conv env (.call "Add" [ofNat n, ofNat 0]) (ofNat n) :=
  add_zero_right.holds _ (nat_instance n .var)

/-- A vector of length `Add n 0` is one of length `n`, for every natural `n`. -/
theorem vec_add_zero (n : Nat) (a : Term) :
    Conv env (.ctor (.named "Vec") [.call "Add" [ofNat n, ofNat 0], a])
      (.ctor (.named "Vec") [ofNat n, a]) :=
  vec_add_zero.holds (fun i => if i = 0 then ofNat n else a) (by
    intro i d h
    match i, h with
    | 0, h => cases h; exact .ofNat n
    | 1, h => cases h; exact .any a
    | _ + 2, h => simp [vec_add_zero.goal] at h)

/-- `Down n` is `0`, for every natural `n`. -/
theorem down_zero (n : Nat) : Conv env (.call "Down" [ofNat n]) (ofNat 0) :=
  down_zero.holds _ (nat_instance n .var)

/-- `Map Id xs` is `xs`, for every list `xs`. -/
theorem map_id (xs : List Term) :
    Conv env (.call "Map" [.call "Id" [], ofList .type xs]) (ofList .type xs) :=
  map_id.holds (fun _ => ofList .type xs) (by
    intro i d h
    match i, h with
    | 0, h => cases h; exact .ofList .type xs
    | _ + 1, h => simp [map_id.goal] at h)

/-- `Add n m` is `Add m n`, for all naturals. -/
theorem add_comm (n m : Nat) :
    Conv env (.call "Add" [ofNat n, ofNat m]) (.call "Add" [ofNat m, ofNat n]) :=
  add_comm.holds (fun i => if i = 0 then ofNat n else ofNat m) (by
    intro i d h
    match i, h with
    | 0, h => cases h; exact .ofNat n
    | 1, h => cases h; exact .ofNat m
    | _ + 2, h => simp [add_comm.goal] at h)

/-! ## The boundary -/

/-- The definitions the evidence cites are the ones `Formal.TypeIndex` proves valid. -/
theorem definitions_agree :
    [add, map, id].map (fun e => (e.name, eraseNames e.body)) =
      [addEq, mapEq .type .type, idEq .type].map (fun e => (e.name, eraseNames e.body)) := rfl

/-- The honest certificate of `Add x 0 ~ x` for a parameter `x` proves nothing. -/
theorem add_zero_right_open :
    checkConv env 60 (honestCert env 60 (.call "Add" [.var 0, ofNat 0]) (.var 0)) =
      .unproved := rfl

/-- `Add 20 0 = 20` by conversion, with fuel for fewer steps than it takes. -/
theorem exhausted :
    replay env 10
      { equations := [⟨add, eqDigest add⟩]
        lemmas := [⟨⟨[], .call "Add" [ofNat 20, ofNat 0], ofNat 20⟩, .conv [] []⟩] }
      ⟨[], .call "Add" [ofNat 20, ofNat 0], ofNat 20⟩ = .budgetExhausted := rfl

/-- `Add` whose base forgets its second argument. -/
def changedAdd : Equation :=
  { add with
    body := .match_ (.var 1)
      [ (.ctor .zero [], ofNat 0)
      , (.ctor .succ [.var ""], .ctor .succ [.call "Add" [.var 0, .var 1]]) ] }

theorem stale_definition :
    replay { env with equations := [changedAdd] } 60 add_zero_right.evidence
      add_zero_right.goal = .invalidCertificate := rfl

/-- `kind Nat = Zero | Succ Nat` and `kind List a = Nil | Cons a (List a)`. -/
def domainDecls : List KindDecl :=
  [ { name := "Nat", params := [], ctors := [("Zero", []), ("Succ", [.named "Nat"])] }
  , { name := "List", params := ["a"]
      ctors := [("Nil", []), ("Cons", [.kvar "a", .app (.named "List") (.kvar "a")])] } ]

theorem induction_domains : checkKindDecls domainDecls = true := rfl

end Flick.TypeIndex.Gen.Induction

/-! ## Axioms -/

/-- info: 'Flick.TypeIndex.Gen.Induction.add_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.Gen.Induction.add_zero_right

/-- info: 'Flick.TypeIndex.Gen.Induction.vec_add_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.Gen.Induction.vec_add_zero

/-- info: 'Flick.TypeIndex.Gen.Induction.down_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.Gen.Induction.down_zero

/-- info: 'Flick.TypeIndex.Gen.Induction.map_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.Gen.Induction.map_id

/-- info: 'Flick.TypeIndex.Gen.Induction.add_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.TypeIndex.Gen.Induction.add_comm
