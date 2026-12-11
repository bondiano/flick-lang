import Formal.Proofs.CheckSound
import Formal.Proofs.Bundles

/-! # A bundle by hand: a dictionary of `KeyHash Bool` built by a function -/

namespace Flick.PT.BundleExamples

open Flick.PT

/-- `Bool` is `unit + unit`, `false` its left and `true` its right. -/
def bool : Ty := .sum .unit .unit
def false_ : Tm := .inl .unit .unit
def true_ : Tm := .inr .unit .unit

/-- The dictionary of `KeyEq Bool`: `key_eq`. -/
def keyEqTy : Ty := .prod (.arrow bool (.arrow bool bool)) .unit
/-- The dictionary of `KeyHash Bool`: its superclass, then `key_hash`. -/
def keyHashTy : Ty := .prod keyEqTy (.prod (.arrow bool bool) .unit)

def prog : Prog :=
  [ -- 0: all_equal _ _ = true
    (.lam bool (.lam bool true_), .arrow bool (.arrow bool bool)),
    -- 1: constant_hash _ = false
    (.lam bool false_, .arrow bool bool),
    -- 2: identity x = x
    (.lam bool (.var 0), .arrow bool bool),
    -- 3: equality = KeyEq.dictionary { key_eq = all_equal }
    (.pair (.glob 0 []) .unit, keyEqTy),
    -- 4: mk e h = KeyHash.dictionary { KeyEq = e; key_hash = h }
    (.lam keyEqTy (.lam (.arrow bool bool) (.pair (.var 1) (.pair (.var 0) .unit))),
      .arrow keyEqTy (.arrow (.arrow bool bool) keyHashTy)),
    -- 5: good = mk equality constant_hash
    (.app (.app (.glob 4 []) (.glob 3 [])) (.glob 1 []), keyHashTy),
    -- 6: by_identity = mk equality identity
    (.app (.app (.glob 4 []) (.glob 3 [])) (.glob 2 []), keyHashTy),
    -- 7: never = KeyEq.dictionary { key_eq = fun _ _ -> false }
    (.pair (.lam bool (.lam bool false_)) .unit, keyEqTy),
    -- 8: broken = mk never constant_hash
    (.app (.app (.glob 4 []) (.glob 7 [])) (.glob 1 []), keyHashTy),
    -- 9: hashing = good
    (.glob 5 [], keyHashTy) ]

theorem prog_wf : prog.WF := Prog.wf?_sound (by decide)

/-- `law reflexive (x : a) where holds (key_eq x x)`, at the `KeyEq` field. -/
def reflexive : Law where
  stmt := { ctx := [bool, .arrow bool (.arrow bool bool)], facts := [],
            lhs := .app (.app (.var 1) (.var 0)) (.var 0), rhs := true_, ty := bool }
  params := 1
  paths := [[0, 0]]

/-- `law respects (x : a) (y : a) (same : holds (key_eq x y)) where equal
(key_hash x) (key_hash y)`. -/
def respects : Law where
  stmt := { ctx := [bool, bool, .arrow bool (.arrow bool bool), .arrow bool bool],
            facts := [(.app (.app (.var 2) (.var 0)) (.var 1), true_, bool)],
            lhs := .app (.var 3) (.var 0), rhs := .app (.var 3) (.var 1), ty := bool }
  params := 2
  paths := [[0, 0], [1]]

/-- `proof all_reflexive (x : Bool) where holds (all_equal x x) = refl`. -/
def allReflexive : Stmt :=
  { ctx := [bool], facts := [], lhs := .app (.app (.glob 0 []) (.var 0)) (.var 0), rhs := true_,
    ty := bool }

/-- `proof constant_respects (x y : Bool) (same : holds (all_equal x y))
where equal (constant_hash x) (constant_hash y) = refl`. -/
def constantRespects : Stmt :=
  { ctx := [bool, bool], facts := [(.app (.app (.glob 0 []) (.var 0)) (.var 1), true_, bool)],
    lhs := .app (.glob 1 []) (.var 0), rhs := .app (.glob 1 []) (.var 1), ty := bool }

def lemmas : List (Stmt × Cert) := [(allReflexive, .refl), (constantRespects, .refl)]

theorem lemmas_hold : ∀ s ∈ lemmas.map Prod.fst, s.Holds prog.bodies ∧ s.Typed prog.schemes :=
  checkAll_sound prog_wf lemmas [] (by simp) (k := 64) (by decide)

/-- The record of `good_laws`: each law with the lemma its field names. -/
def bundle : List (Law × Cert) :=
  [ (reflexive, .lemma 0 [] [.var 0]),
    (respects, .lemmaF 1 [] [.var 0, .var 1] [0]) ]

theorem good_certified :
    checkBundle prog 64 [allReflexive, constantRespects] (.glob 5 []) bundle = true := by decide

/-- **`good`'s laws hold at the fields `mk` gave it.** -/
theorem good_lawful : ∀ lc ∈ bundle, (lc.1.atDict (.glob 5 [])).Holds prog.bodies :=
  bundle_sound prog_wf (fun l hl => lemmas_hold l (by simpa [lemmas] using hl)) good_certified

/-- An alias of `good` is read through to the same fields. -/
theorem hashing_certified :
    checkBundle prog 64 [allReflexive, constantRespects] (.glob 9 []) bundle = true := by decide

/-- The same builder with `identity` for the hash: the lemma of
`constant_hash` proves nothing of it. -/
theorem by_identity_refused :
    checkBundle prog 64 [allReflexive, constantRespects] (.glob 6 []) bundle = false := by decide

/-- A superclass whose `key_eq` answers `false`: `all_reflexive` proves
nothing of it, whatever the hash. -/
theorem broken_refused :
    checkBundle prog 64 [allReflexive, constantRespects] (.glob 8 []) bundle = false := by decide

end Flick.PT.BundleExamples
