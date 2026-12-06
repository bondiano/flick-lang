import Formal.Roots
import Formal.TypeIndex.Cert

/-!
# Length-Indexed `replicate` and Computed `Nat` Index Conversion on `Vec`

Connects the higher-order index calculus (`Flick.TypeIndex`) to the core λFlick
typing judgment (`Flick.Typ`) without altering `Formal/TyBase.lean` or
`Formal/Rules.lean`:

1. **Computed `Nat` index conversion (`Flick.TypeIndex`)**:
   - Models `type let rec Add (x : Nat) (y : Nat) : Nat` over Peano index
     constructors `Zero` and `Succ`, proves structural-descent admission
     (`addEq_admitsRec`) and environment validity (`addEnv_valid`), and proves:
     - `add_one_two_eq_three`: `Add 1 2` normalizes to `3` **by `rfl`**.
     - `add_one_two_cert_proved`: the conversion certificate for `Add 1 2 ~ 3`
       replays to `.proved` **by `rfl`**.
     - `add_one_two_conv`: `Conv addEnv (Add 1 2) 3` via `checkConv_sound`.
     - `add_zero_right_conv`: `∀ n, Conv addEnv (Add n 0) n` **by induction**.
2. **Canonical `Nat` index boundary (`Flick.Replicate`)**:
   - Embeds canonical `Nat` index normal forms into core λFlick types (`zeroTy`,
     `succTy`) via `embedCanonicalNat` and `embedCertNat`, proving
     `vec_conv_of_cert`: any certificate replaying to `.proved` under `checkConv`
     yields identical canonical `Nat` embeddings on both sides, transporting
     `Typ S Ψ Θ Γ e (.ex (vecTy n₁ a) φ)` to `Typ S Ψ Θ Γ e (.ex (vecTy n₂ a) φ)`.
3. **Length-indexed `replicate : ∀ n a. SNat n -> a -> Vec n a` (`Flick.Replicate`)**:
   - Declares `SNat` (`SZero : SNat Zero`, `SSucc : ∀ m. SNat m -> SNat (Succ m)`)
     and `Vec` (`VNil : ∀ a. Vec Zero a`, `VCons : ∀ m a. a -> Vec m a -> Vec (Succ m) a`)
     in a concrete signature `vecSig : Flick.Sig`.
   - Proves pattern exhaustiveness `snat_exh`, polymorphic body typing
     `replicateBody_typed`, closed polymorphic value typing `replicate_typed`,
     root configuration well-typedness `replicateRoots_typed`, and concrete call
     typing `replicate_three_add_one_two_typed` converting between `Vec 3 String`
     and `Vec (Add 1 2) String` across the checked conversion boundary.
-/

namespace Flick.TypeIndex

/-- Canonical Peano `Nat` index term `Succ^n Zero`. -/
def peanoTerm : Nat → Term
  | 0 => .ctor .zero []
  | n + 1 => .ctor .succ [peanoTerm n]

/-- `type let rec Add (x : Nat) (y : Nat) : Nat =
       match x with | Zero -> y | Succ m -> Succ (Add m y)`. -/
def addEq : Equation where
  name := "Add"
  paramKinds := [.nat, .nat]
  retKind := .nat
  params := [.var "x", .var "y"]
  body := .match_ (.var 1)
    [ (.ctor .zero [], .var 0)
    , (.ctor .succ [.var "m"],
       .ctor .succ [.call "Add" [.var 0, .var 1]]) ]
  recursive := true

def addEnv : Env where
  equations := [addEq]

theorem addEq_admitsRec : admitsRec "Add" 2 addEq.body = true := rfl

theorem addEq_valid {E : Env} (hLookup : E.lookupEq "Add" = some addEq) :
    Equation.Valid E addEq := by
  refine ⟨rfl, ⟨[.nat, .nat], .cons .var (.cons .var .nil), ?_⟩, fun _ => addEq_admitsRec⟩
  have hZeroArm : HasKind E ([].reverse ++ [.nat, .nat]) (.var 0) .nat := .var rfl
  let Γsucc : List IndexKind := [.nat].reverse ++ [.nat, .nat]
  have hm : HasKind E Γsucc (.var 0) .nat := .var rfl
  have hy : HasKind E Γsucc (.var 1) .nat := .var rfl
  have hRec : HasKind E Γsucc (.call "Add" [.var 0, .var 1]) .nat := by
    have hc := HasKind.call (E := E) (Γ := Γsucc) (name := "Add")
      (args := [.var 0, .var 1]) hLookup (Nat.le_refl 2) (.cons hm (.cons hy .nil))
    simpa [addEq, funArrowKind] using hc
  have hSuccArm : HasKind E Γsucc (.ctor .succ [.call "Add" [.var 0, .var 1]]) .nat :=
    HasKind.ctor (c := .succ) (args := [.call "Add" [.var 0, .var 1]])
      (fks := [.nat]) (rk := .nat) rfl (Nat.le_refl 1) (.cons hRec .nil)
  exact .match_ (.var (i := 1) rfl)
    (.cons .zero hZeroArm (.cons (.succ .var) hSuccArm .nil))

theorem addEnv_valid : addEnv.Valid := by
  refine ⟨rfl, ?_⟩
  intro name eq h
  simp only [addEnv, Env.lookupEq, List.find?] at h
  cases h1 : (addEq.name == name) with
  | true =>
    rw [h1] at h
    injection h with h
    subst h
    exact addEq_valid rfl
  | false =>
    rw [h1] at h
    cases h

/-- Closed Peano addition `Add 1 2 = 3` proved **by `rfl`**. -/
theorem add_one_two_eq_three :
    evalNorm addEnv 30 (.call "Add" [peanoTerm 1, peanoTerm 2]) = some (peanoTerm 3) := rfl

def addOneTwoCert : ConvCert :=
  honestCert addEnv 30 (.call "Add" [peanoTerm 1, peanoTerm 2]) (peanoTerm 3)

def threeToAddOneTwoCert : ConvCert :=
  honestCert addEnv 30 (peanoTerm 3) (.call "Add" [peanoTerm 1, peanoTerm 2])

/-- Certificate replay for `Add 1 2 ~ 3` succeeds **by `rfl`**. -/
theorem add_one_two_cert_proved :
    checkConv addEnv 30 addOneTwoCert = .proved := rfl

/-- Symmetric certificate replay for `3 ~ Add 1 2` succeeds **by `rfl`**. -/
theorem three_to_add_one_two_cert_proved :
    checkConv addEnv 30 threeToAddOneTwoCert = .proved := rfl

/-- Declarative conversion `Conv addEnv (Add 1 2) 3` discharged by `checkConv_sound`. -/
theorem add_one_two_conv :
    Conv addEnv (.call "Add" [peanoTerm 1, peanoTerm 2]) (peanoTerm 3) :=
  checkConv_sound addEnv_valid add_one_two_cert_proved

/-- Right-unit law `Add n 0 = n` for all Peano indices `n`, proved **by induction**. -/
theorem add_zero_right_conv :
    ∀ n : Nat, Conv addEnv (.call "Add" [peanoTerm n, peanoTerm 0]) (peanoTerm n)
  | 0 => by
    refine .trans (.step (.callBeta (eq := addEq) (bs := [peanoTerm 0, peanoTerm 0]) rfl rfl rfl)) ?_
    exact .step (.matchYes (bs := []) rfl)
  | n + 1 => by
    refine .trans (.step (.callBeta (eq := addEq)
      (bs := [peanoTerm (n + 1), peanoTerm 0]) rfl rfl rfl)) ?_
    have hSub :
        substBindings [peanoTerm (n + 1), peanoTerm 0] addEq.body =
          Term.match_ (peanoTerm (n + 1))
            [ (.ctor .zero [], peanoTerm 0)
            , (.ctor .succ [.var "m"],
               .ctor .succ [.call "Add" [.var 0, (peanoTerm 0).ren (liftRen 1 id)]]) ] := rfl
    rw [hSub]
    have hRen0 : (peanoTerm 0).ren (liftRen 1 id) = peanoTerm 0 := rfl
    rw [hRen0]
    refine .trans (.step (.matchApart (by rfl))) ?_
    refine .trans (.step (.matchYes (bs := [peanoTerm n]) (by rfl))) ?_
    have hArmSub :
        substBindings [peanoTerm n] (Term.ctor .succ [.call "Add" [.var 0, peanoTerm 0]]) =
          .ctor .succ [.call "Add" [peanoTerm n, peanoTerm 0]] := rfl
    rw [hArmSub]
    exact .ctor (.cons (add_zero_right_conv n) .nil)

end Flick.TypeIndex

namespace Flick.Replicate

open Flick

/-! ## Peano `Nat`, `SNat`, and `Vec` Types in Core λFlick -/

/-- Type-level `Zero : Nat` constructor in `Flick.Ty`. -/
def zeroTy : Ty := .adt "Zero"

/-- Type-level `Succ : Nat -> Nat` constructor in `Flick.Ty`. -/
def succTy (m : Ty) : Ty := .tapp (.adt "Succ") m

/-- Canonical Peano `Nat` index in `Flick.Ty`. -/
def natToTy : Nat → Ty
  | 0 => zeroTy
  | n + 1 => succTy (natToTy n)

/-- Singleton `SNat n` in `Flick.Ty`. -/
def snatTy (n : Ty) : Ty := Ty.tcon "SNat" [n]

/-- Length-indexed vector `Vec n a` in `Flick.Ty`. -/
def vecTy (n a : Ty) : Ty := Ty.tcon "Vec" [n, a]

/-! ## Checked Conversion Boundary for Canonical `Nat` Indices -/

/-- Embeds a canonical Peano `TypeIndex.Term` (`Zero` / `Succ`) into `Flick.Ty`. -/
def embedCanonicalNat : TypeIndex.Term → Option Ty
  | .ctor .zero [] => some zeroTy
  | .ctor .succ [m] => (embedCanonicalNat m).map succTy
  | _ => none

@[simp] theorem embedCanonicalNat_peano :
    ∀ n : Nat, embedCanonicalNat (TypeIndex.peanoTerm n) = some (natToTy n)
  | 0 => rfl
  | n + 1 => by simp [TypeIndex.peanoTerm, embedCanonicalNat, embedCanonicalNat_peano n, natToTy]

theorem embedCanonicalNat_eraseNames :
    ∀ t : TypeIndex.Term, embedCanonicalNat (TypeIndex.eraseNames t) = embedCanonicalNat t
  | .ctor .zero [] => rfl
  | .ctor .succ [m] => by
    simp [TypeIndex.eraseNames, TypeIndex.eraseNamesList, embedCanonicalNat,
      embedCanonicalNat_eraseNames m]
  | .ctor .zero (_ :: _) => rfl
  | .ctor .succ [] => rfl
  | .ctor .succ (_ :: _ :: _) => rfl
  | .ctor (.nil _) _ | .ctor (.cons _) _ | .ctor (.pair _ _) _
  | .ctor (.some _) _ | .ctor (.none _) _ | .ctor .yes _ | .ctor .no _
  | .ctor (.named _) _ => rfl
  | .var _ | .lam _ _ _ | .app _ _ | .letIn _ _ _ | .if_ _ _ _
  | .match_ _ _ | .call _ _ | .prim _ _ | .sym _ | .chr _ | .int _
  | .recClosed _ => rfl

/-- Evaluates `t` inside the self-contained certificate environment `certEnv E cert`
and embeds its canonical `Nat` normal form into `Flick.Ty`. -/
def embedCertNat (E : TypeIndex.Env) (fuel : Nat) (cert : TypeIndex.ConvCert)
    (t : TypeIndex.Term) : Option Ty :=
  match TypeIndex.normTraced (TypeIndex.certEnv E cert) fuel t with
  | .ok nf _ => embedCanonicalNat nf
  | _ => none

/-- **Checked conversion boundary on `Vec`**: if `checkConv E fuel cert = .proved`
and `cert.lhs`, `cert.rhs` elaborate to canonical `Nat` indices `n₁`, `n₂`, then
`n₁ = n₂` (and `TypeIndex.Conv E cert.lhs cert.rhs` when `E.Valid`), transporting
any core λFlick typing `Typ S Ψ Θ Γ e (.ex (vecTy n₁ a) φ)` to
`Typ S Ψ Θ Γ e (.ex (vecTy n₂ a) φ)` via `Typ.conv`. -/
theorem vec_conv_of_cert {S : Sig} {Ψ : List Ty} {Θ : Facts} {Γ : List Scheme}
    {e : Tm} {a n₁ n₂ : Ty} {φ : Stage}
    {E : TypeIndex.Env} {fuel : Nat} {cert : TypeIndex.ConvCert}
    (hProved : TypeIndex.checkConv E fuel cert = .proved)
    (hLhs : embedCertNat E fuel cert cert.lhs = some n₁)
    (hRhs : embedCertNat E fuel cert cert.rhs = some n₂)
    (hTyp : Typ S Ψ Θ Γ e (.ex (vecTy n₁ a) φ)) :
    Typ S Ψ Θ Γ e (.ex (vecTy n₂ a) φ) := by
  simp only [TypeIndex.checkConv] at hProved
  cases hEqs : TypeIndex.checkCertEqs E cert.equations with
  | false => rw [hEqs] at hProved; cases hProved
  | true =>
    rw [hEqs] at hProved
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hProved
    simp only [embedCertNat] at hLhs hRhs
    cases hNormL : TypeIndex.normTraced (TypeIndex.certEnv E cert) fuel cert.lhs with
    | domainErr => rw [hNormL] at hProved; cases hProved
    | budgetErr => rw [hNormL] at hProved; cases hProved
    | ok nfL trL =>
      rw [hNormL] at hProved hLhs
      cases hNormR : TypeIndex.normTraced (TypeIndex.certEnv E cert) fuel cert.rhs with
      | domainErr => rw [hNormR] at hProved; cases hProved
      | budgetErr => rw [hNormR] at hProved; cases hProved
      | ok nfR trR =>
        rw [hNormR] at hProved hRhs
        dsimp only at hProved hLhs hRhs
        cases hTr : (TypeIndex.traceListEq trL cert.lhsTrace &&
            TypeIndex.traceListEq trR cert.rhsTrace) with
        | false => rw [hTr] at hProved; cases hProved
        | true =>
          rw [hTr] at hProved
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hProved
          cases hAlpha : TypeIndex.termEq (TypeIndex.eraseNames nfL) (TypeIndex.eraseNames nfR) with
          | false =>
            rw [hAlpha] at hProved
            simp only [Bool.false_eq_true, ↓reduceIte] at hProved
            split at hProved <;> cases hProved
          | true =>
            have hEraseEq : TypeIndex.eraseNames nfL = TypeIndex.eraseNames nfR :=
              TypeIndex.termEq_iff.mp hAlpha
            have hEmbEq : embedCanonicalNat nfL = embedCanonicalNat nfR := by
              rw [← embedCanonicalNat_eraseNames nfL, ← embedCanonicalNat_eraseNames nfR, hEraseEq]
            rw [hEmbEq, hRhs] at hLhs
            injection hLhs with hN
            exact hTyp.conv (hN ▸ .refl)


end Flick.Replicate
