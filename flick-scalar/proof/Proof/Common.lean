prelude
import Init.Omega
import Anneal.MirSymExec.SymTree
import Anneal.MirWp.Scalars
import Anneal.MirWp.Reflection
import Spec
import Proof.Eval

/-! From a symbolic run of a body to `Spec.Returns` and `BodyVerified`. -/

namespace Proof.Common

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirTotal Anneal.MirSymExec
open Anneal.MirSymExecCall Anneal.MirSymExec.SymTree Anneal.InitLemmas Proof.Eval

/-- The environment binding symbolic variable `i` to the `i`-th value. -/
def envOf : List Val → SymEnv
  | [] => fun _ => .unit
  | v :: vs => fun i => match i with
    | 0 => v
    | i + 1 => envOf vs i

/-- A symbolic run whose every leaf returns `out` makes the body return `out`. -/
theorem returns_of_tree {p : Program} {defId : DefId} {body : Body} {name : String}
    {args : List SymVal} {t : SymPathTree} {env : SymEnv} {out : Val} {vals : List Val}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hId : body.identity = name) (hAdm : BodyStaticAdmitted p body = true)
    (hEval : args.map (SymVal.eval env) = vals) (hArgs : ValidEntryArgs body vals)
    (hTree : symProgExecTree (entryProgForBody p defId) [] 64 (symProgEntry defId body args) =
      some t)
    (hHolds : SymTreeHolds (entryProgForBody p defId) env (fun v => v = out) t) :
    Spec.Returns p name vals out := by
  rw [← hEval] at hArgs
  have r := symProgExecTree_entry_eq_behavior hBody hAdm env hArgs hTree hHolds
  rw [hEval] at r
  exact ⟨defId, body, hBody, hId, r.2.2.2 _ rfl, r.2.2.1⟩

/-- A symbolic run that covers every valid argument list proves the body safe. -/
theorem verified_of_tree {p : Program} {defId : DefId} {body : Body}
    {args : List SymVal} {t : SymPathTree}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmitted p body = true)
    (hTree : symProgExecTree (entryProgForBody p defId) [] 64 (symProgEntry defId body args) =
      some t)
    (hHolds : ∀ env, SymTreeHolds (entryProgForBody p defId) env (fun _ => True) t)
    (hCover : ∀ vals, ValidEntryArgs body vals → ∃ env, args.map (SymVal.eval env) = vals) :
    BodyVerified p defId body (fun _ => True) :=
  bodyVerified_of_symProgExecTree hBody hAdm hTree fun vals hValid _ =>
    let ⟨env, h⟩ := hCover vals hValid
    ⟨env, h, hHolds env⟩

/-! ## Arguments -/

theorem checkVal_u64 {n : Nat} (h : n < 2 ^ 64) : checkVal (Spec.u64 n) (.int .i64 false) = true :=
  checkVal_scalar_of_toNat_lt (by rw [toNat_ofNat h, mod64]; exact h)

theorem checkVal_u32 {n : Nat} (h : n < 2 ^ 32) : checkVal (Spec.u32 n) (.int .i32 false) = true :=
  checkVal_scalar_of_toNat_lt (by rw [toNat_ofNat (Nat.lt_trans h (by decide)), mod32]; exact h)

/-- Every valid integer argument is the scalar of its value. -/
theorem int_arg {v : Val} {w : IntWidth} {s : Bool} (h : checkVal v (.int w s) = true) :
    ∃ n, n < intWidthModulus w ∧ v = .scalar ⟨w, s, BitVec.ofNat 128 n⟩ := by
  obtain ⟨bits, hv, ht⟩ := checkVal_int_iff.mp h
  refine ⟨bits.toNat, ?_, ?_⟩
  · have := toNat_truncateBits w bits
    rw [ht] at this
    rw [this]; exact Nat.mod_lt _ (intWidth_modulus_pos w)
  · rw [hv]; exact congrArg (fun b => Val.scalar ⟨w, s, b⟩) (bitVec_eq_of_toNat_eq
      (by rw [bv_toNat_ofNat_of_lt bits.isLt]))

theorem args1 {v : Val} {t : MirTy} (h : checkArgsMatch [v] [t] = true) : checkVal v t = true := by
  have h' : (checkVal v t && true) = true := h
  cases hc : checkVal v t <;> rw [hc] at h' <;> first | rfl | cases h'

theorem args2 {v₀ v₁ : Val} {t₀ t₁ : MirTy} (h : checkArgsMatch [v₀, v₁] [t₀, t₁] = true) :
    checkVal v₀ t₀ = true ∧ checkVal v₁ t₁ = true := by
  have h' : (checkVal v₀ t₀ && (checkVal v₁ t₁ && true)) = true := h
  cases h0 : checkVal v₀ t₀ <;> cases h1 : checkVal v₁ t₁ <;> rw [h0, h1] at h' <;> first
    | exact ⟨rfl, rfl⟩
    | cases h'

theorem args3 {v₀ v₁ v₂ : Val} {t₀ t₁ t₂ : MirTy}
    (h : checkArgsMatch [v₀, v₁, v₂] [t₀, t₁, t₂] = true) :
    checkVal v₀ t₀ = true ∧ checkVal v₁ t₁ = true ∧ checkVal v₂ t₂ = true := by
  have h' : (checkVal v₀ t₀ && (checkVal v₁ t₁ && (checkVal v₂ t₂ && true))) = true := h
  cases h0 : checkVal v₀ t₀ <;> cases h1 : checkVal v₁ t₁ <;> cases h2 : checkVal v₂ t₂ <;>
    rw [h0, h1, h2] at h' <;> first
    | exact ⟨rfl, rfl, rfl⟩
    | cases h'

/-- A valid argument list has the length of the parameter list. -/
theorem args_length : ∀ {vals : List Val} {tys : List MirTy},
    checkArgsMatch vals tys = true → vals.length = tys.length
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | v :: vs, t :: ts, h => by
    have h' : (checkVal v t && checkArgsMatch vs ts) = true := h
    cases hc : checkVal v t <;> rw [hc] at h'
    · cases h'
    · exact congrArg (· + 1) (args_length h')

end Proof.Common
