prelude
import Init.Omega
import Anneal.MirSymExec.SymTree
import Spec
import Proof.Eval
import Proof.Common

/-! `Spec.Returns` and `BodyVerified` for single-leaf runs, by parameter types. -/

namespace Proof.Sig

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirTotal Anneal.MirSymExec
open Anneal.MirSymExecCall Anneal.MirSymExec.SymTree Proof.Eval Proof.Common

/-- The facts every single-leaf body brings: where it is, that it is admitted, and its run. -/
structure Leaf (p : Program) (defId : DefId) (b : Body) (args : List SymVal) (e : SymVal) : Prop where
  found : Trusted.MirSemantics.getElem? p.bodies defId = some b
  adm : BodyStaticAdmitted p b = true
  tree : symProgExecTree (entryProgForBody p defId) [] 64 (symProgEntry defId b args) =
    some (.ret e [])

theorem holds {p : Program} {env : SymEnv} {e : SymVal} {out : Val} (h : e.eval env = out) :
    SymTreeHolds p env (fun v => v = out) (.ret e []) := ⟨rfl, h⟩

theorem verified {p : Program} {defId : DefId} {body : Body} {args : List SymVal} {e : SymVal}
    (l : Leaf p defId body args e)
    (hCover : ∀ vals, ValidEntryArgs body vals → ∃ env, args.map (SymVal.eval env) = vals) :
    BodyVerified p defId body (fun _ => True) :=
  verified_of_tree l.found l.adm l.tree (fun _ => ⟨rfl, trivial⟩) hCover

/-! ## Arguments -/

def v64 (i : Nat) : SymVal := .scalar (.var i .i64 false)
def v32 (i : Nat) : SymVal := .scalar (.var i .i32 false)

theorem eval_v64 {vs : List Val} {i n : Nat} (he : envOf vs i = Spec.u64 n) (h : n < 2 ^ 64) :
    (v64 i).eval (envOf vs) = Spec.u64 n :=
  congrArg Val.scalar (eval_var64 he h)

theorem eval_v32 {vs : List Val} {i n : Nat} (he : envOf vs i = Spec.u32 n) (h : n < 2 ^ 32) :
    (v32 i).eval (envOf vs) = Spec.u32 n :=
  congrArg Val.scalar (eval_var32 he h)

/-- A valid `u64` argument. -/
theorem arg64 {v : Val} (h : checkVal v (.int .i64 false) = true) :
    ∃ n, n < 2 ^ 64 ∧ v = Spec.u64 n := int_arg h

/-- A valid `u32` argument. -/
theorem arg32 {v : Val} (h : checkVal v (.int .i32 false) = true) :
    ∃ n, n < 2 ^ 32 ∧ v = Spec.u32 n := int_arg h

theorem cover64 {body : Body} (hp : (body.locals.drop 1).take body.argumentCount = [.int .i64 false]) :
    ∀ vals, ValidEntryArgs body vals → ∃ env, [v64 0].map (SymVal.eval env) = vals := by
  intro vals hValid
  have h : checkArgsMatch vals [.int .i64 false] = true := by
    have := hValid; unfold ValidEntryArgs at this; rw [hp] at this; exact this
  match vals, h, args_length h with
  | [v], h, _ =>
    obtain ⟨n, hn, rfl⟩ := arg64 (args1 h)
    exact ⟨envOf [Spec.u64 n], by
      show [(v64 0).eval _] = _
      rw [eval_v64 (i := 0) rfl hn]⟩

theorem cover64_64 {body : Body}
    (hp : (body.locals.drop 1).take body.argumentCount = [.int .i64 false, .int .i64 false]) :
    ∀ vals, ValidEntryArgs body vals → ∃ env, [v64 0, v64 1].map (SymVal.eval env) = vals := by
  intro vals hValid
  have h : checkArgsMatch vals [.int .i64 false, .int .i64 false] = true := by
    have := hValid; unfold ValidEntryArgs at this; rw [hp] at this; exact this
  match vals, h, args_length h with
  | [v₀, v₁], h, _ =>
    obtain ⟨n₀, h₀, rfl⟩ := arg64 (args2 h).1
    obtain ⟨n₁, h₁, rfl⟩ := arg64 (args2 h).2
    exact ⟨envOf [Spec.u64 n₀, Spec.u64 n₁], by
      show [(v64 0).eval _, (v64 1).eval _] = _
      rw [eval_v64 (i := 0) rfl h₀, eval_v64 (i := 1) rfl h₁]⟩

theorem cover32 {body : Body} (hp : (body.locals.drop 1).take body.argumentCount = [.int .i32 false]) :
    ∀ vals, ValidEntryArgs body vals → ∃ env, [v32 0].map (SymVal.eval env) = vals := by
  intro vals hValid
  have h : checkArgsMatch vals [.int .i32 false] = true := by
    have := hValid; unfold ValidEntryArgs at this; rw [hp] at this; exact this
  match vals, h, args_length h with
  | [v], h, _ =>
    obtain ⟨n, hn, rfl⟩ := arg32 (args1 h)
    exact ⟨envOf [Spec.u32 n], by
      show [(v32 0).eval _] = _
      rw [eval_v32 (i := 0) rfl hn]⟩

theorem cover32_32 {body : Body}
    (hp : (body.locals.drop 1).take body.argumentCount = [.int .i32 false, .int .i32 false]) :
    ∀ vals, ValidEntryArgs body vals → ∃ env, [v32 0, v32 1].map (SymVal.eval env) = vals := by
  intro vals hValid
  have h : checkArgsMatch vals [.int .i32 false, .int .i32 false] = true := by
    have := hValid; unfold ValidEntryArgs at this; rw [hp] at this; exact this
  match vals, h, args_length h with
  | [v₀, v₁], h, _ =>
    obtain ⟨n₀, h₀, rfl⟩ := arg32 (args2 h).1
    obtain ⟨n₁, h₁, rfl⟩ := arg32 (args2 h).2
    exact ⟨envOf [Spec.u32 n₀, Spec.u32 n₁], by
      show [(v32 0).eval _, (v32 1).eval _] = _
      rw [eval_v32 (i := 0) rfl h₀, eval_v32 (i := 1) rfl h₁]⟩

theorem cover64_32_32 {body : Body}
    (hp : (body.locals.drop 1).take body.argumentCount =
      [.int .i64 false, .int .i32 false, .int .i32 false]) :
    ∀ vals, ValidEntryArgs body vals → ∃ env, [v64 0, v32 1, v32 2].map (SymVal.eval env) = vals := by
  intro vals hValid
  have h : checkArgsMatch vals [.int .i64 false, .int .i32 false, .int .i32 false] = true := by
    have := hValid; unfold ValidEntryArgs at this; rw [hp] at this; exact this
  match vals, h, args_length h with
  | [v₀, v₁, v₂], h, _ =>
    obtain ⟨n₀, h₀, rfl⟩ := arg64 (args3 h).1
    obtain ⟨n₁, h₁, rfl⟩ := arg32 (args3 h).2.1
    obtain ⟨n₂, h₂, rfl⟩ := arg32 (args3 h).2.2
    exact ⟨envOf [Spec.u64 n₀, Spec.u32 n₁, Spec.u32 n₂], by
      show [(v64 0).eval _, (v32 1).eval _, (v32 2).eval _] = _
      rw [eval_v64 (i := 0) rfl h₀, eval_v32 (i := 1) rfl h₁, eval_v32 (i := 2) rfl h₂]⟩

theorem cover0 {body : Body} (hp : (body.locals.drop 1).take body.argumentCount = []) :
    ∀ vals, ValidEntryArgs body vals → ∃ env, ([] : List SymVal).map (SymVal.eval env) = vals := by
  intro vals hValid
  have h : checkArgsMatch vals [] = true := by
    have := hValid; unfold ValidEntryArgs at this; rw [hp] at this; exact this
  match vals, h with
  | [], _ => exact ⟨envOf [], rfl⟩

/-! ## Returns -/

theorem returns {p : Program} {defId : DefId} {body : Body} {name : String} {args : List SymVal}
    {e : SymVal} {vals : List Val} {out : Val} (l : Leaf p defId body args e)
    (hId : body.identity = name)
    (hEval : args.map (SymVal.eval (envOf vals)) = vals)
    (hArgs : ValidEntryArgs body vals) (hOut : e.eval (envOf vals) = out) :
    Spec.Returns p name vals out :=
  returns_of_tree l.found hId l.adm hEval hArgs l.tree (holds hOut)

/-! ## Valid arguments -/

theorem valid64 {body : Body} (hp : (body.locals.drop 1).take body.argumentCount = [.int .i64 false])
    {w : Nat} (hw : w < 2 ^ 64) : ValidEntryArgs body [Spec.u64 w] := by
  unfold ValidEntryArgs; rw [hp]
  show (checkVal (Spec.u64 w) (.int .i64 false) && true) = true
  rw [checkVal_u64 hw]; rfl

theorem valid64_64 {body : Body}
    (hp : (body.locals.drop 1).take body.argumentCount = [.int .i64 false, .int .i64 false])
    {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : ValidEntryArgs body [Spec.u64 a, Spec.u64 b] := by
  unfold ValidEntryArgs; rw [hp]
  show (checkVal (Spec.u64 a) (.int .i64 false) && (checkVal (Spec.u64 b) (.int .i64 false) &&
    true)) = true
  rw [checkVal_u64 ha, checkVal_u64 hb]; rfl

theorem valid32 {body : Body} (hp : (body.locals.drop 1).take body.argumentCount = [.int .i32 false])
    {w : Nat} (hw : w < 2 ^ 32) : ValidEntryArgs body [Spec.u32 w] := by
  unfold ValidEntryArgs; rw [hp]
  show (checkVal (Spec.u32 w) (.int .i32 false) && true) = true
  rw [checkVal_u32 hw]; rfl

theorem valid32_32 {body : Body}
    (hp : (body.locals.drop 1).take body.argumentCount = [.int .i32 false, .int .i32 false])
    {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : ValidEntryArgs body [Spec.u32 a, Spec.u32 b] := by
  unfold ValidEntryArgs; rw [hp]
  show (checkVal (Spec.u32 a) (.int .i32 false) && (checkVal (Spec.u32 b) (.int .i32 false) &&
    true)) = true
  rw [checkVal_u32 ha, checkVal_u32 hb]; rfl

theorem valid64_32_32 {body : Body}
    (hp : (body.locals.drop 1).take body.argumentCount =
      [.int .i64 false, .int .i32 false, .int .i32 false])
    {a b c : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) :
    ValidEntryArgs body [Spec.u64 a, Spec.u32 b, Spec.u32 c] := by
  unfold ValidEntryArgs; rw [hp]
  show (checkVal (Spec.u64 a) (.int .i64 false) && (checkVal (Spec.u32 b) (.int .i32 false) &&
    (checkVal (Spec.u32 c) (.int .i32 false) && true))) = true
  rw [checkVal_u64 ha, checkVal_u32 hb, checkVal_u32 hc]; rfl

theorem valid0 {body : Body} (hp : (body.locals.drop 1).take body.argumentCount = []) :
    ValidEntryArgs body [] := by
  unfold ValidEntryArgs; rw [hp]; rfl

end Proof.Sig
