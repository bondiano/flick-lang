import Formal.Bytecode.Opt.DirectCall

/-!
# Scalarized Aggregate Calling-Convention Definitions (`#1819`)

Recognizes calls that construct an inline 2-field aggregate (`ValueRep.aggregate`),
pass it to a 1-parameter callee that immediately projects both fields and returns
a 2-field aggregate, and immediately unpacks the returned aggregate in the caller.

Synthesizes a fresh multi-return direct entry point `scalCode` in
`bp.directFunctions` with body `[.returnMulti [0, 1]]` and rewrites the call site
to guarded `BInstr.callDirect [d0, d1] scalCode [a0, a1] [] 6` (with `Dest.bindMulti`),
eliminating both input and output aggregate constructions and projections while
keeping the exact fallback at `pc = 3..5`.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Candidate data for scalarizing a 2-field aggregate call and return site. -/
structure ScalarizeCand where
  a0 : Nat
  v0 : LitVal
  a1 : Nat
  v1 : LitVal
  aggIn : Nat
  tagIn : Nat
  aggOut : Nat
  calleeCode : CodeId
  tagOut : Nat
  d0 : Nat
  d1 : Nat
  rest : List BInstr

/-- Computes a `CodeId` strictly greater than every function ID defined in `bp.functions`. -/
def freshDirectCodeId (bp : BProgram) : CodeId :=
  (bp.functions.map Prod.fst).foldl max 0 + 1

/-- The synthesized 2-arg, 2-return scalarized entry point (`[.returnMulti [0, 1]]`). -/
def scalarizeRetFn : BFunction :=
  { params := 2, slots := 2, code := [.returnMulti [0, 1]] }

/-- Recognizes a 1-parameter aggregate-unpacking/repacking callee returning a
2-field inline aggregate (`ValueRep.aggregate`). -/
def extractScalarizeCallee (bf : BFunction) : Option Nat :=
  if bf.params == 1 then
    match bf.code with
    | [.project 1 0 0, .projectOwned 2 0 1,
       .construct 3 tagOut [1, 2] [] .aggregate none, .ret 3] => some tagOut
    | _ => none
  else none

/-- Recognizes a scalarized aggregate call & multi-return candidate at `pc = 0`
of `bf` when no jump enters interior PCs `1..5`. -/
def scalarizeCandidate (bp : BProgram) (bf : BFunction) : Option ScalarizeCand :=
  match bf.code with
  | .literal a0 v0
      :: .literal a1 v1
      :: .construct aggIn tagIn [a0_u, a1_u] [] .aggregate none
      :: .call aggOut calleeCode [aggIn_u]
      :: .project d0 aggOut_u0 0
      :: .projectOwned d1 aggOut_u1 1
      :: rest =>
      if a0 == a0_u && a1 == a1_u && aggIn == aggIn_u
          && aggOut == aggOut_u0 && aggOut == aggOut_u1
          && a1 != a0 && d0 != aggOut
          && codeAvoidsPc bf.code 1 && codeAvoidsPc bf.code 2
          && codeAvoidsPc bf.code 3 && codeAvoidsPc bf.code 4
          && codeAvoidsPc bf.code 5 then
        match bp.getFunction calleeCode >>= extractScalarizeCallee with
        | some tagOut =>
            some ⟨a0, v0, a1, v1, aggIn, tagIn, aggOut, calleeCode, tagOut, d0, d1, rest⟩
        | none => none
      else none
  | _ => none

/-- Rewrites `bf` when `scalarizeCandidate bp bf` matches, replacing the
aggregate construction + call + projections with guarded
`.callDirect [d0, d1] scalCode [a0, a1] [] 6` while preserving code length and
indices at `pc ≥ 6`. -/
def optimizeScalarizeFn (bp : BProgram) (scalCode : CodeId) (bf : BFunction) : BFunction :=
  match scalarizeCandidate bp bf with
  | some c =>
      { bf with code :=
          .literal c.a0 c.v0
          :: .literal c.a1 c.v1
          :: .callDirect [c.d0, c.d1] scalCode [c.a0, c.a1] [] 6
          :: .call c.aggOut c.calleeCode [c.aggIn]
          :: .project c.d0 c.aggOut 0
          :: .projectOwned c.d1 c.aggOut 1
          :: c.rest }
  | none => bf

def isPreScalarize (scalCode : CodeId) : BInstr → Bool
  | .callDirect _ c _ _ _ | .tailCallDirect _ c _ _ _ => c != scalCode
  | .returnMulti .. | .listGetBranch .. | .stringCharCodeAtBranch .. | .compareOrdBranch ..
  | .seqNextBranch .. | .hamtGetBranch .. | .switchTag .. => false
  | _ => true

def canScalarizeCalls (bp : BProgram) : Bool :=
  let scalCode := freshDirectCodeId bp
  nodupB (bp.functions.map Prod.fst) &&
  bp.directFunctions.isEmpty &&
  bp.functions.all (fun p => p.2.code.all (isPreScalarize scalCode))

/-- Scalarizes eligible aggregate argument/return call sites across `bp`,
registering the synthesized `returnMulti` entry point in `directFunctions` (`#1819`). -/
def optimizeScalarizeCalls (bp : BProgram) : BProgram :=
  if canScalarizeCalls bp then
    let scalCode := freshDirectCodeId bp
    { bp with
      functions := bp.functions.map fun (c, bf) => (c, optimizeScalarizeFn bp scalCode bf)
      directFunctions := [(scalCode, scalarizeRetFn)] }
  else bp

theorem foldl_max_ge_init (xs : List Nat) (init : Nat) :
    init ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
      exact Nat.le_trans (Nat.le_max_left init x) (ih (max init x))

theorem foldl_max_ge_mem {xs : List Nat} {x : Nat} (hx : x ∈ xs) (init : Nat) :
    x ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.le_trans (Nat.le_max_right init x) (foldl_max_ge_init ys (max init x))
      · exact ih hx (max init y)

theorem freshDirectCodeId_not_mem (bp : BProgram) (p : CodeId × BFunction)
    (hp : p ∈ bp.functions) : p.1 ≠ freshDirectCodeId bp := by
  have hmem : p.1 ∈ bp.functions.map Prod.fst := List.mem_map_of_mem hp
  have hle : p.1 ≤ (bp.functions.map Prod.fst).foldl max 0 := foldl_max_ge_mem hmem 0
  exact Nat.ne_of_lt (Nat.lt_succ_of_le hle)

theorem getFunction_freshDirectCodeId_none (bp : BProgram) :
    bp.getFunction (freshDirectCodeId bp) = none := by
  unfold BProgram.getFunction
  cases hf : bp.functions.find? (fun p => p.1 == freshDirectCodeId bp) with
  | none => rfl
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have heq : p.1 = freshDirectCodeId bp := by
        simpa using List.find?_some hf
      exact False.elim (freshDirectCodeId_not_mem bp p hmem heq)

theorem optimizeScalarizeCalls_shell (bp : BProgram) :
    (optimizeScalarizeCalls bp).shell = bp.shell := by
  unfold optimizeScalarizeCalls
  split
  · simp only [BProgram.shell, List.map_map]
    congr 1; apply List.map_congr_left
    rintro ⟨c, bf⟩ _; dsimp [Function.comp]
    unfold optimizeScalarizeFn
    cases scalarizeCandidate bp bf <;> rfl
  · rfl

theorem optimizeScalarizeCalls_globals (bp : BProgram) :
    (optimizeScalarizeCalls bp).globals = bp.globals := by
  unfold optimizeScalarizeCalls; split <;> rfl

theorem optimizeScalarizeCalls_dictPool (bp : BProgram) :
    (optimizeScalarizeCalls bp).dictPool = bp.dictPool := by
  unfold optimizeScalarizeCalls; split <;> rfl

theorem getFunction_optimizeScalarizeCalls {bp : BProgram}
    (hcan : canScalarizeCalls bp = true) (code : CodeId) :
    (optimizeScalarizeCalls bp).getFunction code =
      (bp.getFunction code).map (optimizeScalarizeFn bp (freshDirectCodeId bp)) := by
  simp only [optimizeScalarizeCalls, hcan, ↓reduceIte, BProgram.getFunction]
  induction bp.functions with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨c, bf⟩
      dsimp only [List.map, List.find?]
      cases c == code
      · exact ih
      · rfl

theorem getDirectFunction_optimizeScalarizeCalls_eq {bp : BProgram}
    (hcan : canScalarizeCalls bp = true) :
    (optimizeScalarizeCalls bp).getDirectFunction (freshDirectCodeId bp) = some scalarizeRetFn := by
  simp [optimizeScalarizeCalls, hcan, BProgram.getDirectFunction]

theorem getDirectFunction_optimizeScalarizeCalls_ne {bp : BProgram}
    (hcan : canScalarizeCalls bp = true) {c : CodeId} (hne : c ≠ freshDirectCodeId bp) :
    (optimizeScalarizeCalls bp).getDirectFunction c = none := by
  have hbe : (freshDirectCodeId bp == c) = false := beq_false_of_ne hne.symm
  simp [optimizeScalarizeCalls, hcan, BProgram.getDirectFunction, hbe]

theorem optimizeScalarizeFn_params (bp : BProgram) (scalCode : CodeId) (bf : BFunction) :
    (optimizeScalarizeFn bp scalCode bf).params = bf.params := by
  unfold optimizeScalarizeFn
  cases scalarizeCandidate bp bf <;> rfl

theorem extractScalarizeCallee_spec {bf : BFunction} {tagOut : Nat}
    (h : extractScalarizeCallee bf = some tagOut) :
    bf.params = 1 ∧
    bf.code = [.project 1 0 0, .projectOwned 2 0 1,
               .construct 3 tagOut [1, 2] [] .aggregate none, .ret 3] := by
  unfold extractScalarizeCallee at h
  split at h
  · rename_i hp
    have hp1 : bf.params = 1 := by simpa using hp
    split at h
    · rename_i tO hcode
      injection h with hEq; subst hEq
      exact ⟨hp1, hcode⟩
    · nomatch h
  · nomatch h

theorem scalarizeCandidate_spec {bp : BProgram} {bf : BFunction} {cand : ScalarizeCand}
    (hc : scalarizeCandidate bp bf = some cand) :
    bf.code =
      .literal cand.a0 cand.v0
      :: .literal cand.a1 cand.v1
      :: .construct cand.aggIn cand.tagIn [cand.a0, cand.a1] [] .aggregate none
      :: .call cand.aggOut cand.calleeCode [cand.aggIn]
      :: .project cand.d0 cand.aggOut 0
      :: .projectOwned cand.d1 cand.aggOut 1
      :: cand.rest ∧
    cand.a1 ≠ cand.a0 ∧
    cand.d0 ≠ cand.aggOut ∧
    (∃ calleeFn, bp.getFunction cand.calleeCode = some calleeFn ∧
      calleeFn.params = 1 ∧
      calleeFn.code = [.project 1 0 0, .projectOwned 2 0 1,
                       .construct 3 cand.tagOut [1, 2] [] .aggregate none, .ret 3]) ∧
    codeAvoidsPc bf.code 1 = true ∧
    codeAvoidsPc bf.code 2 = true ∧
    codeAvoidsPc bf.code 3 = true ∧
    codeAvoidsPc bf.code 4 = true ∧
    codeAvoidsPc bf.code 5 = true := by
  unfold scalarizeCandidate at hc
  split at hc
  · rename_i a0 v0 a1 v1 aggIn tagIn a0_u a1_u aggOut calleeCode aggIn_u d0 aggOut_u0 d1 aggOut_u1 rest hcode
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      rcases hcond with
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hne01⟩, hne_d0⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩
      cases hcb : bp.getFunction calleeCode with
      | none => rw [hcb] at hc; nomatch hc
      | some calleeFn =>
          rw [hcb] at hc; simp only [Bind.bind, Option.bind] at hc
          cases hex : extractScalarizeCallee calleeFn with
          | none => rw [hex] at hc; nomatch hc
          | some tagOut =>
              rw [hex] at hc
              injection hc with hEq; subst hEq
              obtain ⟨hcp, hcc⟩ := extractScalarizeCallee_spec hex
              exact ⟨hcode, hne01, hne_d0, ⟨calleeFn, hcb, hcp, hcc⟩, ha1, ha2, ha3, ha4, ha5⟩
    · nomatch hc
  · nomatch hc

end Flick.Bytecode
