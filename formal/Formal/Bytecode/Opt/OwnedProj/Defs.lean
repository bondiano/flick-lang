import Formal.Bytecode.Opt.ShortApply

/-!
# Owned Projection & Constructor Unpacking Transformation & Lemmas (#981, Commit 4)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Candidate data when `bf` stages a constructor field, allocates `.construct`,
and immediately consumes it via `.project` + `.drop`. -/
structure OwnedProjCand where
  t0 : Nat
  v0 : LitVal
  t0b : Nat
  objSlot : Nat
  tag : Nat
  d0 : Nat
  rest : List BInstr

/-- Recognizes a guarded owned-projection candidate in `bf` when no jump enters
interior PCs `1..5`. -/
def ownedProjCandidate (bf : BFunction) : Option OwnedProjCand :=
  match bf.code with
  | .literal t0 v0 :: .dup t0_r t0b :: .drop t0_d
      :: .construct objSlot tag [t0b_u] [] .cell none
      :: .project d0 obj_p 0 :: .drop obj_d :: rest =>
      if t0 == t0_r && t0 == t0_d && t0b == t0b_u
          && objSlot == obj_p && objSlot == obj_d
          && t0b != t0 && d0 != objSlot
          && codeAvoidsPc bf.code 1 && codeAvoidsPc bf.code 2
          && codeAvoidsPc bf.code 3 && codeAvoidsPc bf.code 4
          && codeAvoidsPc bf.code 5 then
        some ⟨t0, v0, t0b, objSlot, tag, d0, rest⟩
      else none
  | _ => none

/-- Rewrites `bf` when `ownedProjCandidate bf` matches, replacing `.project + .drop`
with `.unpackOwned objSlot none [(0, d0)] 6` with fallback `.project + .drop + .jump 6`,
preserving indices at `pc ≥ 6`. -/
def optimizeOwnedProjFn (bf : BFunction) : BFunction :=
  match ownedProjCandidate bf with
  | some c =>
      { bf with code :=
          .literal c.t0b c.v0
          :: .construct c.objSlot c.tag [c.t0b] [] .cell none
          :: .unpackOwned c.objSlot none [(0, c.d0)] 6
          :: .project c.d0 c.objSlot 0
          :: .drop c.objSlot
          :: .jump 6
          :: c.rest }
  | none => bf

/-- True when `instr` does not already use Commit-4+ instructions. -/
def isPreOwnedProj : BInstr → Bool
  | .unpackOwned .. | .performScalar ..
  | .tryCall .. | .performUnitMemo ..
  | .callDirect .. | .tailCallDirect .. | .returnMulti ..
  | .listGetBranch .. | .stringCharCodeAtBranch .. | .compareOrdBranch ..
  | .seqNextBranch .. | .hamtGetBranch .. | .switchTag .. => false
  | _ => true

/-- Eligible image for `optimizeOwnedProj`: unique function IDs and no prior `.unpackOwned`. -/
def canOptimizeOwnedProj (bp : BProgram) : Bool :=
  nodupB (bp.functions.map Prod.fst) &&
  bp.directFunctions.isEmpty &&
  bp.functions.all (fun p => p.2.code.all isPreOwnedProj)

/-- Applies guarded owned-projection unpacking across `bp`. -/
def optimizeOwnedProj (bp : BProgram) : BProgram :=
  if canOptimizeOwnedProj bp then
    { bp with functions := bp.functions.map fun (c, bf) => (c, optimizeOwnedProjFn bf) }
  else bp

theorem optimizeOwnedProj_shell (bp : BProgram) :
    (optimizeOwnedProj bp).shell = bp.shell := by
  unfold optimizeOwnedProj
  split
  · simp only [BProgram.shell, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨c, bf⟩ _
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    unfold optimizeOwnedProjFn
    split <;> rfl
  · rfl

theorem optimizeOwnedProj_dictPool (bp : BProgram) :
    (optimizeOwnedProj bp).dictPool = bp.dictPool := by
  unfold optimizeOwnedProj; split <;> rfl

theorem optimizeOwnedProj_globals (bp : BProgram) :
    (optimizeOwnedProj bp).globals = bp.globals := by
  unfold optimizeOwnedProj; split <;> rfl

theorem optimizeOwnedProj_getFunction_isSome (bp : BProgram) (c : CodeId) :
    ((optimizeOwnedProj bp).getFunction c).isSome = (bp.getFunction c).isSome := by
  unfold optimizeOwnedProj
  split
  · unfold BProgram.getFunction
    simp [List.find?_map, Function.comp_def]
  · rfl

theorem getFunction_optimizeOwnedProj {bp : BProgram}
    (hcan : canOptimizeOwnedProj bp = true) (code : CodeId) :
    (optimizeOwnedProj bp).getFunction code =
      (bp.getFunction code).map optimizeOwnedProjFn := by
  unfold optimizeOwnedProj
  rw [ite_eq_left hcan]
  unfold BProgram.getFunction
  exact find?_map_snd_eq (fun a => a == code) optimizeOwnedProjFn bp.functions

theorem ownedProjCandidate_spec {bf : BFunction} {cand : OwnedProjCand}
    (hc : ownedProjCandidate bf = some cand) :
    bf.code = .literal cand.t0 cand.v0
      :: .dup cand.t0 cand.t0b
      :: .drop cand.t0
      :: .construct cand.objSlot cand.tag [cand.t0b] [] .cell none
      :: .project cand.d0 cand.objSlot 0
      :: .drop cand.objSlot
      :: cand.rest ∧
    cand.t0b ≠ cand.t0 ∧
    cand.d0 ≠ cand.objSlot ∧
    codeAvoidsPc bf.code 1 = true ∧
    codeAvoidsPc bf.code 2 = true ∧
    codeAvoidsPc bf.code 3 = true ∧
    codeAvoidsPc bf.code 4 = true ∧
    codeAvoidsPc bf.code 5 = true := by
  unfold ownedProjCandidate at hc
  split at hc
  · rename_i t0₀ v0₀ t0_r t0b₀ t0_d objS tg t0b_u d0₀ obj_p obj_d rest₀ heq
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hne1⟩, hne2⟩,
        ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩
      simp only [Option.some.injEq] at hc
      subst hc
      exact ⟨heq, hne1, hne2, ha1, ha2, ha3, ha4, ha5⟩
    · nomatch hc
  · nomatch hc

/-- True if `(code, pc)` is an interior PC `1..5` of a rewritten function in `bp`. -/
def IsOwnedProjMidPc (bp : BProgram) (code : CodeId) (pc : Nat) : Prop :=
  (pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 ∨ pc = 5) ∧
  ∃ bf cand, bp.getFunction code = some bf ∧ ownedProjCandidate bf = some cand

theorem not_ownedProjMid_zero (bp : BProgram) (c : CodeId) :
    ¬ IsOwnedProjMidPc bp c 0 := by
  rintro ⟨h, _⟩; omega

theorem stepInstr_preOwnedProj_eq {bp bp' : BProgram}
    (hshell : bp'.shell = bp.shell)
    (hpool : bp'.dictPool = bp.dictPool)
    (hglob : bp'.globals = bp.globals)
    (hfn_some : ∀ c, (bp'.getFunction c).isSome = (bp.getFunction c).isSome)
    (s : State) (f : Frame) (rest : List Frame) {i : BInstr}
    (hpre : isPreOwnedProj i = true) :
    stepInstr bp' s f rest i = stepInstr bp s f rest i := by
  cases i <;>
    first
    | rfl
    | (simp only [stepInstr, stepFused, stepOpt, hshell, hpool, hglob, hfn_some]; done)
    | nomatch hpre

theorem no_ownedProj_in_bp {bp : BProgram} (hcan : canOptimizeOwnedProj bp = true)
    {code : CodeId} {pc : Nat} {i : BInstr} (hins : bp.instrAt code pc = some i) :
    isPreOwnedProj i = true := by
  unfold canOptimizeOwnedProj at hcan
  simp only [Bool.and_eq_true] at hcan
  obtain ⟨_, hallFns⟩ := hcan
  unfold BProgram.instrAt BProgram.getFunction at hins
  cases hfnd : bp.functions.find? (fun p => p.1 == code) with
  | none => rw [hfnd] at hins; simp at hins
  | some p =>
      rw [hfnd] at hins
      simp only [Option.map_some, Option.bind_some] at hins
      have hp_mem : p ∈ bp.functions := List.mem_of_find?_eq_some hfnd
      have hcode_all := (List.all_eq_true.mp hallFns) p hp_mem
      exact (List.all_eq_true.mp hcode_all) i (List.mem_of_getElem? hins)

end Flick.Bytecode
