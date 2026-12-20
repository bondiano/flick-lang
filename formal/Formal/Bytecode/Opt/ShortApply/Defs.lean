import Formal.Bytecode.Opt.ClosureSpec

/-!
# Short Pure Application Splicing Transformation & Structural Lemmas (#981, Commit 3)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Candidate data when `bf` constructs a local short pure closure `calleeCode`
(`params = 2, code = [.drop 0, .ret 1]`), prepares a scalar argument across
local temporaries, and applies `fSlot` to `xSlot` into `dst`. -/
structure ShortApplyCand where
  fSlot : Nat
  calleeCode : CodeId
  t0 : Nat
  v : LitVal
  t1 : Nat
  xSlot : Nat
  dst : Nat
  rest : List BInstr

/-- True when `calleeCode` is a 2-parameter short pure forwarding closure
`[.drop 0, .ret 1]`. -/
def isShortIdentityClosure (bp : BProgram) (calleeCode : CodeId) : Bool :=
  match bp.getFunction calleeCode with
  | some fn => fn.params == 2 && decide (fn.code = [.drop 0, .ret 1])
  | none => false

/-- Recognizes a short-application candidate in `bf` when `calleeCode` is a
short pure 2-parameter closure and no jump enters interior PCs `1..6`. -/
def shortApplyCandidate (bp : BProgram) (bf : BFunction) : Option ShortApplyCand :=
  match bf.code with
  | .closure fSlot calleeCode [] :: .literal t0 v :: .dup t0_r t1
      :: .drop t0_d :: .dup t1_r xSlot :: .drop t1_d :: .apply dst fSlot_u xSlot_u :: rest =>
      if t0 == t0_r && t0 == t0_d && t1 == t1_r && t1 == t1_d
          && fSlot == fSlot_u && xSlot == xSlot_u
          && t1 != t0 && xSlot != t1 && xSlot != fSlot
          && isShortIdentityClosure bp calleeCode
          && codeAvoidsPc bf.code 1 && codeAvoidsPc bf.code 2
          && codeAvoidsPc bf.code 3 && codeAvoidsPc bf.code 4
          && codeAvoidsPc bf.code 5 && codeAvoidsPc bf.code 6 then
        some ⟨fSlot, calleeCode, t0, v, t1, xSlot, dst, rest⟩
      else none
  | _ => none

/-- Rewrites `bf` when `shortApplyCandidate bp bf` matches, replacing the
argument staging + `.apply` with `.guardInlined` + `.drop` + `.move` + `.jump 7`
falling back to `.apply` at `pc = 6`, preserving indices at `pc ≥ 7`. -/
def inlineShortApplyFn (bp : BProgram) (bf : BFunction) : BFunction :=
  match shortApplyCandidate bp bf with
  | some c =>
      { bf with code :=
          .closure c.fSlot c.calleeCode []
          :: .literal c.xSlot c.v
          :: .guardInlined (some (c.fSlot, c.calleeCode)) 6
          :: .drop c.fSlot
          :: .move c.dst c.xSlot
          :: .jump 7
          :: .apply c.dst c.fSlot c.xSlot
          :: c.rest }
  | none => bf

/-- True when `instr` does not already use Commit-3+ instructions. -/
def isPreShortApply : BInstr → Bool
  | .move .. | .jump .. | .guardInlined .. | .unpackOwned .. | .performScalar ..
  | .tryCall .. | .performUnitMemo ..
  | .callDirect .. | .tailCallDirect .. | .returnMulti ..
  | .listGetBranch .. | .stringCharCodeAtBranch .. | .compareOrdBranch ..
  | .seqNextBranch .. | .hamtGetBranch .. | .switchTag .. => false
  | _ => true

/-- Eligible image for `inlineShortApplies`: unique function IDs and no prior Commit-3 ops. -/
def canInlineShortApplies (bp : BProgram) : Bool :=
  nodupB (bp.functions.map Prod.fst) &&
  bp.directFunctions.isEmpty &&
  bp.functions.all (fun p => p.2.code.all isPreShortApply)

/-- Splices short pure applications onto local registers across `bp`. -/
def inlineShortApplies (bp : BProgram) : BProgram :=
  if canInlineShortApplies bp then
    { bp with functions := bp.functions.map fun (c, bf) => (c, inlineShortApplyFn bp bf) }
  else bp

theorem inlineShortApplies_shell (bp : BProgram) :
    (inlineShortApplies bp).shell = bp.shell := by
  unfold inlineShortApplies
  split
  · simp only [BProgram.shell, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨c, bf⟩ _
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    unfold inlineShortApplyFn
    split <;> rfl
  · rfl

theorem inlineShortApplies_dictPool (bp : BProgram) :
    (inlineShortApplies bp).dictPool = bp.dictPool := by
  unfold inlineShortApplies; split <;> rfl

theorem inlineShortApplies_globals (bp : BProgram) :
    (inlineShortApplies bp).globals = bp.globals := by
  unfold inlineShortApplies; split <;> rfl

theorem inlineShortApplies_getFunction_isSome (bp : BProgram) (c : CodeId) :
    ((inlineShortApplies bp).getFunction c).isSome = (bp.getFunction c).isSome := by
  unfold inlineShortApplies
  split
  · unfold BProgram.getFunction
    simp [List.find?_map, Function.comp_def]
  · rfl

theorem shell_getFunction_eq (bp : BProgram) (c : CodeId) :
    bp.shell.getFunction c =
      (bp.getFunction c).map (fun f => { params := List.range f.params, body := default }) := by
  simp [Program.getFunction, BProgram.shell, BProgram.getFunction, List.find?_map, Function.comp_def]

theorem getFunction_inlineShortApplies {bp : BProgram}
    (hcan : canInlineShortApplies bp = true) (code : CodeId) :
    (inlineShortApplies bp).getFunction code =
      (bp.getFunction code).map (inlineShortApplyFn bp) := by
  unfold inlineShortApplies
  rw [ite_eq_left hcan]
  unfold BProgram.getFunction
  exact find?_map_snd_eq (fun a => a == code) (inlineShortApplyFn bp) bp.functions

theorem isShortIdentityClosure_spec {bp : BProgram} {c : CodeId}
    (h : isShortIdentityClosure bp c = true) :
    ∃ slots, bp.getFunction c = some ⟨2, slots, [.drop 0, .ret 1]⟩ := by
  unfold isShortIdentityClosure at h
  cases hfn : bp.getFunction c with
  | none => rw [hfn] at h; nomatch h
  | some fn =>
      rcases fn with ⟨params, slots, code⟩
      rw [hfn] at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨slots, rfl⟩

theorem shortApplyCandidate_spec {bp : BProgram} {bf : BFunction} {cand : ShortApplyCand}
    (hc : shortApplyCandidate bp bf = some cand) :
    bf.code = .closure cand.fSlot cand.calleeCode []
      :: .literal cand.t0 cand.v
      :: .dup cand.t0 cand.t1
      :: .drop cand.t0
      :: .dup cand.t1 cand.xSlot
      :: .drop cand.t1
      :: .apply cand.dst cand.fSlot cand.xSlot
      :: cand.rest ∧
    cand.t1 ≠ cand.t0 ∧
    cand.xSlot ≠ cand.t1 ∧
    cand.xSlot ≠ cand.fSlot ∧
    isShortIdentityClosure bp cand.calleeCode = true ∧
    codeAvoidsPc bf.code 1 = true ∧
    codeAvoidsPc bf.code 2 = true ∧
    codeAvoidsPc bf.code 3 = true ∧
    codeAvoidsPc bf.code 4 = true ∧
    codeAvoidsPc bf.code 5 = true ∧
    codeAvoidsPc bf.code 6 = true := by
  unfold shortApplyCandidate at hc
  split at hc
  · rename_i fSl cC t0₀ v₀ t0_r t1₀ t0_d t1_r xSl t1_d dst₀ fSl_u xSl_u rest₀ heq
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
        hne1⟩, hne2⟩, hne3⟩, hid⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩
      simp only [Option.some.injEq] at hc
      subst hc
      exact ⟨heq, hne1, hne2, hne3, hid, ha1, ha2, ha3, ha4, ha5, ha6⟩
    · nomatch hc
  · nomatch hc

/-- True if `(code, pc)` is an interior PC `1..6` of a spliced function in `bp`. -/
def IsShortApplyMidPc (bp : BProgram) (code : CodeId) (pc : Nat) : Prop :=
  (pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 ∨ pc = 5 ∨ pc = 6) ∧
  ∃ bf cand, bp.getFunction code = some bf ∧ shortApplyCandidate bp bf = some cand

theorem not_shortApplyMid_zero (bp : BProgram) (c : CodeId) :
    ¬ IsShortApplyMidPc bp c 0 := by
  rintro ⟨h, _⟩; omega

theorem dropVal_litVal (fuel : Nat) (h : Heap) (v : LitVal) :
    h.dropVal fuel (litVal v) = h := by
  cases fuel <;> cases v <;> simp [Heap.dropVal, litVal]

theorem isReuseTokenVal_litVal (h : Heap) (v : LitVal) :
    isReuseTokenVal h (litVal v) = false := by
  cases v <;> simp [isReuseTokenVal, litVal]

theorem getLocal_setLocal_ne (f : Frame) (l₁ l₂ : Local) (v₁ : Val) (hne : l₁ ≠ l₂) :
    (f.setLocal l₁ v₁).getLocal l₂ = f.getLocal l₂ := by
  rcases f with ⟨blk, idx, locs, vs, its, dst, ev, pc⟩
  have hbe : (l₁ == l₂) = false := beq_false_of_ne hne
  simp [Frame.setLocal, Frame.getLocal, hbe]

theorem stepInstr_preShortApply_eq {bp bp' : BProgram}
    (hshell : bp'.shell = bp.shell)
    (hpool : bp'.dictPool = bp.dictPool)
    (hglob : bp'.globals = bp.globals)
    (hfn_some : ∀ c, (bp'.getFunction c).isSome = (bp.getFunction c).isSome)
    (s : State) (f : Frame) (rest : List Frame) {i : BInstr}
    (hpre : isPreShortApply i = true) :
    stepInstr bp' s f rest i = stepInstr bp s f rest i := by
  cases i <;>
    first
    | rfl
    | (simp only [stepInstr, stepFused, stepOpt, hshell, hpool, hglob, hfn_some]; done)
    | nomatch hpre

theorem no_shortApply_in_bp {bp : BProgram} (hcan : canInlineShortApplies bp = true)
    {code : CodeId} {pc : Nat} {i : BInstr} (hins : bp.instrAt code pc = some i) :
    isPreShortApply i = true := by
  unfold canInlineShortApplies at hcan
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

theorem actionSafe_to_macroCase_bad {Bad : CodeId → Nat → Prop} {bp bp' : BProgram} {s : State}
    (hnt : ¬ s.isTerminal)
    (heq : stepByteNoFuel bp' s = stepByteNoFuel bp s)
    (hsafe : ActionSafe Bad (stepByteNoFuel bp s)) :
    MacroCase bp bp' (fun x y => x = y ∧ StateSafe Bad x) s s := by
  cases hstep : stepByteNoFuel bp s with
  | stuck =>
      exact .stuck hstep (heq.trans hstep)
  | pure _ s' =>
      rw [hstep] at hsafe
      exact .pure (.succ hnt hstep (.zero s')) (.succ hnt (heq.trans hstep) (.zero s')) ⟨rfl, hsafe⟩
  | host _ _ _ =>
      rw [hstep] at hsafe
      exact .host hstep (heq.trans hstep) fun resp w => ⟨rfl, hsafe resp w⟩

end Flick.Bytecode
