import Formal.Bytecode.Opt.ClosedDict

/-!
# Closure Specialization Transformation & Structural Lemmas (#981, Commit 2)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Candidate data `(vTmp, v, dTmp, lbl, mTmp, dst, cTarget, rest)` when `bf`
constructs a dictionary entry, projects it via `.method`, drops the dictionary,
and captures the hoisted entry into `.closure dst cTarget [mTmp]`. -/
structure ClosureSpecCand where
  vTmp : Nat
  v : LitVal
  dTmp : Nat
  lbl : Nat
  mTmp : Nat
  dst : Nat
  cTarget : CodeId
  rest : List BInstr

/-- Recognizes a closure-specialization candidate in `bf` when `cTarget` is a
valid function in `bp` and no jump enters interior PCs `1..4`. -/
def closureSpecCandidate (bp : BProgram) (bf : BFunction) : Option ClosureSpecCand :=
  match bf.code with
  | .literal vTmp v :: .dictionary dTmp [(lbl, vSlot, false)]
      :: .method mTmp dSlot lbl2 :: .drop dDrop :: .closure dst cTarget [mSlot] :: rest =>
      if vTmp == vSlot && dTmp == dSlot && dTmp == dDrop && lbl == lbl2
          && mTmp == mSlot && mTmp != dTmp
          && (bp.getFunction cTarget).isSome
          && codeAvoidsPc bf.code 1 && codeAvoidsPc bf.code 2
          && codeAvoidsPc bf.code 3 && codeAvoidsPc bf.code 4 then
        some ⟨vTmp, v, dTmp, lbl, mTmp, dst, cTarget, rest⟩
      else none
  | _ => none

/-- Rewrites `bf` when `closureSpecCandidate bp bf` matches, replacing the
`[.method, .drop, .closure]` tail with guarded `.closureSpec ... 5` while
keeping code length and jump targets at `pc ≥ 5` unchanged. -/
def specializeClosureFn (bp : BProgram) (bf : BFunction) : BFunction :=
  match closureSpecCandidate bp bf with
  | some c =>
      { bf with code :=
          .literal c.vTmp c.v
          :: .dictionary c.dTmp [(c.lbl, c.vTmp, false)]
          :: .closureSpec c.dst c.cTarget c.cTarget [c.dTmp] [] [] [(0, c.lbl)] 5
          :: .drop c.dTmp
          :: .closure c.dst c.cTarget [c.mTmp]
          :: c.rest }
  | none => bf

/-- True when `instr` does not already use post-Commit-2 instructions. -/
def isPreClosureSpec : BInstr → Bool
  | .closureSpec .. | .move .. | .jump .. | .guardInlined ..
  | .unpackOwned .. | .performScalar ..
  | .tryCall .. | .performUnitMemo ..
  | .callDirect .. | .tailCallDirect .. | .returnMulti ..
  | .listGetBranch .. | .stringCharCodeAtBranch .. | .compareOrdBranch ..
  | .seqNextBranch .. | .hamtGetBranch .. | .switchTag .. => false
  | _ => true

/-- Eligible image for `specializeClosures`: unique function IDs and no prior `.closureSpec`. -/
def canSpecializeClosures (bp : BProgram) : Bool :=
  nodupB (bp.functions.map Prod.fst) &&
  bp.directFunctions.isEmpty &&
  bp.functions.all (fun p => p.2.code.all isPreClosureSpec)

/-- Specializes closures for known/hoisted dictionary entries across `bp`. -/
def specializeClosures (bp : BProgram) : BProgram :=
  if canSpecializeClosures bp then
    { bp with functions := bp.functions.map fun (c, bf) => (c, specializeClosureFn bp bf) }
  else bp

theorem specializeClosures_shell (bp : BProgram) :
    (specializeClosures bp).shell = bp.shell := by
  unfold specializeClosures
  split
  · simp only [BProgram.shell, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨c, bf⟩ _
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    unfold specializeClosureFn
    split <;> rfl
  · rfl

theorem find?_map_snd_eq {α β γ : Type} (p : α → Bool) (g : β → γ)
    (xs : List (α × β)) :
    ((xs.map fun (a, b) => (a, g b)).find? (fun x => p x.1)).map Prod.snd =
      ((xs.find? fun x => p x.1).map Prod.snd).map g := by
  simp [List.find?_map, Function.comp_def]

theorem specializeClosures_dictPool (bp : BProgram) :
    (specializeClosures bp).dictPool = bp.dictPool := by
  unfold specializeClosures; split <;> rfl

theorem specializeClosures_globals (bp : BProgram) :
    (specializeClosures bp).globals = bp.globals := by
  unfold specializeClosures; split <;> rfl

theorem specializeClosures_getFunction_isSome (bp : BProgram) (c : CodeId) :
    ((specializeClosures bp).getFunction c).isSome = (bp.getFunction c).isSome := by
  unfold specializeClosures
  split
  · unfold BProgram.getFunction
    simp [List.find?_map, Function.comp_def]
  · rfl

theorem closureSpecCandidate_spec {bp : BProgram} {bf : BFunction} {cand : ClosureSpecCand}
    (hc : closureSpecCandidate bp bf = some cand) :
    bf.code = .literal cand.vTmp cand.v
      :: .dictionary cand.dTmp [(cand.lbl, cand.vTmp, false)]
      :: .method cand.mTmp cand.dTmp cand.lbl
      :: .drop cand.dTmp
      :: .closure cand.dst cand.cTarget [cand.mTmp]
      :: cand.rest ∧
    cand.mTmp ≠ cand.dTmp ∧
    (bp.getFunction cand.cTarget).isSome = true ∧
    codeAvoidsPc bf.code 1 = true ∧
    codeAvoidsPc bf.code 2 = true ∧
    codeAvoidsPc bf.code 3 = true ∧
    codeAvoidsPc bf.code 4 = true := by
  unfold closureSpecCandidate at hc
  split at hc
  · rename_i vT v₀ dT lbl₀ vSl mT dSl lbl₂ dDr dst₀ cT mSl rest₀ heq
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hne⟩, hfn⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩
      simp only [Option.some.injEq] at hc
      subst hc
      exact ⟨heq, hne, hfn, ha1, ha2, ha3, ha4⟩
    · nomatch hc
  · nomatch hc

/-- True if `(code, pc)` is an interior PC `1..4` of a specialized function in `bp`. -/
def IsClosureSpecMidPc (bp : BProgram) (code : CodeId) (pc : Nat) : Prop :=
  (pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4) ∧
  ∃ bf cand, bp.getFunction code = some bf ∧ closureSpecCandidate bp bf = some cand

theorem not_closureSpecMid_zero (bp : BProgram) (c : CodeId) :
    ¬ IsClosureSpecMidPc bp c 0 := by
  rintro ⟨h, _⟩; omega

theorem getLocal_setLocal_self (f : Frame) (l : Local) (v : Val) :
    (f.setLocal l v).getLocal l = some v := by
  cases f; simp [Frame.setLocal, Frame.getLocal]

theorem takeLocal_setLocal_ne (f : Frame) (l₁ l₂ : Local) (v₁ : Val) (hne : l₁ ≠ l₂) :
    (f.setLocal l₁ v₁).takeLocal l₂ =
      (f.takeLocal l₂).map fun (v₂, f') => (v₂, f'.setLocal l₁ v₁) := by
  rcases f with ⟨blk, idx, locs, vs, its, dst, ev, pc⟩
  have hbe : (l₁ == l₂) = false := beq_false_of_ne hne
  have hbe' : (l₂ == l₁) = false := beq_false_of_ne hne.symm
  simp only [Frame.setLocal, Frame.takeLocal, List.find?_cons, hbe]
  cases hf : locs.find? (fun p => p.1 == l₂) with
  | none => rfl
  | some pv =>
      rcases pv with ⟨k, v₂⟩
      simp [Frame.takeLocal.removeFirst, hbe]

theorem dupVal_litVal (fuel : Nat) (h : Heap) (v : LitVal) :
    h.dupVal fuel (litVal v) = h := by
  cases fuel <;> cases v <;> simp [Heap.dupVal, litVal]

theorem isReuseTokenVal_alloc_dict (h : Heap) (es : List (Nat × Bool × Val)) :
    isReuseTokenVal (h.alloc (.dict es)).1 (h.alloc (.dict es)).2 = false := by
  simp [Heap.alloc, isReuseTokenVal, Heap.get]

theorem resolveHoisted_singleton_dict (h : Heap) (lbl : Nat) (v : Val) :
    let allocRes := h.alloc (.dict [(lbl, false, v)])
    resolveHoisted allocRes.1 [allocRes.2] [(0, lbl)] = some [v] := by
  simp [Heap.alloc, resolveHoisted, Heap.get]

theorem stepInstr_preClosureSpec_eq {bp bp' : BProgram}
    (hshell : bp'.shell = bp.shell)
    (hpool : bp'.dictPool = bp.dictPool)
    (hglob : bp'.globals = bp.globals)
    (s : State) (f : Frame) (rest : List Frame) {i : BInstr}
    (hpre : isPreClosureSpec i = true) :
    stepInstr bp' s f rest i = stepInstr bp s f rest i := by
  cases i <;>
    first
    | rfl
    | (simp only [stepInstr, stepFused, stepOpt, hshell, hpool, hglob]; done)
    | nomatch hpre

theorem getFunction_specializeClosures {bp : BProgram}
    (hcan : canSpecializeClosures bp = true) (code : CodeId) :
    (specializeClosures bp).getFunction code =
      (bp.getFunction code).map (specializeClosureFn bp) := by
  unfold specializeClosures
  rw [ite_eq_left hcan]
  unfold BProgram.getFunction
  exact find?_map_snd_eq (fun a => a == code) (specializeClosureFn bp) bp.functions

theorem no_closureSpec_in_bp {bp : BProgram} (hcan : canSpecializeClosures bp = true)
    {code : CodeId} {pc : Nat} {i : BInstr} (hins : bp.instrAt code pc = some i) :
    isPreClosureSpec i = true := by
  unfold canSpecializeClosures at hcan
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

theorem actionSafe_to_macroCase_cs {bp bp' : BProgram} {s : State}
    (hnt : ¬ s.isTerminal)
    (heq : stepByteNoFuel bp' s = stepByteNoFuel bp s)
    (hsafe : ActionSafe (IsClosureSpecMidPc bp) (stepByteNoFuel bp s)) :
    MacroCase bp bp' (fun x y => x = y ∧ StateSafe (IsClosureSpecMidPc bp) x) s s := by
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
