import Formal.Bytecode.Opt.SwitchTag.Defs

/-!
# Entry Macro-Step Lemma for Multi-Way Tagged Constructor Switch (`pc = 0`) (`#2250`)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- At `pc = 0` of a function matching `switchTagCandidate`, the base
`.matchBranch cand.obj cand.pat1 cand.t1 1` matches the folded
`.switchTag cand.obj [(cand.pat1, 0, 0, cand.t1), (cand.pat2, 0, 0, cand.t2)] cand.defPc`
step in `bp'` in a single step, reaching the identical state at `cand.t1` (or
halting identically on `.invalidLocal`). -/
theorem switchTag_entry_macro {bp : BProgram}
    (hcan : canOptimizeSwitchTag bp = true)
    {s : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {cand : SwitchTagCand}
    (hs : StateSafe (IsSwitchTagMidPc bp) s)
    (hrest_s : FramesSafe (IsSwitchTagMidPc bp) rest)
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, 0))
    (hfn : bp.getFunction code = some bf)
    (hcand : switchTagCandidate bf = some cand) :
    MacroCase bp (optimizeSwitchTag bp)
      (fun x y => x = y ∧ (x.isTerminal ∨ StateSafe (IsSwitchTagMidPc bp) x)) s s := by
  let bp' := optimizeSwitchTag bp
  have hfn' : bp'.getFunction code = some (optimizeSwitchTagFn bf) := by
    rw [getFunction_optimizeSwitchTag hcan code, hfn]; rfl
  obtain ⟨hcode, ht1, _, _, _⟩ := switchTagCandidate_spec hcand

  have hins0 : bp.instrAt code 0 = some (.matchBranch cand.obj cand.pat1 cand.t1 1) := by
    simp [BProgram.instrAt, hfn, hcode]
  have hins'0 : bp'.instrAt code 0 =
      some (.switchTag cand.obj [(cand.pat1, 0, 0, cand.t1), (cand.pat2, 0, 0, cand.t2)] cand.defPc) := by
    simp [BProgram.instrAt, hfn', optimizeSwitchTagFn, hcand]

  have hgl : ({ fr with pc := some (code, 1) } : Frame).getLocal cand.obj = fr.getLocal cand.obj := by
    cases fr; rfl

  cases hget : fr.getLocal cand.obj with
  | none =>
      let sFault := s.halt (.fault .invalidLocal)
      have hb0 : stepByteNoFuel bp s = .pure .op_match sFault := by
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins0,
                   stepInstr, stepFused, matchFlagVal, hgl, hget, sFault]
      have ho0 : stepByteNoFuel bp' s = .pure .op_match sFault := by
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins'0,
                   stepInstr, stepFused, stepOpt, hgl, hget, sFault]
      exact .pure (.succ hnt hb0 (.zero sFault)) (.succ hnt ho0 (.zero sFault))
        ⟨rfl, Or.inl ⟨.fault .invalidLocal, rfl⟩⟩
  | some v =>
      let allocRes := s.heap.alloc (.tagged 0 1 [.bool true] none)
      let h2 := allocRes.1.dropVal dropFuelConst allocRes.2
      let frOut : Frame := jump { fr with pc := some (code, 1) } cand.t1
      let sOut : State := { s with heap := h2, frames := frOut :: rest }
      have hb0 : stepByteNoFuel bp s = .pure .exit_branch_true sOut := by
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins0,
                   stepInstr, stepFused, matchFlagVal, hgl, hget, branchOn,
                   sOut, frOut, h2, allocRes]
      have ho0 : stepByteNoFuel bp' s = .pure .exit_branch_true sOut := by
        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins'0,
                   stepInstr, stepFused, stepOpt, hgl, hget,
                   sOut, frOut, h2, allocRes]
      have hsafeOut : StateSafe (IsSwitchTagMidPc bp) sOut := by
        refine ⟨?_, hs.mode, hs.conts, hs.fibers⟩
        intro g hg; simp only [sOut, List.mem_cons] at hg
        rcases hg with rfl | hg
        · intro c₂ pc₂ hpc₂ ⟨heq1, _⟩
          simp [frOut, jump] at hpc₂
          obtain ⟨rfl, rfl⟩ := hpc₂
          exact ht1 heq1
        · exact hrest_s g hg
      exact .pure (.succ hnt hb0 (.zero sOut)) (.succ hnt ho0 (.zero sOut))
        ⟨rfl, Or.inr hsafeOut⟩

end Flick.Bytecode
