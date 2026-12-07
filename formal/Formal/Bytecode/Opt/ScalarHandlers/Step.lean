import Formal.Bytecode.Opt.ScalarHandlers.Defs

/-!
# Macro-Step Soundness for `BInstr.performScalar` (`#981`, Commit 5)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

set_option maxHeartbeats 600000 in
/-- When `scalarPerformFast` hits at `(code, pc)`, 5 pure steps in `bp`
(`stepPerform` -> `.projectOwned` -> `.drop` -> `.neg` -> `.ret`) match
1 pure `.performScalar` step in `optimizeScalarHandlers bp`, reaching the
identical state `sFast`. -/
theorem performScalar_hit_macro {bp : BProgram}
    (hcan : canOptimizeScalar bp = true)
    {s sFast : State} {fr : Frame} {rest : List Frame}
    {code : CodeId} {pc dst effect op arg : Nat}
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, pc))
    (hins : bp.instrAt code pc = some (.perform dst effect op [] [arg]))
    (hfast : scalarPerformFast bp
      { s with frames := { fr with pc := some (code, pc + 1) } :: rest }
      { fr with pc := some (code, pc + 1) } rest dst effect op arg = some sFast) :
    MacroCase bp (optimizeScalarHandlers bp) Eq s s := by
  let bp' := optimizeScalarHandlers bp
  let fAdv : Frame := { fr with pc := some (code, pc + 1) }
  let sBase : State := { s with frames := fAdv :: rest }
  have hins' : bp'.instrAt code pc = some (.performScalar dst effect op arg) := by
    rw [instrAt_optimizeScalarHandlers hcan, hins]; rfl
  obtain ⟨w⟩ := scalarPerformFast_spec hfast
  obtain ⟨hp2, harm_code⟩ := scalarArmNum_spec w.hnum

  have hsB_eq : { s with mode := .running, frames := fAdv :: rest } = sBase := by
    cases s; dsimp only at hm; subst hm; rfl

  -- Single optimized step in `bp'`
  have hs'1 : stepByteNoFuel bp' s = .pure .handler_tail sFast := by
    unfold stepByteNoFuel stepNoFuel
    simp only [hm, stepCode, hfr, hpc, hins', stepInstr, stepFused, stepOpt]
    rw [hsB_eq, scalarPerformFast_optimizeScalarHandlers hcan, hfast]

  -- 5 base steps in `bp`
  have hshell_arm : bp.shell.getFunction w.armCode =
      some { params := [0, 1], body := default } := by
    simp [shell_getFunction_eq bp w.armCode, w.harm, hp2]; rfl
  have hget_base : s.heap.get w.cid = some ⟨w.rc, .closure w.armCode [.int w.c0]⟩ := w.hget
  have hinc_get : (s.heap.incRc w.cid).get w.cid =
      some ⟨w.rc + 1, .closure w.armCode [.int w.c0]⟩ :=
    heap_get_incRc_self hget_base
  have hshell_bc : bp.shell.bytecode = true := rfl

  let hDup := s.heap.dupVal dropFuelConst (.obj w.cid)
  let armFr0 : Frame :=
    { block := default
      atIdx := 0
      locals := [(0, .obj w.cid), (1, .int w.x)]
      vars := []
      iters := []
      dest := .bind dst
      evidence := s.currentEvidence
      pc := some (w.armCode, 0) }
  let s1b : State :=
    { s with mode := .running, heap := hDup, frames := armFr0 :: w.f1 :: rest }
  have hs1b : stepByteNoFuel bp s = .pure .handler_tail s1b := by
    unfold stepByteNoFuel stepNoFuel
    simp only [hm, stepCode, hfr, hpc, hins, stepInstr, stepOp]
    rw [hsB_eq]
    unfold stepPerform
    have hfind' : findHandlerFrame sBase effect op [] (w.f1 :: rest) =
        some (w.above, w.hFrame, w.below, w.act, w.iop) := w.hfind
    simp only [List.nil_append, takeLocals, w.htake]
    rw [hfind']
    dsimp only
    rw [w.hcls, w.hfnv]
    simp only [List.headD_cons, applyClosureVal]
    have hdup_eq : sBase.heap.dupVal dropFuelConst (.obj w.cid) = s.heap.incRc w.cid := rfl
    rw [hdup_eq, hinc_get]
    simp only [pushCallFrame, hshell_arm, List.length_cons, List.length_nil,
               bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
               Program.enterFrame, hshell_bc, List.zip, List.zipWith,
               s1b, armFr0, hDup, sBase]
    rfl
  have hnt1b : ¬ s1b.isTerminal := by rintro ⟨_, hout⟩; simp [s1b] at hout

  have ha0 : bp.instrAt w.armCode 0 = some (.projectOwned 2 0 0) := by
    simp [BProgram.instrAt, w.harm, harm_code]
  have ha1 : bp.instrAt w.armCode 1 = some (.drop 2) := by
    simp [BProgram.instrAt, w.harm, harm_code]
  have ha2 : bp.instrAt w.armCode 2 = some (.neg 3 w.num 1) := by
    simp [BProgram.instrAt, w.harm, harm_code]
  have ha3 : bp.instrAt w.armCode 3 = some (.ret 3) := by
    simp [BProgram.instrAt, w.harm, harm_code]

  let hAfterDrop := hDup.dropVal dropFuelConst (.obj w.cid)
  let armFr1 : Frame :=
    { armFr0 with locals := [(2, .int w.c0), (1, .int w.x)], pc := some (w.armCode, 1) }
  let s2b : State :=
    { s with mode := .running, heap := hAfterDrop, frames := armFr1 :: w.f1 :: rest }
  have hs2b : stepByteNoFuel bp s1b = .pure .op_project s2b := by
    have hpf : projectField hDup (.obj w.cid) 0 = some (.int w.c0) := by
      simp [projectField, hDup, Heap.dupVal, hinc_get]
    have hdup_c0 : hDup.dupVal dropFuelConst (.int w.c0) = hDup := rfl
    simp only [stepByteNoFuel, stepNoFuel, s1b, stepCode, ha0,
               stepInstr, stepFused, armFr0, Frame.takeLocal, List.find?,
               beq_self_eq_true, Frame.takeLocal.removeFirst, ↓reduceIte,
               hpf, hdup_c0, storeTop, Frame.setLocal, s2b, armFr1, hAfterDrop]
  have hnt2b : ¬ s2b.isTerminal := by rintro ⟨_, hout⟩; simp [s2b] at hout

  let armFr2 : Frame :=
    { armFr0 with locals := [(1, .int w.x)], pc := some (w.armCode, 2) }
  let s3b : State :=
    { s with mode := .running, heap := hAfterDrop, frames := armFr2 :: w.f1 :: rest }
  have hs3b : stepByteNoFuel bp s2b = .pure .instr_drop s3b := by
    have hdrop_c0 : hAfterDrop.dropVal dropFuelConst (.int w.c0) = hAfterDrop := rfl
    simp only [stepByteNoFuel, stepNoFuel, s2b, stepCode, ha1,
               stepInstr, armFr1, armFr0, Frame.takeLocal, List.find?,
               beq_self_eq_true, Frame.takeLocal.removeFirst, ↓reduceIte,
               hdrop_c0, s3b, armFr2]
  have hnt3b : ¬ s3b.isTerminal := by rintro ⟨_, hout⟩; simp [s3b] at hout

  let armFr3 : Frame :=
    { armFr0 with locals := [(3, .int (-w.x))], pc := some (w.armCode, 3) }
  let s4b : State :=
    { s with mode := .running, heap := hAfterDrop, frames := armFr3 :: w.f1 :: rest }
  have hs4b : stepByteNoFuel bp s3b = .pure .op_neg s4b := by
    simp only [stepByteNoFuel, stepNoFuel, s3b, stepCode, ha2,
               stepInstr, stepOp, armFr2, armFr0, Frame.takeLocal, List.find?,
               beq_self_eq_true, Frame.takeLocal.removeFirst, ↓reduceIte,
               storeTop, Frame.setLocal, s4b, armFr3]
  have hnt4b : ¬ s4b.isTerminal := by rintro ⟨_, hout⟩; simp [s4b] at hout

  have hs5b : stepByteNoFuel bp s4b = .pure .exit_return sFast := by
    have hfilt_v : List.filter (fun v : VarSlot => !([] : List VarId).contains v.id) s.vars = s.vars := by
      simp
    have hfilt_i : List.filter (fun i : IterSlot => !([] : List IterId).contains i.id) s.iters = s.iters := by
      simp
    have hisReuse : isReuseTokenVal hAfterDrop (.int (-w.x)) = false := rfl
    simp only [stepByteNoFuel, stepNoFuel, s4b, stepCode, ha3,
               stepInstr, armFr3, armFr0, Frame.takeLocal, List.find?,
               beq_self_eq_true, Frame.takeLocal.removeFirst, ↓reduceIte,
               returnFrom, hisReuse, Bool.false_eq_true, List.isEmpty_nil,
               Bool.not_true, releaseFrameResources, List.map_nil,
               Heap.dropVals, List.foldl_nil, List.filterMap_nil,
               List.flatMap_nil, hfilt_v, hfilt_i, List.head?_cons,
               Option.bind_some, stepReturn, deliverToFrame,
               w.hsFast, hAfterDrop, hDup]

  exact .pure
    (.succ hnt hs1b (.succ hnt1b hs2b (.succ hnt2b hs3b
      (.succ hnt3b hs4b (.succ hnt4b hs5b (.zero sFast))))))
    (.succ hnt hs'1 (.zero sFast))
    rfl

end Flick.Bytecode
