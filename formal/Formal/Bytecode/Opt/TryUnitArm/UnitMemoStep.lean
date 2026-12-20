import Formal.Bytecode.Opt.TryUnitArm.UnitMemo

/-!
# Macro-Step Soundness for `BInstr.performUnitMemo` (`#981`, Commit 6 Part B)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Witness unpacked from `unitMemoPerformFast bp sBase f rest dst effect op unit = some sFast`. -/
structure UnitMemoFastHit (bp : BProgram) (sBase : State) (f : Frame) (rest : List Frame)
    (dst effect op unit : Nat) (sFast : State) where
  f1 : Frame
  above : List Frame
  hFrame : Frame
  below : List Frame
  act : Activation
  iop : InstalledOp
  cid : ObjId
  rc : Nat
  armCode : CodeId
  c0 : Int
  armFn : BFunction
  htake : f.takeLocal unit = some (.unit, f1)
  hfind : findHandlerFrame sBase effect op [] (f1 :: rest) = some (above, hFrame, below, act, iop)
  hcls : iop.cls = .tail
  hfnv : iop.fnVal = .obj cid
  hget : sBase.heap.get cid = some ⟨rc, .closure armCode [.int c0]⟩
  harm : bp.getFunction armCode = some armFn
  hmemo : unitMemoArm armFn = true
  hsFast : sFast =
    { sBase with
      mode := .running
      heap := (sBase.heap.dupVal dropFuelConst (.obj cid)).dropVal dropFuelConst (.obj cid)
      currentEvidence := f1.evidence
      frames := f1.setLocal dst (.int c0) :: rest }

theorem unitMemoArm_spec {bf : BFunction} (h : unitMemoArm bf = true) :
    bf.params = 2 ∧ bf.code = [.drop 1, .projectOwned 2 0 0, .ret 2] := by
  unfold unitMemoArm at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨eq_of_beq h.1, h.2⟩

theorem unitMemoPerformFast_spec {bp : BProgram} {sBase : State} {f : Frame} {rest : List Frame}
    {dst effect op unit : Nat} {sFast : State}
    (hfast : unitMemoPerformFast bp sBase f rest dst effect op unit = some sFast) :
    Nonempty (UnitMemoFastHit bp sBase f rest dst effect op unit sFast) := by
  unfold unitMemoPerformFast at hfast
  cases ht : f.takeLocal unit with
  | none => rw [ht] at hfast; nomatch hfast
  | some p =>
      rcases p with ⟨vArg, f1⟩
      cases vArg <;> (rw [ht] at hfast; try contradiction)
      dsimp only at hfast
      cases hf : findHandlerFrame sBase effect op [] (f1 :: rest) with
      | none => rw [hf] at hfast; contradiction
      | some hit =>
          rcases hit with ⟨above, hFrame, below, act, iop⟩
          rw [hf] at hfast; dsimp only at hfast
          cases hc : iop.cls <;> (rw [hc] at hfast; try contradiction)
          cases hv : iop.fnVal <;> (rw [hv] at hfast; try contradiction)
          rename_i cid; dsimp only at hfast
          cases hg : sBase.heap.get cid with
          | none => rw [hg] at hfast; contradiction
          | some entry =>
              rcases entry with ⟨rc, obj⟩
              cases obj <;> (rw [hg] at hfast; try contradiction)
              rename_i armCode caps
              cases caps with
              | nil => contradiction
              | cons cap0 capRest =>
                  cases cap0 <;> try contradiction
                  rename_i c0
                  cases capRest with
                  | cons _ _ => nomatch hfast
                  | nil =>
                      dsimp only at hfast
                      cases hrc : (rc == 0) with
                      | true => rw [hrc] at hfast; simp at hfast
                      | false =>
                          rw [hrc] at hfast; simp only [Bool.false_eq_true, ↓reduceIte] at hfast
                          cases ha : bp.getFunction armCode with
                          | none => rw [ha] at hfast; nomatch hfast
                          | some armFn =>
                              rw [ha] at hfast; dsimp only at hfast
                              cases hm : unitMemoArm armFn with
                              | false => rw [hm] at hfast; simp at hfast
                              | true =>
                                  rw [hm] at hfast; simp at hfast
                                  exact ⟨⟨f1, above, hFrame, below, act, iop, cid, rc, armCode,
                                    c0, armFn, ht, hf, hc, hv, hg, ha, hm, hfast.symm⟩⟩

set_option maxHeartbeats 600000 in
theorem performUnitMemo_hit_macro {bp : BProgram}
    (hcan : canOptimizeUnitMemo bp = true)
    {s sFast : State} {fr : Frame} {rest : List Frame}
    {code : CodeId} {pc dst effect op unit : Nat}
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, pc))
    (hins : bp.instrAt code pc = some (.perform dst effect op [] [unit]))
    (hfast : unitMemoPerformFast bp
      { s with frames := { fr with pc := some (code, pc + 1) } :: rest }
      { fr with pc := some (code, pc + 1) } rest dst effect op unit = some sFast) :
    MacroCase bp (optimizeUnitMemo bp) Eq s s := by
  let bp' := optimizeUnitMemo bp
  let fAdv : Frame := { fr with pc := some (code, pc + 1) }
  let sBase : State := { s with frames := fAdv :: rest }
  have hins' : bp'.instrAt code pc = some (.performUnitMemo dst effect op unit) := by
    rw [instrAt_optimizeUnitMemo hcan, hins]; rfl
  obtain ⟨w⟩ := unitMemoPerformFast_spec hfast
  obtain ⟨hp2, harm_code⟩ := unitMemoArm_spec w.hmemo

  have hsB_eq : { s with mode := .running, frames := fAdv :: rest } = sBase := by
    cases s; dsimp only at hm; subst hm; rfl

  have hs'1 : stepByteNoFuel bp' s = .pure .handler_tail sFast := by
    unfold stepByteNoFuel stepNoFuel
    simp only [hm, stepCode, hfr, hpc, hins', stepInstr, stepFused, stepOpt]
    rw [hsB_eq, unitMemoPerformFast_optimizeUnitMemo hcan, hfast]

  have hshell_arm : bp.shell.getFunction w.armCode =
      some { params := [0, 1], body := default } := by
    simp [shell_getFunction_eq bp w.armCode, w.harm, hp2]; rfl
  have hinc_get : (s.heap.incRc w.cid).get w.cid =
      some ⟨w.rc + 1, .closure w.armCode [.int w.c0]⟩ :=
    heap_get_incRc_self w.hget
  have hshell_bc : bp.shell.bytecode = true := rfl

  let hDup := s.heap.dupVal dropFuelConst (.obj w.cid)
  let armFr0 : Frame :=
    { block := default
      atIdx := 0
      locals := [(0, .obj w.cid), (1, .unit)]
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
    rw [hfind']; dsimp only; rw [w.hcls, w.hfnv]
    simp only [List.headD_cons, applyClosureVal]
    have hdup_eq : sBase.heap.dupVal dropFuelConst (.obj w.cid) = s.heap.incRc w.cid := rfl
    rw [hdup_eq, hinc_get]
    simp only [pushCallFrame, hshell_arm, List.length_cons, List.length_nil,
               bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
               Program.enterFrame, hshell_bc, List.zip, List.zipWith,
               s1b, armFr0, hDup, sBase]
    rfl
  have hnt1b : ¬ s1b.isTerminal := by rintro ⟨_, hout⟩; simp [s1b] at hout

  have ha0 : bp.instrAt w.armCode 0 = some (.drop 1) := by
    simp [BProgram.instrAt, w.harm, harm_code]
  have ha1 : bp.instrAt w.armCode 1 = some (.projectOwned 2 0 0) := by
    simp [BProgram.instrAt, w.harm, harm_code]
  have ha2 : bp.instrAt w.armCode 2 = some (.ret 2) := by
    simp [BProgram.instrAt, w.harm, harm_code]

  let armFr1 : Frame :=
    { armFr0 with locals := [(0, .obj w.cid)], pc := some (w.armCode, 1) }
  let s2b : State :=
    { s with mode := .running, heap := hDup, frames := armFr1 :: w.f1 :: rest }
  have hs2b : stepByteNoFuel bp s1b = .pure .instr_drop s2b := by
    have hdrop_u : hDup.dropVal dropFuelConst .unit = hDup := rfl
    have h01 : (0 == (1 : Nat)) = false := rfl
    simp only [stepByteNoFuel, stepNoFuel, s1b, stepCode, ha0,
               stepInstr, armFr0, Frame.takeLocal, List.find?,
               h01, beq_self_eq_true, Frame.takeLocal.removeFirst,
               Bool.false_eq_true, ↓reduceIte, hdrop_u, s2b, armFr1]
  have hnt2b : ¬ s2b.isTerminal := by rintro ⟨_, hout⟩; simp [s2b] at hout

  let hAfterDrop := hDup.dropVal dropFuelConst (.obj w.cid)
  let armFr2 : Frame :=
    { armFr0 with locals := [(2, .int w.c0)], pc := some (w.armCode, 2) }
  let s3b : State :=
    { s with mode := .running, heap := hAfterDrop, frames := armFr2 :: w.f1 :: rest }
  have hs3b : stepByteNoFuel bp s2b = .pure .op_project s3b := by
    have hpf : projectField hDup (.obj w.cid) 0 = some (.int w.c0) := by
      simp [projectField, hDup, Heap.dupVal, hinc_get]
    have hdup_c0 : hDup.dupVal dropFuelConst (.int w.c0) = hDup := rfl
    simp only [stepByteNoFuel, stepNoFuel, s2b, stepCode, ha1,
               stepInstr, stepFused, armFr1, armFr0, Frame.takeLocal, List.find?,
               beq_self_eq_true, Frame.takeLocal.removeFirst, ↓reduceIte,
               hpf, hdup_c0, storeTop, Frame.setLocal, s3b, armFr2, hAfterDrop]
  have hnt3b : ¬ s3b.isTerminal := by rintro ⟨_, hout⟩; simp [s3b] at hout

  have hs4b : stepByteNoFuel bp s3b = .pure .exit_return sFast := by
    have hfilt_v : List.filter (fun v : VarSlot => !([] : List VarId).contains v.id) s.vars = s.vars := by
      simp
    have hfilt_i : List.filter (fun i : IterSlot => !([] : List IterId).contains i.id) s.iters = s.iters := by
      simp
    have hisReuse : isReuseTokenVal hAfterDrop (.int w.c0) = false := rfl
    simp only [stepByteNoFuel, stepNoFuel, s3b, stepCode, ha2,
               stepInstr, armFr2, armFr0, Frame.takeLocal, List.find?,
               beq_self_eq_true, Frame.takeLocal.removeFirst, ↓reduceIte,
               returnFrom, hisReuse, Bool.false_eq_true, List.isEmpty_nil,
               Bool.not_true, releaseFrameResources, List.map_nil,
               Heap.dropVals, List.foldl_nil, List.filterMap_nil,
               List.flatMap_nil, hfilt_v, hfilt_i, List.head?_cons,
               Option.bind_some, stepReturn, deliverToFrame,
               w.hsFast, hAfterDrop, hDup]

  exact .pure
    (.succ hnt hs1b (.succ hnt1b hs2b (.succ hnt2b hs3b (.succ hnt3b hs4b (.zero sFast)))))
    (.succ hnt hs'1 (.zero sFast))
    rfl

theorem instr_isPreUnitMemo {bp : BProgram} (hcan : canOptimizeUnitMemo bp = true)
    {code : CodeId} {pc : Nat} {i : BInstr} (hins : bp.instrAt code pc = some i) :
    isPreUnitMemo i = true := by
  unfold canOptimizeUnitMemo at hcan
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

theorem stepInstr_optimizeUnitMemo_same {bp : BProgram}
    (hcan : canOptimizeUnitMemo bp = true)
    (s : State) (f : Frame) (rest : List Frame) {instr : BInstr}
    (hpre : isPreUnitMemo instr = true) :
    stepInstr (optimizeUnitMemo bp) s f rest instr =
      stepInstr bp s f rest instr := by
  have hsh : (optimizeUnitMemo bp).shell = bp.shell := shell_optimizeUnitMemo bp
  have hglob : (optimizeUnitMemo bp).globals = bp.globals := by
    simp [optimizeUnitMemo, hcan]
  have hpool : (optimizeUnitMemo bp).dictPool = bp.dictPool := by
    simp [optimizeUnitMemo, hcan]
  have hfn_some : ∀ c, ((optimizeUnitMemo bp).getFunction c).isSome = (bp.getFunction c).isSome := by
    intro c; rw [getFunction_optimizeUnitMemo hcan]; cases bp.getFunction c <;> rfl
  cases instr with
  | performScalar dst effect op arg =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [scalarPerformFast_optimizeUnitMemo hcan, hsh]
  | tryCall dst bodyCode calleeCode prependSelf guardGlobals args selCode selCaptures hitPc =>
      dsimp only [stepInstr, stepFused, stepOpt]
      rw [tryCallFast_optimizeUnitMemo hcan]
  | performUnitMemo _ _ _ _ => nomatch hpre
  | callDirect _ _ _ _ _ => nomatch hpre
  | tailCallDirect _ _ _ _ _ => nomatch hpre
  | returnMulti _ => nomatch hpre
  | listGetBranch _ _ _ _ _ => nomatch hpre
  | stringCharCodeAtBranch _ _ _ _ _ => nomatch hpre
  | seqNextBranch _ _ _ _ _ => nomatch hpre
  | hamtGetBranch _ _ _ _ _ _ => nomatch hpre
  | switchTag _ _ _ => nomatch hpre
  | compareOrdBranch _ _ _ _ _ => nomatch hpre
  | _ =>
      first
      | rfl
      | (simp only [stepInstr, stepFused, stepOpt, hsh, hglob, hpool, hfn_some])

theorem optimizeUnitMemo_sim (bp : BProgram) : PassSim bp (optimizeUnitMemo bp) := by
  by_cases hcan : canOptimizeUnitMemo bp = true
  · let bp' := optimizeUnitMemo bp
    have hsh : bp'.shell = bp.shell := shell_optimizeUnitMemo bp
    have hdir : bp.directFunctions = [] := by
      unfold canOptimizeUnitMemo at hcan
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hcan
      exact hcan.1
    have hdir' : bp'.directFunctions = [] := by
      simp [bp', optimizeUnitMemo, hcan, hdir]
    apply PassSim.of_macro_sim (bp := bp) (bp' := bp') (SRel := Eq)
    · intro s code args b hb
      refine ⟨b, ?_, rfl⟩
      rw [hsh]; exact hb
    · rintro s _ rfl; rfl
    · rintro s _ o rfl hm _; exact ⟨Eq, o, OutcomeSim.refl o, hm⟩
    · rintro s _ o' rfl hm _; exact ⟨Eq, o', OutcomeSim.refl o', hm⟩
    · rintro s _ rfl; exact Iff.rfl
    · rintro s _ rfl hnt
      cases hm : s.mode with
      | halted out => exact False.elim (hnt ⟨out, hm⟩)
      | unwinding _ =>
          exact eq_macroCase hnt (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hsh])
      | closing _ _ _ _ =>
          exact eq_macroCase hnt (by simp [stepByteNoFuel, stepNoFuel, hm])
      | discarding _ _ _ =>
          exact eq_macroCase hnt (by simp [stepByteNoFuel, stepNoFuel, hm, bp', hsh])
      | scheduling =>
          exact eq_macroCase hnt (by simp [stepByteNoFuel, stepNoFuel, hm])
      | running =>
          cases hfr : s.frames with
          | nil =>
              exact eq_macroCase hnt (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr])
          | cons fr rest =>
              cases hpc : fr.pc with
              | none =>
                  exact eq_macroCase hnt (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc])
              | some cp =>
                  rcases cp with ⟨code, pc⟩
                  cases hins : bp.instrAt code pc with
                  | none =>
                      have hins' : bp'.instrAt code pc = none := by
                        simp [bp', instrAt_optimizeUnitMemo hcan, hins]
                      exact eq_macroCase hnt
                        (by simp [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins, hins', hdir, hdir'])
                  | some instr =>
                      let fAdv : Frame := { fr with pc := some (code, pc + 1) }
                      have hpre : isPreUnitMemo instr = true := instr_isPreUnitMemo hcan hins
                      rcases optimizeUnitMemoInstr_eq_or instr with hsame | ⟨dst, effect, op, unit, rfl, hrew⟩
                      · have hins' : bp'.instrAt code pc = some instr := by
                          simp [bp', instrAt_optimizeUnitMemo hcan, hins, hsame]
                        refine eq_macroCase hnt ?_
                        simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc, hins, hins']
                        exact stepInstr_optimizeUnitMemo_same hcan _ fAdv rest hpre
                      · cases hfast : unitMemoPerformFast bp
                            { s with frames := fAdv :: rest } fAdv rest dst effect op unit with
                        | some sFast =>
                            exact performUnitMemo_hit_macro hcan hnt hm hfr hpc hins hfast
                        | none =>
                            have hins' : bp'.instrAt code pc = some (.performUnitMemo dst effect op unit) := by
                              simp [bp', instrAt_optimizeUnitMemo hcan, hins, hrew]
                            have hsB_eq : { s with mode := .running, frames := fAdv :: rest } =
                                { s with frames := fAdv :: rest } := by
                              cases s; dsimp only at hm; subst hm; rfl
                            refine eq_macroCase hnt ?_
                            unfold stepByteNoFuel stepNoFuel
                            simp only [hm, stepCode, hfr, hpc, hins, hins', stepInstr, stepFused, stepOpt]
                            rw [hsB_eq, unitMemoPerformFast_optimizeUnitMemo hcan, hfast, hsh]
  · have hnoop : optimizeUnitMemo bp = bp := by simp [optimizeUnitMemo, hcan]
    rw [hnoop]; exact PassSim.refl bp

end Flick.Bytecode
