import Formal.Bytecode.Opt.TryUnitArm.TryFuseDefs

/-!
# Entry Macro-Step Lemma for Fused `tryCall` (`pc = 0 -> 6`) (`#981`, Commit 6 Part A)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem heap_get_alloc_other {h : Heap} {o1 o2 : HeapObj} :
    (h.alloc o1).1.alloc o2 |>.1.get h.nextId = some ⟨1, o1⟩ := by
  have hne : (h.nextId + 1 == h.nextId) = false := by simp
  simp [Heap.alloc, Heap.get, hne]

set_option maxHeartbeats 800000 in
/-- At `pc = 0` of a function matching `tryCallCandidate bp bf`, 9 pure steps in
`bp` (`.literal` -> `.dup` -> `.drop` -> `.closure` -> `.closure` -> `.try_` ->
`bodyCode`'s `.drop` -> `.projectOwned` -> `.tailCall`) match 3 pure steps in
`fuseTryCalls bp` (`.literal` -> `.move` -> `.tryCall ... 6`), reaching the
identical state `sFinal` with `StateSafe (IsTryFuseMidPc bp) sFinal`. -/
theorem tryCall_entry_macro {bp : BProgram}
    (hcan : canFuseTryCalls bp = true)
    {s : State} {fr : Frame} {rest : List Frame} {code : CodeId}
    {bf : BFunction} {cand : TryFuseCand}
    (hs : StateSafe (IsTryFuseMidPc bp) s)
    (hrest_s : FramesSafe (IsTryFuseMidPc bp) rest)
    (hnt : ¬ s.isTerminal)
    (hm : s.mode = .running)
    (hfr : s.frames = fr :: rest)
    (hpc : fr.pc = some (code, 0))
    (hfn : bp.getFunction code = some bf)
    (hcand : tryCallCandidate bp bf = some cand) :
    MacroCase bp (fuseTryCalls bp)
      (fun x y => x = y ∧ StateSafe (IsTryFuseMidPc bp) x) s s := by
  let bp' := fuseTryCalls bp
  have hsh : bp'.shell = bp.shell := fuseTryCalls_shell bp
  have hfn' : bp'.getFunction code = some (fuseTryCallsFn bp bf) := by
    rw [getFunction_fuseTryCalls hcan code, hfn]; rfl
  obtain ⟨hbf_code, hne_arg, hne_bs, hsel_some, ⟨bodyFn, hbody, hbody_p, hbody_c⟩,
          ⟨calleeFn, hcallee, hcallee_p⟩, _⟩ := tryCallCandidate_spec hcand

  have hins0 : bp.instrAt code 0 = some (.literal cand.t0 cand.v0) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins1 : bp.instrAt code 1 = some (.dup cand.t0 cand.argSlot) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins2 : bp.instrAt code 2 = some (.drop cand.t0) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins3 : bp.instrAt code 3 = some (.closure cand.bSlot cand.bodyCode [cand.argSlot]) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins4 : bp.instrAt code 4 = some (.closure cand.sSlot cand.selCode []) := by
    simp [BProgram.instrAt, hfn, hbf_code]
  have hins5 : bp.instrAt code 5 = some (.intrinsic cand.dst .try_ [cand.bSlot, cand.sSlot]) := by
    simp [BProgram.instrAt, hfn, hbf_code]

  have hins'0 : bp'.instrAt code 0 = some (.literal cand.t0 cand.v0) := by
    simp [BProgram.instrAt, hfn', fuseTryCallsFn, hcand]
  have hins'1 : bp'.instrAt code 1 = some (.move cand.argSlot cand.t0) := by
    simp [BProgram.instrAt, hfn', fuseTryCallsFn, hcand]
  have hins'2 : bp'.instrAt code 2 =
      some (.tryCall cand.dst cand.bodyCode cand.calleeCode false [] [cand.argSlot] cand.selCode [] 6) := by
    simp [BProgram.instrAt, hfn', fuseTryCallsFn, hcand]

  -- Base steps 0 -> 1 -> 2 -> 3 in `bp`
  let fr1b := ({ fr with pc := some (code, 1) } : Frame).setLocal cand.t0 (litVal cand.v0)
  let s1b : State := { s with frames := fr1b :: rest }
  have hs1b : stepByteNoFuel bp s = .pure .op_literal s1b := by
    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
               hins0, stepInstr, stepOp, storeTop, s1b, fr1b]
    cases cand.v0 <;> (cases s; dsimp only at hm; subst hm; rfl)
  have hnt1b : ¬ s1b.isTerminal := by rintro ⟨_, hout⟩; simp [s1b, hm] at hout
  have hfr1b_pc : fr1b.pc = some (code, 1) := rfl
  have hfr1b_adv : { fr1b with pc := some (code, 2) } =
      ({ fr with pc := some (code, 2) } : Frame).setLocal cand.t0 (litVal cand.v0) := by
    cases fr; rfl

  let fr2b := (({ fr with pc := some (code, 2) } : Frame).setLocal
    cand.t0 (litVal cand.v0)).setLocal cand.argSlot (litVal cand.v0)
  let s2b : State := { s with frames := fr2b :: rest }
  have hs2b : stepByteNoFuel bp s1b = .pure .instr_dup s2b := by
    simp only [stepByteNoFuel, stepNoFuel, s1b, hm, stepCode, hfr1b_pc, hins1, hfr1b_adv,
               stepInstr, getLocal_setLocal_self, isReuseTokenVal_litVal,
               Bool.false_eq_true, ↓reduceIte, dupVal_litVal, storeTop, s2b, fr2b]
  have hnt2b : ¬ s2b.isTerminal := by rintro ⟨_, hout⟩; simp [s2b, hm] at hout
  have hfr2b_pc : fr2b.pc = some (code, 2) := rfl
  have hfr2b_adv : { fr2b with pc := some (code, 3) } =
      (({ fr with pc := some (code, 3) } : Frame).setLocal
        cand.t0 (litVal cand.v0)).setLocal cand.argSlot (litVal cand.v0) := by
    cases fr; rfl

  let fr3b := ({ fr with pc := some (code, 3) } : Frame).setLocal cand.argSlot (litVal cand.v0)
  let s3b : State := { s with frames := fr3b :: rest }
  have hs3b : stepByteNoFuel bp s2b = .pure .instr_drop s3b := by
    simp only [stepByteNoFuel, stepNoFuel, s2b, hm, stepCode, hfr2b_pc, hins2, hfr2b_adv,
               stepInstr, takeLocal_setLocal_ne _ _ _ _ hne_arg,
               takeLocal_setLocal_self, Option.map_some, dropVal_litVal, s3b, fr3b]
  have hnt3b : ¬ s3b.isTerminal := by rintro ⟨_, hout⟩; simp [s3b, hm] at hout
  have hfr3b_pc : fr3b.pc = some (code, 3) := rfl
  have hfr3b_adv : { fr3b with pc := some (code, 4) } =
      ({ fr with pc := some (code, 4) } : Frame).setLocal cand.argSlot (litVal cand.v0) := by
    cases fr; rfl

  -- Base steps 3 -> 4 -> 5 -> 6 (`closure`, `closure`, `try_`)
  let bAlloc := s.heap.alloc (.closure cand.bodyCode [litVal cand.v0])
  let fr4b := ({ fr with pc := some (code, 4) } : Frame).setLocal cand.bSlot bAlloc.2
  let s4b : State := { s with heap := bAlloc.1, frames := fr4b :: rest }
  have hs4b : stepByteNoFuel bp s3b = .pure .op_closure s4b := by
    simp only [stepByteNoFuel, stepNoFuel, s3b, hm, stepCode, hfr3b_pc, hins3, hfr3b_adv,
               stepInstr, stepOp, takeLocals, takeLocal_setLocal_self, storeTop, s4b, fr4b, bAlloc]
  have hnt4b : ¬ s4b.isTerminal := by rintro ⟨_, hout⟩; simp [s4b, hm] at hout
  have hfr4b_pc : fr4b.pc = some (code, 4) := rfl
  have hfr4b_adv : { fr4b with pc := some (code, 5) } =
      ({ fr with pc := some (code, 5) } : Frame).setLocal cand.bSlot bAlloc.2 := by
    cases fr; rfl

  let sAlloc := bAlloc.1.alloc (.closure cand.selCode [])
  let fr5b := (({ fr with pc := some (code, 5) } : Frame).setLocal
    cand.bSlot bAlloc.2).setLocal cand.sSlot sAlloc.2
  let s5b : State := { s with heap := sAlloc.1, frames := fr5b :: rest }
  have hs5b : stepByteNoFuel bp s4b = .pure .op_closure s5b := by
    simp only [stepByteNoFuel, stepNoFuel, s4b, hm, stepCode, hfr4b_pc, hins4, hfr4b_adv,
               stepInstr, stepOp, takeLocals, storeTop, s5b, fr5b, sAlloc]
  have hnt5b : ¬ s5b.isTerminal := by rintro ⟨_, hout⟩; simp [s5b, hm] at hout
  have hfr5b_pc : fr5b.pc = some (code, 5) := rfl
  have hfr5b_adv : { fr5b with pc := some (code, 6) } =
      (({ fr with pc := some (code, 6) } : Frame).setLocal
        cand.bSlot bAlloc.2).setLocal cand.sSlot sAlloc.2 := by
    cases fr; rfl

  have hshell_body : bp.shell.getFunction cand.bodyCode =
      some { params := [0, 1], body := default } := by
    simp [shell_getFunction_eq bp cand.bodyCode, hbody, hbody_p]; rfl
  have hshell_callee : bp.shell.getFunction cand.calleeCode =
      some { params := [0], body := default } := by
    simp [shell_getFunction_eq bp cand.calleeCode, hcallee, hcallee_p]
  have hshell_bc : bp.shell.bytecode = true := rfl
  have hb_val : bAlloc.2 = .obj s.heap.nextId := rfl
  have hb_get : sAlloc.1.get s.heap.nextId =
      some ⟨1, .closure cand.bodyCode [litVal cand.v0]⟩ := heap_get_alloc_other

  let frCaller6 : Frame := { fr with pc := some (code, 6) }
  let bodyFr0 : Frame :=
    { block := default
      atIdx := 0
      locals := [(0, bAlloc.2), (1, .unit)]
      vars := []
      iters := []
      dest := .catch_ sAlloc.2 cand.dst
      evidence := s.currentEvidence
      pc := some (cand.bodyCode, 0) }
  let s6b : State :=
    { s with mode := .running, heap := sAlloc.1, frames := bodyFr0 :: frCaller6 :: rest }
  have hs6b : stepByteNoFuel bp s5b = .pure .intrinsic_try s6b := by
    simp only [stepByteNoFuel, stepNoFuel, s5b, hm, stepCode, hfr5b_pc, hins5, hfr5b_adv,
               stepInstr, stepOp, takeLocals,
               takeLocal_setLocal_ne _ _ _ _ hne_bs.symm, Option.map_some, takeLocal_setLocal_self,
               stepIntrinsic, applyClosureVal, hb_val, hb_get,
               pushCallFrame, hshell_body, List.length_cons, List.length_nil,
               bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
               Program.enterFrame, hshell_bc, List.zip, List.zipWith,
               s6b, bodyFr0, frCaller6]
  have hnt6b : ¬ s6b.isTerminal := by rintro ⟨_, hout⟩; simp [s6b] at hout

  -- Base steps inside `bodyCode`: `.drop 1`, `.projectOwned 2 0 0`, `.tailCall 3 calleeCode [2]`
  have hb0 : bp.instrAt cand.bodyCode 0 = some (.drop 1) := by
    simp [BProgram.instrAt, hbody, hbody_c]
  have hb1 : bp.instrAt cand.bodyCode 1 = some (.projectOwned 2 0 0) := by
    simp [BProgram.instrAt, hbody, hbody_c]
  have hb2 : bp.instrAt cand.bodyCode 2 = some (.tailCall 3 cand.calleeCode [2]) := by
    simp [BProgram.instrAt, hbody, hbody_c]

  let bodyFr1 : Frame :=
    { bodyFr0 with locals := [(0, bAlloc.2)], pc := some (cand.bodyCode, 1) }
  let s7b : State :=
    { s with mode := .running, heap := sAlloc.1, frames := bodyFr1 :: frCaller6 :: rest }
  have hs7b : stepByteNoFuel bp s6b = .pure .instr_drop s7b := by
    have hdrop_u : sAlloc.1.dropVal dropFuelConst .unit = sAlloc.1 := rfl
    have h01 : (0 == (1 : Nat)) = false := rfl
    simp only [stepByteNoFuel, stepNoFuel, s6b, stepCode, hb0,
               stepInstr, bodyFr0, Frame.takeLocal, List.find?,
               h01, beq_self_eq_true, Frame.takeLocal.removeFirst,
               Bool.false_eq_true, ↓reduceIte, hdrop_u, s7b, bodyFr1]
  have hnt7b : ¬ s7b.isTerminal := by rintro ⟨_, hout⟩; simp [s7b] at hout

  let hAfter := (sAlloc.1.dupVal dropFuelConst (litVal cand.v0)).dropVal dropFuelConst bAlloc.2
  let bodyFr2 : Frame :=
    { bodyFr0 with locals := [(2, litVal cand.v0)], pc := some (cand.bodyCode, 2) }
  let s8b : State :=
    { s with mode := .running, heap := hAfter, frames := bodyFr2 :: frCaller6 :: rest }
  have hs8b : stepByteNoFuel bp s7b = .pure .op_project s8b := by
    have hpf : projectField sAlloc.1 bAlloc.2 0 = some (litVal cand.v0) := by
      simp [projectField, hb_val, hb_get]
    simp only [stepByteNoFuel, stepNoFuel, s7b, stepCode, hb1,
               stepInstr, stepFused, bodyFr1, bodyFr0, Frame.takeLocal, List.find?,
               beq_self_eq_true, Frame.takeLocal.removeFirst, ↓reduceIte,
               hpf, storeTop, Frame.setLocal, s8b, bodyFr2, hAfter]
  have hnt8b : ¬ s8b.isTerminal := by rintro ⟨_, hout⟩; simp [s8b] at hout

  let calleeFr0 : Frame :=
    { block := default
      atIdx := 0
      locals := [(0, litVal cand.v0)]
      vars := []
      iters := []
      dest := .catch_ sAlloc.2 cand.dst
      evidence := s.currentEvidence
      pc := some (cand.calleeCode, 0) }
  let sFinal : State :=
    { s with mode := .running, heap := hAfter, frames := calleeFr0 :: frCaller6 :: rest }
  have hs9b : stepByteNoFuel bp s8b = .pure .op_call sFinal := by
    simp only [stepByteNoFuel, stepNoFuel, s8b, stepCode, hb2,
               stepInstr, stepFused, takeLocals, bodyFr2, bodyFr0,
               Frame.takeLocal, List.find?, beq_self_eq_true, Frame.takeLocal.removeFirst,
               ↓reduceIte, List.isEmpty_nil, Bool.and_self,
               pushCallFrame, hshell_callee, List.length_cons, List.length_nil,
               bne_self_eq_false, Bool.false_eq_true,
               Program.enterFrame, hshell_bc, List.zip, List.zipWith,
               sFinal, calleeFr0]

  -- Optimized steps 0 -> 1 -> 2 -> 6 in `bp'`
  have hs'1 : stepByteNoFuel bp' s = .pure .op_literal s1b := by
    simp only [stepByteNoFuel, stepNoFuel, hm, stepCode, hfr, hpc,
               hins'0, stepInstr, stepOp, storeTop, s1b, fr1b]
    cases cand.v0 <;> (cases s; dsimp only at hm; subst hm; rfl)

  let fr'2 := ({ fr with pc := some (code, 2) } : Frame).setLocal cand.argSlot (litVal cand.v0)
  let s'2 : State := { s with frames := fr'2 :: rest }
  have hs'2 : stepByteNoFuel bp' s1b = .pure .instr_dup s'2 := by
    simp only [stepByteNoFuel, stepNoFuel, s1b, hm, stepCode, hfr1b_pc, hins'1, hfr1b_adv,
               stepInstr, stepFused, stepOpt, takeLocal_setLocal_self,
               isReuseTokenVal_litVal, Bool.false_eq_true, ↓reduceIte, storeTop, s'2, fr'2]
  have hnt'2 : ¬ s'2.isTerminal := by rintro ⟨_, hout⟩; simp [s'2, hm] at hout
  have hfr'2_pc : fr'2.pc = some (code, 2) := rfl
  have hfr'2_adv : { fr'2 with pc := some (code, 3) } = fr3b := by cases fr; rfl

  have hbody_nc : tryCallCandidate bp bodyFn = none := by
    unfold tryCallCandidate; rw [hbody_c]
  have hbody' : bp'.getFunction cand.bodyCode = some bodyFn := by
    rw [getFunction_fuseTryCalls hcan cand.bodyCode, hbody]
    simp [fuseTryCallsFn, hbody_nc]
  obtain ⟨selFn0, hsel0⟩ := Option.isSome_iff_exists.mp hsel_some
  have hsel' : bp'.getFunction cand.selCode = some (fuseTryCallsFn bp selFn0) := by
    rw [getFunction_fuseTryCalls hcan cand.selCode, hsel0]; rfl
  have hbody_ok : tryBodyForwardOk bodyFn cand.calleeCode = true := by
    simp [tryBodyForwardOk, hbody_p, hbody_c]
  have hjump6 : jump ({ fr with pc := some (code, 3) } : Frame) 6 = frCaller6 := by
    cases fr; rfl

  have hs'3 : stepByteNoFuel bp' s'2 = .pure .intrinsic_try sFinal := by
    unfold stepByteNoFuel stepNoFuel
    simp only [s'2, hm, stepCode, hfr'2_pc, hins'2, hfr'2_adv,
               stepInstr, stepFused, stepOpt, tryCallFast,
               Bool.not_false, List.isEmpty_nil, poolGuardsOk, List.all_nil, Bool.and_self,
               ↓reduceIte, fr3b, takeLocal_setLocal_self, isReuseTokenVal_litVal,
               hbody', hsel', hbody_ok, hjump6, hsh,
               pushCallFrame, hshell_callee, List.length_cons, List.length_nil,
               bne_self_eq_false, Bool.false_eq_true,
               Program.enterFrame, hshell_bc, List.zip, List.zipWith,
               bAlloc, sAlloc, hAfter, sFinal, calleeFr0]

  have hsFinal_safe : StateSafe (IsTryFuseMidPc bp) sFinal := by
    refine ⟨?_, trivial, hs.conts, hs.fibers⟩
    intro g hg; simp only [sFinal, List.mem_cons] at hg
    rcases hg with rfl | rfl | hg
    · intro c pc hp
      simp [calleeFr0] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact not_tryFuseMid_zero bp _
    · intro c pc hp
      simp [frCaller6] at hp
      obtain ⟨rfl, rfl⟩ := hp
      rintro ⟨⟨_, hle⟩, _⟩; omega
    · exact hrest_s g hg

  exact .pure
    (.succ hnt hs1b (.succ hnt1b hs2b (.succ hnt2b hs3b (.succ hnt3b hs4b
      (.succ hnt4b hs5b (.succ hnt5b hs6b (.succ hnt6b hs7b (.succ hnt7b hs8b
        (.succ hnt8b hs9b (.zero sFinal))))))))))
    (.succ hnt hs'1 (.succ hnt1b hs'2 (.succ hnt'2 hs'3 (.zero sFinal))))
    ⟨rfl, hsFinal_safe⟩

end Flick.Bytecode
