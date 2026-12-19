import Formal.Bytecode.Opt.SafePcs.Direct
import Formal.Bytecode.Opt.SafePcs.NonRunning

/-!
# Interior-PC Exclusion Invariant for Bytecode Instructions (`stepInstr_safe`) (#981)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem readSource_pc {h h1 : Heap} {vars : List VarSlot} {f f1 : Frame}
    {src : Source} {v : Val} (hr : readSource h vars f src = some (v, f1, h1)) :
    f1.pc = f.pc := by
  cases src with
  | slot x =>
      simp only [readSource, Option.map_eq_some_iff] at hr
      obtain ⟨⟨_, _⟩, ht, heq⟩ := hr
      cases heq
      exact takeLocal_pc ht
  | cell var =>
      dsimp only [readSource] at hr
      cases hg : f.getLocal var with
      | none => rw [hg] at hr; nomatch hr
      | some v0 =>
          cases v0 with
          | var _ =>
              rw [hg] at hr; simp only [Option.map_eq_some_iff] at hr
              obtain ⟨_, _, heq⟩ := hr; cases heq; rfl
          | _ => rw [hg] at hr; nomatch hr
  | imm _ => simp [readSource] at hr; exact congrArg Frame.pc hr.2.1.symm

theorem computeSources_pc {s : State} {f f1 : Frame} {l r : Source} {h : Heap}
    (hc : computeSources s f l r = some (f1, h)) : f1.pc = f.pc := by
  unfold computeSources at hc
  cases hr1 : readSource s.heap s.vars f l with
  | none => rw [hr1] at hc; nomatch hc
  | some p1 =>
      rcases p1 with ⟨_, fm, h1⟩
      rw [hr1] at hc; dsimp only at hc
      cases hr2 : readSource h1 s.vars fm r with
      | none => rw [hr2] at hc; nomatch hc
      | some p2 =>
          rcases p2 with ⟨_, _, _⟩
          rw [hr2] at hc; injection hc with hEq
          rcases Prod.mk.inj hEq with ⟨rfl, _⟩
          exact (readSource_pc hr2).trans (readSource_pc hr1)

/-- Explicit intra-function jump targets of a bytecode instruction. -/
def BInstr.jumpTargets : BInstr → List Nat
  | .branch _ t e | .compareBranch _ _ _ t e | .matchBranch _ _ t e
  | .listGetBranch _ _ _ t e | .stringCharCodeAtBranch _ _ _ t e => [t, e]
  | .compareOrdBranch _ _ l e g | .seqNextBranch _ _ l e g
  | .hamtGetBranch _ _ _ l e g => [l, e, g]
  | .loadPool _ _ h | .unpackOwned _ _ _ h | .tryCall _ _ _ _ _ _ _ _ h
  | .callDirect _ _ _ _ h | .tailCallDirect _ _ _ _ h => [h]
  | .closureSpec _ _ _ _ _ _ _ h => if h == 0 then [] else [h]
  | .jump t => [t]
  | .guardInlined _ m => [m]
  | _ => []

theorem shell_getFunction_isSome (bp : BProgram) (c : CodeId) :
    (bp.shell.getFunction c).isSome = (bp.getFunction c).isSome := by
  simp [Program.getFunction, BProgram.shell, BProgram.getFunction, List.find?_map, Function.comp_def]

set_option maxHeartbeats 800000 in
theorem stepInstr_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram}
    (h0 : ∀ c, (bp.shell.getFunction c).isSome = true → ¬ Bad c 0)
    (h0dir : ∀ c, (bp.getDirectFunction c).isSome = true → ¬ Bad c 0)
    {s : State} {f : Frame} {rest : List Frame}
    {code : CodeId} {pcNext : Nat} {i : BInstr}
    (hfpc : f.pc = some (code, pcNext))
    (hnext : ¬ Bad code pcNext)
    (htgts : ∀ t ∈ i.jumpTargets, ¬ Bad code t)
    (hsf : FramesSafe Bad s.frames)
    (hrest : FramesSafe Bad rest)
    (hms : ModeSafe Bad s.mode)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    ActionSafe Bad (stepInstr bp s f rest i) := by
  have h0fn : ∀ c, (bp.getFunction c).isSome = true → ¬ Bad c 0 := fun c hc =>
    h0 c (by rw [shell_getFunction_isSome]; exact hc)
  have hf : FrameSafe Bad f := by
    intro c pc hpc; rw [hfpc] at hpc; injection hpc with hEq
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact hnext
  have hframes : FramesSafe Bad (f :: rest) := by
    intro g hg; simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hf
    · exact hrest g hg
  have htop : ∀ (f1 : Frame) (b : Local) (v : Val),
      FrameSafe Bad f1 → FramesSafe Bad (f1.setLocal b v :: rest) := by
    intro f1 b v hf1 g hg; simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hf1
    · exact hrest g hg
  have hjump : ∀ (f1 : Frame) (t : Nat), f1.pc = f.pc → ¬ Bad code t →
      FramesSafe Bad (jump f1 t :: rest) := by
    intro f1 t hpc1 hbt g hg; simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · intro c pc hp; simp [jump, hpc1, hfpc] at hp
      obtain ⟨rfl, rfl⟩ := hp; exact hbt
    · exact hrest g hg
  cases i <;> dsimp only [stepInstr]
  all_goals (try exact stepOp_safe_in h0 hf hrest hms hcs hfbs)
  · -- dup
    repeat' (
      first
      | exact actionSafe_pure ⟨hframes, hms, hcs, hfbs⟩
      | exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
      | exact actionSafe_pure ⟨htop f _ _ hf, hms, hcs, hfbs⟩
      | split)
  · -- drop
    cases ht : f.takeLocal _ with
    | none => exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
    | some p =>
        refine actionSafe_pure ⟨?_, hms, hcs, hfbs⟩
        intro g hg; simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · intro c pc hp; rw [takeLocal_pc ht] at hp; exact hf c pc hp
        · exact hrest g hg
  · -- ret
    cases ht : f.takeLocal _ with
    | none => exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
    | some p =>
        dsimp only [returnFrom]
        repeat' (
          first
          | exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
          | exact actionSafe_pure (stepReturn_safe_in h0 _ p.2.dest p.1 hrest hcs hfbs)
          | split)
  · -- branch
    cases ht : f.takeLocal _ with
    | none => exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
    | some p =>
        dsimp only [branchOn]
        cases p.1 with
        | bool b =>
            cases b
            · exact actionSafe_pure ⟨hjump p.2 _ (takeLocal_pc ht) (htgts _ (by simp [BInstr.jumpTargets])),
                                     hms, hcs, hfbs⟩
            · exact actionSafe_pure ⟨hjump p.2 _ (takeLocal_pc ht) (htgts _ (by simp [BInstr.jumpTargets])),
                                     hms, hcs, hfbs⟩
        | _ => exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
  · -- compute
    dsimp only [stepFused, State.halt]
    cases hc : computeSources s f _ _ with
    | none => exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
    | some p =>
        rcases p with ⟨f1, _⟩
        dsimp only
        have hpc1 := computeSources_pc hc
        exact actionSafe_pure ⟨htop f1 _ _ (fun c pc hp => hpc1 ▸ hp |> hf c pc), hms, hcs, hfbs⟩
  · -- compareBranch
    dsimp only [stepFused, branchOn, State.halt]
    cases computeSources s f _ _ with
    | none => exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
    | some p =>
        rcases p with ⟨_, _⟩
        dsimp only
        exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
  · -- readCell
    dsimp only [stepFused, State.halt]
    repeat' (
      first
      | split
      | exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
      | exact actionSafe_pure ⟨htop f _ _ hf, hms, hcs, hfbs⟩)
  · -- writeCell
    dsimp only [stepFused, setVarTo, State.setVar, State.halt]
    repeat' (
      first
      | (split; try dsimp only [setVarTo, State.setVar, State.halt])
      | exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
      | (refine actionSafe_pure ⟨?_, hms, hcs, hfbs⟩;
         intro g hg; simp only [List.mem_cons] at hg;
         rcases hg with rfl | hg;
         · intro c pc hp; rw [takeLocals_pc (by assumption)] at hp; exact hf c pc hp
         · exact hrest g hg))
  · -- updateCell
    dsimp only [stepFused, State.halt]
    cases hc : computeSources s f _ _ with
    | none => exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
    | some p =>
        rcases p with ⟨_, _⟩
        have hpc1 := computeSources_pc hc
        dsimp only
        repeat' (
          first
          | (split; try dsimp only [setVarTo, State.setVar, State.halt])
          | exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
          | (refine actionSafe_pure ⟨?_, hms, hcs, hfbs⟩;
             intro g hg; simp only [List.mem_cons] at hg;
             rcases hg with rfl | hg;
             · intro c pc hp; rw [takeLocal_pc (by assumption), hpc1] at hp; exact hf c pc hp
             · exact hrest g hg))
  · -- projectOwned
    dsimp only [stepFused, State.halt]
    cases ht : f.takeLocal _ with
    | none => exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
    | some p =>
        rcases p with ⟨v0, f1⟩
        dsimp only
        have hf1 : FrameSafe Bad f1 := by
          intro c pc hp; rw [takeLocal_pc ht] at hp; exact hf c pc hp
        cases projectField s.heap v0 _ with
        | none => exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
        | some _ => exact actionSafe_pure ⟨htop f1 _ _ hf1, hms, hcs, hfbs⟩
  · -- matchFlag
    dsimp only [stepFused, State.halt]
    repeat' (
      first
      | split
      | exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
      | exact actionSafe_pure ⟨htop f _ _ hf, hms, hcs, hfbs⟩)
  · -- matchBranch
    dsimp only [stepFused, State.halt]
    cases matchFlagVal s f _ with
    | none => exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
    | some p =>
        dsimp only [branchOn]
        cases p.1 with
        | bool b =>
            cases b
            · exact actionSafe_pure ⟨hjump f _ rfl (htgts _ (by simp [BInstr.jumpTargets])), hms, hcs, hfbs⟩
            · exact actionSafe_pure ⟨hjump f _ rfl (htgts _ (by simp [BInstr.jumpTargets])), hms, hcs, hfbs⟩
        | _ => exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
  · -- retUnit
    dsimp only [stepFused, returnFrom, State.halt]
    repeat' (
      first
      | split
      | exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
      | exact actionSafe_pure (stepReturn_safe_in h0 _ f.dest .unit hrest hcs hfbs))
  · -- tailCall
    dsimp only [stepFused, State.halt]
    cases takeLocals f _ with
    | none => exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
    | some p =>
        rcases p with ⟨vs, f1⟩
        dsimp only; split
        · cases hp : pushCallFrame bp.shell { s with frames := rest } _ vs f1.dest with
          | none => exact actionSafe_stuck
          | some s' => exact actionSafe_pure (pushCallFrame_safe_in h0 rfl hp hrest hcs hfbs)
        · exact stepOp_safe_in h0 hf hrest hms hcs hfbs
  · -- tailApply
    dsimp only [stepFused, State.halt]
    split
    · split
      · exact actionSafe_pure (applyClosureVal_safe_in h0 _ _ _ _ hrest hcs hfbs)
      · exact stepOp_safe_in h0 hf hrest hms hcs hfbs
    · exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
  · -- loadPool
    rename_i _ _ hitPc
    dsimp only [stepFused, stepOpt, State.halt, storeTop]
    have hhit : FrameSafe Bad (jump f hitPc) := by
      intro c pc hp; simp [jump, hfpc] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact htgts hitPc (by simp [BInstr.jumpTargets])
    repeat' (
      first
      | split
      | exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
      | exact actionSafe_pure ⟨hframes, hms, hcs, hfbs⟩
      | exact actionSafe_pure ⟨htop (jump f hitPc) _ _ hhit, hms, hcs, hfbs⟩)
  · -- closureSpec
    rename_i _ _ _ _ _ _ _ csHitPc
    simp only [stepFused, stepOpt, State.halt, storeTop]
    cases ht : takeLocals f _ with
    | none =>
        by_cases hz : csHitPc = 0 <;> simp [hz]
        · exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
        · exact actionSafe_pure ⟨hframes, hms, hcs, hfbs⟩
    | some p =>
        rcases p with ⟨vs, f1⟩
        have hpc1 := takeLocals_pc ht
        have hf1 : FrameSafe Bad f1 := by
          intro c pc hp; rw [hpc1] at hp; exact hf c pc hp
        by_cases hz : csHitPc = 0
        · subst hz
          simp only [beq_self_eq_true, ↓reduceIte]
          repeat' (
            first
            | (split; try dsimp only [State.halt, storeTop])
            | exact actionSafe_pure ⟨htop f1 _ _ hf1, hms, hcs, hfbs⟩)
        · have hzb : (csHitPc == 0) = false := beq_false_of_ne hz
          have hhitCs : FrameSafe Bad (jump f1 csHitPc) := by
            intro c pc hp; simp [jump, hpc1, hfpc] at hp
            obtain ⟨rfl, rfl⟩ := hp
            exact htgts csHitPc (by simp [BInstr.jumpTargets, hz])
          simp only [hzb, Bool.false_eq_true, ↓reduceIte]
          repeat' (
            first
            | (split; try dsimp only [State.halt, storeTop])
            | exact actionSafe_pure ⟨hframes, hms, hcs, hfbs⟩
            | exact actionSafe_pure ⟨htop (jump f1 csHitPc) _ _ hhitCs, hms, hcs, hfbs⟩)
  · -- move
    simp only [stepFused, stepOpt, State.halt, storeTop]
    cases ht : f.takeLocal _ with
    | none => exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
    | some p =>
        rcases p with ⟨v, f1⟩
        have hf1 : FrameSafe Bad f1 := by
          intro c pc hp; rw [takeLocal_pc ht] at hp; exact hf c pc hp
        dsimp only
        split
        · exact actionSafe_pure ⟨hsf, trivial, hcs, hfbs⟩
        · exact actionSafe_pure ⟨htop f1 _ _ hf1, hms, hcs, hfbs⟩
  · -- jump
    rename_i jTarget
    simp only [stepFused, stepOpt]
    exact actionSafe_pure ⟨hjump f jTarget rfl (htgts jTarget (by simp [BInstr.jumpTargets])),
      hms, hcs, hfbs⟩
  · -- guardInlined
    rename_i gCallee gMissPc
    simp only [stepFused, stepOpt]
    have hmiss := hjump f gMissPc rfl (htgts gMissPc (by simp [BInstr.jumpTargets]))
    refine actionSafe_pure ⟨?_, hms, hcs, hfbs⟩
    dsimp only
    repeat' (first | exact hframes | exact hmiss | split)
  · -- unpackOwned
    rename_i uObj uReuse uDsts uHitPc
    simp only [stepFused, stepOpt]
    have hhit_ok : ¬ Bad code uHitPc := htgts uHitPc (by simp [BInstr.jumpTargets])
    repeat' (
      first
      | exact actionSafe_pure ⟨hframes, hms, hcs, hfbs⟩
      | (cases ht : f.takeLocal uObj with
         | none => exact actionSafe_pure ⟨hframes, hms, hcs, hfbs⟩
         | some p =>
             rcases p with ⟨_, f1⟩
             dsimp only
             refine actionSafe_pure ⟨?_, hms, hcs, hfbs⟩
             intro g hg; simp only [List.mem_cons] at hg
             rcases hg with rfl | hg
             · intro c pc hp
               rw [foldl_setLocal_pc] at hp
               have hpc1 := takeLocal_pc ht
               simp [jump, hpc1, hfpc] at hp
               obtain ⟨rfl, rfl⟩ := hp; exact hhit_ok
             · exact hrest g hg)
      | split)
  · -- performScalar
    rename_i pDst pEff pOp pArg
    simp only [stepFused]
    exact performScalar_step_safe_in h0 hf hrest hms hcs hfbs
  · -- tryCall
    rename_i tDst tBody tCallee tPre tGuards tArgs tSel tSelCaps tHit
    simp only [stepFused]
    exact tryCall_step_safe_in h0 hfpc
      (htgts tHit (by simp [BInstr.jumpTargets])) hframes hrest hms hcs hfbs
  · -- performUnitMemo
    rename_i pDst pEff pOp pUnit
    simp only [stepFused]
    exact performUnitMemo_step_safe_in h0 hf hrest hms hcs hfbs
  · -- callDirect
    rename_i dDsts dCode dArgs dGuards dHit
    simp only [stepFused, stepOpt]
    exact directCall_step_safe_in h0fn h0dir hfpc
      (htgts dHit (by simp [BInstr.jumpTargets])) hframes hrest hms hcs hfbs
  · -- tailCallDirect
    rename_i dDsts dCode dArgs dGuards dHit
    simp only [stepFused, stepOpt]
    exact directCall_step_safe_in h0fn h0dir hfpc
      (htgts dHit (by simp [BInstr.jumpTargets])) hframes hrest hms hcs hfbs
  · -- returnMulti
    rename_i rVals
    simp only [stepFused]
    exact returnMulti_step_safe_in hsf hrest hms hcs hfbs
  · -- listGetBranch
    rename_i lgDst lgIdx lgLst lgSome lgNone
    simp only [stepFused]
    exact listGetBranch_step_safe_in hfpc
      (htgts lgSome (by simp [BInstr.jumpTargets])) hframes hrest hms hcs hfbs
  · -- stringCharCodeAtBranch
    rename_i scDst scIdx scStr scSome scNone
    simp only [stepFused]
    exact stringCharCodeAtBranch_step_safe_in hfpc
      (htgts scSome (by simp [BInstr.jumpTargets])) hframes hrest hms hcs hfbs
  · -- compareOrdBranch
    rename_i coLeft coRight coLt coEq coGt
    simp only [stepFused]
    exact compareOrdBranch_step_safe_in hfpc
      (htgts coLt (by simp [BInstr.jumpTargets])) hframes hrest hms hcs hfbs
  · -- seqNextBranch
    rename_i snDst snIter snSome snNone snFb
    simp only [stepFused]
    exact seqNextBranch_step_safe_in hfpc
      (htgts snSome (by simp [BInstr.jumpTargets])) hframes hrest hms hcs hfbs
  · -- hamtGetBranch
    rename_i hgDst hgKey hgMap hgSome hgNone hgFb
    simp only [stepFused]
    exact hamtGetBranch_step_safe_in hfpc
      (htgts hgSome (by simp [BInstr.jumpTargets])) hframes hrest hms hcs hfbs

theorem stepInstr_safe {Bad : CodeId → Nat → Prop} (h0 : ∀ c, ¬ Bad c 0)
    {bp : BProgram} {s : State} {f : Frame} {rest : List Frame}
    {code : CodeId} {pcNext : Nat} {i : BInstr}
    (hfpc : f.pc = some (code, pcNext))
    (hnext : ¬ Bad code pcNext)
    (htgts : ∀ t ∈ i.jumpTargets, ¬ Bad code t)
    (hsf : FramesSafe Bad s.frames)
    (hrest : FramesSafe Bad rest)
    (hms : ModeSafe Bad s.mode)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    ActionSafe Bad (stepInstr bp s f rest i) :=
  stepInstr_safe_in (fun c _ => h0 c) (fun c _ => h0 c)
    hfpc hnext htgts hsf hrest hms hcs hfbs

theorem stepByteNoFuel_safe {Bad : CodeId → Nat → Prop} (h0 : ∀ c, ¬ Bad c 0)
    {bp : BProgram} {s : State}
    (hcode : ∀ c pc i, ¬ Bad c pc → bp.instrAt c pc = some i →
      ¬ Bad c (pc + 1) ∧ ∀ t ∈ i.jumpTargets, ¬ Bad c t)
    (hdircode : ∀ c pc i, ¬ Bad c pc → bp.directInstrAt c pc = some i →
      ¬ Bad c (pc + 1) ∧ ∀ t ∈ i.jumpTargets, ¬ Bad c t)
    (hs : StateSafe Bad s) :
    ActionSafe Bad (stepByteNoFuel bp s) := by
  unfold stepByteNoFuel stepNoFuel
  have hnr := stepNonRunning_safe (bp := bp) h0 hs
  cases hm : s.mode with
  | halted _ => exact actionSafe_stuck
  | unwinding cause => exact actionSafe_pure (hnr.1 cause hm)
  | closing oid ex pf res => exact actionSafe_pure (hnr.2.1 oid ex pf res hm)
  | discarding fs ex res => exact actionSafe_pure (hnr.2.2.1 fs ex res hm)
  | scheduling => exact actionSafe_pure (hnr.2.2.2 hm)
  | running =>
      dsimp only; unfold stepCode
      cases hfr : s.frames with
      | nil =>
          dsimp only [State.halt]
          split
          · exact actionSafe_pure ⟨hs.frames, trivial, hs.conts, hs.fibers⟩
          · exact actionSafe_pure ⟨(fun _ h => by cases h), trivial, hs.conts, hs.fibers⟩
      | cons fr rest =>
          dsimp only [State.halt]
          have hfr_s : FrameSafe Bad fr := hs.frames fr (hfr ▸ List.mem_cons_self)
          have hrest_s : FramesSafe Bad rest :=
            fun g hg => hs.frames g (hfr ▸ List.mem_cons_of_mem _ hg)
          cases hpc : fr.pc with
          | none => exact actionSafe_pure ⟨hs.frames, trivial, hs.conts, hs.fibers⟩
          | some cp =>
              rcases cp with ⟨code, pc⟩
              dsimp only
              cases hins : bp.instrAt code pc with
              | none =>
                  cases hdir : bp.directInstrAt code pc with
                  | none => exact actionSafe_pure ⟨hs.frames, trivial, hs.conts, hs.fibers⟩
                  | some instr =>
                      dsimp only
                      obtain ⟨hnx, htg⟩ := hdircode code pc instr (hfr_s code pc hpc) hdir
                      exact stepInstr_safe (bp := bp) (s := s)
                        (f := { fr with pc := some (code, pc + 1) }) (rest := rest)
                        h0 rfl hnx htg hs.frames hrest_s hs.mode hs.conts hs.fibers (i := instr)
              | some instr =>
                  dsimp only
                  obtain ⟨hnx, htg⟩ := hcode code pc instr (hfr_s code pc hpc) hins
                  exact stepInstr_safe (bp := bp) (s := s)
                    (f := { fr with pc := some (code, pc + 1) }) (rest := rest)
                    h0 rfl hnx htg hs.frames hrest_s hs.mode hs.conts hs.fibers (i := instr)

end Flick.Bytecode
