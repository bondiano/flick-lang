import Formal.Bytecode.Opt.SafePcs.Base

/-!
# Interior-PC Exclusion Preservation Across `stepOp` (#981)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

set_option maxHeartbeats 600000 in
theorem stepOp_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram} (h0 : ∀ c, (bp.shell.getFunction c).isSome = true → ¬ Bad c 0)
    {s : State} {f : Frame} {rest : List Frame}
    {dst : Local} {op : MemOp}
    (hf : FrameSafe Bad f) (hrest : FramesSafe Bad rest)
    (hms : ModeSafe Bad s.mode)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    ActionSafe Bad (stepOp bp.shell s f rest dst op) := by
  have hframes : FramesSafe Bad (f :: rest) := by
    intro g hg; simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hf
    · exact hrest g hg
  have hstore : ∀ (s1 : State) (f1 : Frame) (b : Local) (v : Val),
      f1.pc = f.pc →
      ModeSafe Bad s1.mode →
      (∀ p ∈ s1.continuations, ContSafe Bad p.2) →
      (∀ fb ∈ s1.fibers, FramesSafe Bad fb.frames) →
      StateSafe Bad (storeTop s1 f1 rest b v) := by
    intro s1 f1 b v hpc hm1 hc1 hfb1
    refine ⟨?_, hm1, hc1, hfb1⟩
    intro g hg; simp only [storeTop, List.mem_cons] at hg
    rcases hg with rfl | hg
    · intro c pc hp; simp [Frame.setLocal, hpc] at hp; exact hf c pc hp
    · exact hrest g hg
  cases op with
  | literal _ | serviceTag _ | readOwnerEvidence | label _ =>
      dsimp only [stepOp]; exact actionSafe_pure (hstore _ f dst _ rfl hms hcs hfbs)
  | construct _ _ _ _ | constructWithDicts _ _ _ _ _ =>
      dsimp only [stepOp, stepConstruct]
      cases ht : takeLocals f _ with
      | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
      | some p =>
          dsimp only
          split <;> exact actionSafe_pure (hstore _ p.2 dst _ (takeLocals_pc ht) hms hcs hfbs)
  | project _ _ _ =>
      dsimp only [stepOp, stepProject, State.halt]
      repeat' (
        first
        | split
        | exact actionSafe_pure (hstore _ f dst _ rfl hms hcs hfbs)
        | exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩)
  | record _ | closure _ _ | task _ _ | dictionary _ | generateLazy _ _ _ _ =>
      dsimp only [stepOp, State.halt]
      cases ht : takeLocals f _ with
      | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
      | some p => exact actionSafe_pure (hstore _ p.2 dst _ (takeLocals_pc ht) hms hcs hfbs)
  | field _ _ | fieldSlot _ _ _ =>
      dsimp only [stepOp, stepField, State.halt]
      repeat' (
        first
        | split
        | exact actionSafe_pure (hstore _ f dst _ rfl hms hcs hfbs)
        | exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
        | (apply actionSafe_host; intro resp w; unfold applyHostResp; cases resp with
            | ok _ => exact hstore _ f dst _ rfl hms hcs hfbs
            | fail _ | fault _ => exact ⟨hframes, trivial, hcs, hfbs⟩))
  | unboxBorrow _ | match_ _ _ _ | structure_ _ _ =>
      dsimp only [stepOp, State.halt]
      repeat' (
        first
        | split
        | exact actionSafe_pure (hstore _ f dst _ rfl hms hcs hfbs)
        | exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩)
  | update _ _ | reuse _ _ _ _ _ | reuseWithDicts _ _ _ _ _ _ | reuseRecord _ _
  | binary _ _ _ | varSet _ _ =>
      dsimp only [stepOp, stepUpdate, stepReuseTagged, stepReuseRecord, State.setVar, State.halt]
      repeat' (
        first
        | split
        | exact actionSafe_pure (hstore _ _ dst _ (takeLocals_pc (by assumption)) hms hcs hfbs)
        | exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩)
  | not_ _ | neg _ _ | boxAggregate _ _ | dropReuse _ | unboxConsume _ | varGet _ =>
      dsimp only [stepOp, stepDropReuse, stepUnboxConsume, State.halt]
      repeat' (
        first
        | split
        | exact actionSafe_pure (hstore _ _ dst _ (takeLocal_pc (by assumption)) hms hcs hfbs)
        | exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩)
  | varMake _ =>
      dsimp only [stepOp, State.halt]
      cases ht : f.takeLocal _ with
      | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
      | some p =>
          exact actionSafe_pure
            (hstore _ { p.2 with vars := _ } dst _ (by dsimp only; exact takeLocal_pc ht) hms hcs hfbs)
  | recoveryResult sel =>
      dsimp only [stepOp]
      cases sel with
      | none => exact actionSafe_pure (hstore _ f dst _ rfl hms hcs hfbs)
      | some l =>
          dsimp only
          cases ht : f.takeLocal l with
          | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
          | some p => exact actionSafe_pure (hstore _ p.2 dst _ (takeLocal_pc ht) hms hcs hfbs)
  | await_ _ =>
      dsimp only [stepOp]
      cases ht : f.takeLocal _ with
      | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
      | some p =>
          dsimp only
          have h1 : FramesSafe Bad (p.2 :: rest) := by
            intro g hg; simp only [List.mem_cons] at hg
            rcases hg with rfl | hg
            · intro c pc hp; rw [takeLocal_pc ht] at hp; exact hf c pc hp
            · exact hrest g hg
          exact actionSafe_pure (awaitTaskVal_safe_in h0 _ p.1 (.bind dst) h1 hcs hfbs)
  | apply fn arg =>
      dsimp only [stepOp, State.halt]
      split
      · rename_i _ _ f1 ht
        have h1 : FramesSafe Bad (f1 :: rest) := by
          intro g hg; simp only [List.mem_cons] at hg
          rcases hg with rfl | hg
          · intro c pc hp; rw [takeLocals_pc ht] at hp; exact hf c pc hp
          · exact hrest g hg
        exact actionSafe_pure (applyClosureVal_safe_in h0 _ _ _ (.bind dst) h1 hcs hfbs)
      · exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
  | call _ _ | loop_ _ _ _ | functionBoundary _ _ | generateStrict _ _ =>
      dsimp only [stepOp]
      cases ht : takeLocals f _ with
      | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
      | some p =>
          dsimp only
          have h1 : FramesSafe Bad (p.2 :: rest) := by
            intro g hg; simp only [List.mem_cons] at hg
            rcases hg with rfl | hg
            · intro c pc hp; rw [takeLocals_pc ht] at hp; exact hf c pc hp
            · exact hrest g hg
          cases hp : pushCallFrame bp.shell _ _ _ _ with
          | none => exact actionSafe_stuck
          | some s' => exact actionSafe_pure (pushCallFrame_safe_in h0 rfl hp h1 hcs hfbs)
  | within ownerL code args | withOwnerEvidence ownerL code args =>
      dsimp only [stepOp]
      cases ht : takeLocals f (ownerL :: args) with
      | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
      | some p =>
          rcases p with ⟨allVs, f1⟩
          cases allVs with
          | nil => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
          | cons hd vs =>
              have h1 : FramesSafe Bad (f1 :: rest) := by
                intro g hg; simp only [List.mem_cons] at hg
                rcases hg with rfl | hg
                · intro c pc hp; rw [takeLocals_pc ht] at hp; exact hf c pc hp
                · exact hrest g hg
              cases hd <;> dsimp only <;> (try exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩) <;> (
                cases hp : pushCallFrame bp.shell _ code vs _ with
                | none => exact actionSafe_stuck
                | some s' => exact actionSafe_pure (pushCallFrame_safe_in h0 rfl hp h1 hcs hfbs))
  | global name =>
      dsimp only [stepOp]
      cases ({ s with frames := f :: rest } : State).getGlobal name with
      | some cachedOpt =>
          cases cachedOpt <;> dsimp only
          · exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
          · exact actionSafe_pure (hstore _ f dst _ rfl hms hcs hfbs)
      | none =>
          dsimp only
          cases bp.shell.getGlobal name with
          | none => exact actionSafe_stuck
          | some code =>
              dsimp only
              cases hp : pushCallFrame bp.shell _ code [] _ with
              | none => exact actionSafe_stuck
              | some s' => exact actionSafe_pure (pushCallFrame_safe_in h0 rfl hp hframes hcs hfbs)
  | method _ _ =>
      dsimp only [stepOp]
      repeat' (
        first
        | exact actionSafe_pure (hstore _ f dst _ rfl hms hcs hfbs)
        | exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
        | exact actionSafe_pure (applyClosureVal_safe_in h0 _ _ _ _ hframes hcs hfbs)
        | split)
  | handle _ _ _ _ =>
      dsimp only [stepOp, stepHandle]
      cases ht : takeLocals f _ with
      | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
      | some p =>
          rcases p with ⟨vs, f1⟩
          cases vs with
          | nil => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
          | cons bodyVal _ =>
              dsimp only
              have h1 : FramesSafe Bad (f1 :: rest) := by
                intro g hg; simp only [List.mem_cons] at hg
                rcases hg with rfl | hg
                · intro c pc hp; rw [takeLocals_pc ht] at hp; exact hf c pc hp
                · exact hrest g hg
              exact actionSafe_pure (applyClosureVal_safe_in h0 _ bodyVal .unit _ h1 hcs hfbs)
  | perform _ _ _ _ =>
      dsimp only [stepOp, stepPerform]
      cases ht : takeLocals f _ with
      | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
      | some p =>
          dsimp only
          have h1 : FramesSafe Bad (p.2 :: rest) := by
            intro g hg; simp only [List.mem_cons] at hg
            rcases hg with rfl | hg
            · intro c pc hp; rw [takeLocals_pc ht] at hp; exact hf c pc hp
            · exact hrest g hg
          cases hfind : findHandlerFrame { s with frames := f :: rest } _ _ [] (p.2 :: rest) with
          | none => exact actionSafe_pure ⟨h1, trivial, hcs, hfbs⟩
          | some res =>
              rcases res with ⟨_, _, _, _, iop⟩
              obtain ⟨hcap, hbel⟩ := findHandlerFrame_safe (by intro _ h; cases h) h1 hfind
              dsimp only
              cases iop.cls with
              | tail => exact actionSafe_pure (applyClosureVal_safe_in h0 _ _ _ _ h1 hcs hfbs)
              | abort => exact actionSafe_pure ⟨hbel, hcap, hcs, hfbs⟩
              | control =>
                  exact actionSafe_pure
                    (applyClosureVal_safe_in h0 _ _ _ _ hbel (setCont_safe hcap hcs) hfbs)
  | loopExit id val =>
      dsimp only [stepOp]
      cases ht : takeLocals f val.toList with
      | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
      | some p =>
          dsimp only
          have h1 : FramesSafe Bad (p.2 :: rest) := by
            intro g hg; simp only [List.mem_cons] at hg
            rcases hg with rfl | hg
            · intro c pc hp; rw [takeLocals_pc ht] at hp; exact hf c pc hp
            · exact hrest g hg
          cases hs : splitAtDest (loopDest id) (p.2 :: rest) with
          | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
          | some q =>
              rcases q with ⟨above, target, ⟨_, _, _⟩, below⟩
              obtain ⟨hab, hbel⟩ := splitAtDest_safe hs h1
              dsimp only
              split
              · exact actionSafe_pure ⟨hbel, hab, hcs, hfbs⟩
              · refine actionSafe_pure ⟨hbel, ?_, hcs, hfbs⟩
                intro g hg; rw [List.mem_append, List.mem_singleton] at hg
                rcases hg with hg | rfl
                · exact hab g (List.mem_append.mpr (Or.inl hg))
                · exact hab target (List.mem_append.mpr (Or.inr (by simp)))
  | unwrapOption opt =>
      dsimp only [stepOp, State.halt]
      cases ht : f.takeLocal opt with
      | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
      | some p =>
          rcases p with ⟨v0, f1⟩
          have h1 : FramesSafe Bad (f1 :: rest) := by
            intro g hg; simp only [List.mem_cons] at hg
            rcases hg with rfl | hg
            · intro c pc hp; rw [takeLocal_pc ht] at hp; exact hf c pc hp
            · exact hrest g hg
          cases v0 with
          | obj _ =>
              dsimp only
              repeat' (
                first
                | split
                | exact actionSafe_pure (hstore _ f1 dst _ (takeLocal_pc ht) hms hcs hfbs)
                | exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
                | (rename_i _ _ _ _ hs;
                   obtain ⟨hab, hbel⟩ := splitAtDest_safe hs h1;
                   exact actionSafe_pure ⟨hbel, hab, hcs, hfbs⟩))
          | _ => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
  | yield_ _ | seqOpen _ | seqNext _ =>
      dsimp only [stepOp, State.setIter, State.halt, State.enterUnwind]
      repeat' (
        first
        | split
        | exact actionSafe_pure (hstore _ _ dst _ (takeLocal_pc (by assumption)) hms hcs hfbs)
        | exact actionSafe_pure
            (hstore _ _ dst _ (by dsimp only; exact takeLocal_pc (by assumption)) hms hcs hfbs)
        | exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩)
  | foreignCall _ _ =>
      dsimp only [stepOp, State.halt]
      cases ht : takeLocals f _ with
      | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
      | some p =>
          have h1 : FramesSafe Bad (p.2 :: rest) := by
            intro g hg; simp only [List.mem_cons] at hg
            rcases hg with rfl | hg
            · intro c pc hp; rw [takeLocals_pc ht] at hp; exact hf c pc hp
            · exact hrest g hg
          apply actionSafe_host; intro resp w; unfold applyHostResp
          cases resp with
          | ok _ => exact hstore _ p.2 dst _ (takeLocals_pc ht) hms hcs hfbs
          | fail _ | fault _ => exact ⟨h1, trivial, hcs, hfbs⟩
  | intrinsic kind args =>
      dsimp only [stepOp]
      cases ht : takeLocals f args with
      | none => exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
      | some p =>
          dsimp only
          have hf1 : FrameSafe Bad p.2 := by
            intro c pc hp; rw [takeLocals_pc ht] at hp; exact hf c pc hp
          have h1 : FramesSafe Bad (p.2 :: rest) := by
            intro g hg; simp only [List.mem_cons] at hg
            rcases hg with rfl | hg
            · exact hf1
            · exact hrest g hg
          cases kind with
          | fiberSpawn =>
              dsimp only [stepIntrinsic]
              exact actionSafe_pure (hstore _ p.2 dst _ (takeLocals_pc ht) hms hcs fun fb hfb => by
                simp only [List.mem_cons] at hfb
                rcases hfb with rfl | hfb
                · dsimp only
                  cases p.1.headD .unit with
                  | obj cid =>
                      dsimp only
                      cases s.heap.get cid with
                      | none => intro _ hg; cases hg
                      | some e =>
                          rcases e with ⟨_, obj⟩
                          cases obj with
                          | task code _ =>
                              dsimp only
                              cases hfn : bp.shell.getFunction code with
                              | none => intro _ hg; cases hg
                              | some fn =>
                                  dsimp only
                                  split
                                  · intro g hg; simp only [List.mem_singleton] at hg; subst g
                                    exact enterFrame_safe_at rfl code (h0 code (by rw [hfn]; rfl)) fn _ _ _
                                  · intro _ hg; cases hg
                          | _ => intro _ hg; cases hg
                  | _ => intro _ hg; cases hg
                · exact hfbs fb hfb)
          | fiberInterrupt =>
              dsimp only [stepIntrinsic, faultDrop]
              split
              · exact actionSafe_pure (hstore _ p.2 dst _ (takeLocals_pc ht) hms hcs fun fb hfb => by
                  simp only [List.mem_map] at hfb
                  obtain ⟨fb₀, hfb₀, rfl⟩ := hfb
                  split <;> exact hfbs fb₀ hfb₀)
              · exact actionSafe_pure ⟨h1, trivial, hcs, hfbs⟩
          | fiberYield =>
              dsimp only [stepIntrinsic]
              have hst : StateSafe Bad (storeTop { s with heap := _ } p.2 rest dst .unit) :=
                hstore _ p.2 dst .unit (takeLocals_pc ht) hms hcs hfbs
              exact actionSafe_pure ⟨hst.frames, trivial, hcs, hfbs⟩
          | arena op =>
              dsimp only [stepIntrinsic, stepArena]
              split
              · apply actionSafe_host; intro resp w; unfold applyHostResp
                cases resp with
                | ok _ => exact hstore _ p.2 dst _ (takeLocals_pc ht) hms hcs hfbs
                | fail _ | fault _ => exact ⟨h1, trivial, hcs, hfbs⟩
              · apply actionSafe_pure
                dsimp only [arenaNext, withBuffer, withBlock, storeTagged, arenaFault, arenaClosed,
                  State.liveArena, State.setArena, State.halt, State.enterUnwind, State.setOwner]
                repeat' (
                  first
                  | split
                  | exact ⟨h1, trivial, hcs, hfbs⟩
                  | exact hstore _ p.2 dst _ (takeLocals_pc ht) hms hcs hfbs)
          | hostPrint | hostPrimitive _ | hostService _ | cli _ =>
              dsimp only [stepIntrinsic]
              apply actionSafe_host; intro resp w; unfold applyHostResp
              cases resp with
              | ok _ => exact hstore _ p.2 dst _ (takeLocals_pc ht) hms hcs hfbs
              | fail _ | fault _ => exact ⟨h1, trivial, hcs, hfbs⟩
          | _ =>
              dsimp only [stepIntrinsic, faultDrop, State.halt, State.enterUnwind,
                State.setOwner, State.setCell, State.setLazy, State.setVar, State.setIter,
                State.setGlobal, State.removeAct, State.setCont]
              repeat' (
                first
                | (split; try dsimp only [faultDrop, State.halt, State.enterUnwind])
                | exact actionSafe_pure ⟨hframes, trivial, hcs, hfbs⟩
                | exact actionSafe_pure ⟨h1, trivial, hcs, hfbs⟩
                | exact actionSafe_pure (hstore _ p.2 dst _ (takeLocals_pc ht) hms hcs hfbs)
                | exact actionSafe_pure (applyClosureVal_safe_in h0 _ _ _ _ h1 hcs hfbs)
                | exact actionSafe_pure (awaitTaskVal_safe_in h0 _ _ _ h1 hcs hfbs))

theorem stepOp_safe {Bad : CodeId → Nat → Prop} (h0 : ∀ c, ¬ Bad c 0)
    {bp : BProgram} {s : State} {f : Frame} {rest : List Frame}
    {dst : Local} {op : MemOp}
    (hf : FrameSafe Bad f) (hrest : FramesSafe Bad rest)
    (hms : ModeSafe Bad s.mode)
    (hcs : ∀ p ∈ s.continuations, ContSafe Bad p.2)
    (hfbs : ∀ fb ∈ s.fibers, FramesSafe Bad fb.frames) :
    ActionSafe Bad (stepOp bp.shell s f rest dst op) :=
  stepOp_safe_in (fun c _ => h0 c) hf hrest hms hcs hfbs

end Flick.Bytecode
