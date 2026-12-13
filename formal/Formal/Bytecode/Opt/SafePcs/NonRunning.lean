import Formal.Bytecode.Opt.SafePcs.Ops

/-!
# Interior-PC Exclusion Preservation Across Non-Running Machine Modes (#981)
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem stepNonRunning_safe_in {Bad : CodeId → Nat → Prop}
    {bp : BProgram} (h0 : ∀ c, (bp.shell.getFunction c).isSome = true → ¬ Bad c 0)
    {s : State} (hs : StateSafe Bad s) :
    (∀ cause, s.mode = .unwinding cause → StateSafe Bad (stepUnwinding bp.shell s cause).2) ∧
    (∀ oid ex pf res, s.mode = .closing oid ex pf res →
      StateSafe Bad (stepClosing s oid ex pf res).2) ∧
    (∀ fs ex res, s.mode = .discarding fs ex res →
      StateSafe Bad (stepDiscarding bp.shell s fs ex res).2) ∧
    (s.mode = .scheduling → StateSafe Bad (stepScheduling s).2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro cause _
    unfold stepUnwinding
    cases hfr : s.frames with
    | nil => exact ⟨hs.frames, trivial, hs.conts, hs.fibers⟩
    | cons fr rest =>
        dsimp only
        have hrest : FramesSafe Bad rest := fun g hg => hs.frames g (hfr ▸ List.mem_cons_of_mem _ hg)
        cases fr.dest with
        | catch_ handler _ =>
            dsimp only [unwindInto, releaseFrameResources]
            cases cause with
            | fail _ =>
                dsimp only
                cases handler with
                | obj cid =>
                    dsimp only
                    cases ( _ : Heap).get cid with
                    | none => exact ⟨hrest, trivial, hs.conts, hs.fibers⟩
                    | some e =>
                        rcases e with ⟨_, obj⟩
                        cases obj with
                        | closure code _ =>
                            dsimp only
                            cases hfn : bp.shell.getFunction code with
                            | none => exact ⟨hrest, trivial, hs.conts, hs.fibers⟩
                            | some fn =>
                                dsimp only; split
                                · refine ⟨?_, trivial, hs.conts, hs.fibers⟩
                                  intro g hg; simp only [List.mem_cons] at hg
                                  rcases hg with rfl | hg
                                  · exact enterFrame_safe_at rfl code (h0 code (by rw [hfn]; rfl)) fn _ _ _
                                  · exact hrest g hg
                                · exact ⟨hrest, trivial, hs.conts, hs.fibers⟩
                        | _ => exact ⟨hrest, trivial, hs.conts, hs.fibers⟩
                | _ => exact deliverToFrame_safe _ _ _ hrest hs.conts hs.fibers
            | _ => exact ⟨hrest, trivial, hs.conts, hs.fibers⟩
        | discontinue contId _ =>
            dsimp only [unwindInto]
            let sRel := releaseFrameResources { s with frames := rest } fr
            let s1 := { sRel with currentEvidence := rest.head?.bind Frame.evidence }
            cases hget : s1.getCont contId with
            | some cst =>
                have hc := cont_lookup_safe hs.conts hget
                cases cst with
                | live _ _ _ =>
                    exact ⟨hrest, hc, setCont_safe trivial hs.conts, hs.fibers⟩
                | _ => exact ⟨hrest, trivial, hs.conts, hs.fibers⟩
            | none => exact ⟨hrest, trivial, hs.conts, hs.fibers⟩
        | _ =>
            dsimp only [unwindInto, releaseFrameResources, beginCloseOwner]
            repeat' (first
              | exact ⟨hrest, trivial, hs.conts, hs.fibers⟩
              | exact deliverToFrame_safe _ _ _ hrest hs.conts hs.fibers
              | split)
  · intro oid ex pf res hm
    have hms : ModeSafe Bad (.closing oid ex pf res) := by
      have h := hs.mode; rw [hm] at h; exact h
    have hms_any : ∀ pf', ModeSafe Bad (.closing oid ex pf' res) := by
      intro _; cases res <;> exact hms
    have hfin : ∀ (x : State), FramesSafe Bad x.frames →
        (∀ p ∈ x.continuations, ContSafe Bad p.2) →
        (∀ fb ∈ x.fibers, FramesSafe Bad fb.frames) →
        StateSafe Bad (finishCloseResume x res) := by
      intro x hx hc hfb
      cases res with
      | deliverVal _ b v => exact deliverToFrame_safe _ b v hx hc hfb
      | continueUnwind _ _ => exact ⟨hx, trivial, hc, hfb⟩
      | continueDiscard _ _ _ _ => exact ⟨hx, hms, hc, hfb⟩
    unfold stepClosing
    cases s.getOwner oid with
    | none => exact hfin s hs.frames hs.conts hs.fibers
    | some o =>
        dsimp only [State.setOwner]
        cases o.phase with
        | closed => exact hfin s hs.frames hs.conts hs.fibers
        | open_ => exact ⟨hs.frames, hms, hs.conts, hs.fibers⟩
        | closingHooks =>
            dsimp only; cases o.hooks <;> (dsimp only; exact ⟨hs.frames, hms, hs.conts, hs.fibers⟩)
        | closingChildren =>
            dsimp only; cases o.children <;> (dsimp only; exact ⟨hs.frames, hms_any _, hs.conts, hs.fibers⟩)
        | finalizing =>
            dsimp only
            cases pf with
            | cons _ _ => dsimp only; exact ⟨hs.frames, hms_any _, hs.conts, hs.fibers⟩
            | nil => dsimp only; exact hfin _ hs.frames hs.conts hs.fibers
  · intro fs ex res hm
    have hfs_d : FramesSafe Bad fs := by
      have h := hs.mode; rw [hm] at h; exact h
    unfold stepDiscarding
    cases fs with
    | nil =>
        dsimp only
        cases res with
        | deliverVal b v => exact deliverToFrame_safe _ (some b) v hs.frames hs.conts hs.fibers
        | returnNone b => exact deliverToFrame_safe _ (some b) _ hs.frames hs.conts hs.fibers
        | resumeUnwind _ => exact ⟨hs.frames, trivial, hs.conts, hs.fibers⟩
        | invokeAbort _ _ b => exact deliverToFrame_safe _ (some b) .unit hs.frames hs.conts hs.fibers
        | invokeControl _ _ contId b =>
            dsimp only [discardDone]
            cases hget : ({ s with heap := _ } : State).getCont contId with
            | some cst =>
                have hc := cont_lookup_safe hs.conts hget
                cases cst with
                | live _ _ _ =>
                    exact ⟨hs.frames, hc, setCont_safe trivial hs.conts, hs.fibers⟩
                | _ => exact deliverToFrame_safe _ (some b) .unit hs.frames hs.conts hs.fibers
            | none => exact deliverToFrame_safe _ (some b) .unit hs.frames hs.conts hs.fibers
        | loopContinue id code args b =>
            dsimp only [discardDone]
            cases hp : pushCallFrame bp.shell _ code args (.loop_ id code args b) with
            | some s' => exact pushCallFrame_safe_in h0 rfl hp hs.frames hs.conts hs.fibers
            | none => exact ⟨hs.frames, trivial, hs.conts, hs.fibers⟩
    | cons fr rest =>
        dsimp only
        have hrest : FramesSafe Bad rest := fun g hg => hfs_d g (List.mem_cons_of_mem _ hg)
        cases fr.dest with
        | discontinue contId _ =>
            dsimp only [discardFrame, releaseFrameResources, State.getCont]
            refine ⟨hs.frames, ?_, setCont_safe trivial hs.conts, hs.fibers⟩
            intro g hg; rw [List.mem_append] at hg
            rcases hg with hg | hg
            · revert hg
              cases hfnd : s.continuations.find? (fun p => p.1 == contId) with
              | none => intro h; cases h
              | some p =>
                  have hc : ContSafe Bad p.2 := hs.conts p (List.mem_of_find?_eq_some hfnd)
                  rcases p with ⟨_, cst⟩
                  cases cst with
                  | live _ _ _ => exact hc g
                  | _ => intro h; cases h
            · exact hrest g hg
        | _ =>
            dsimp only [discardFrame, releaseFrameResources, beginCloseOwner, State.leaveAct]
            repeat' (first | exact ⟨hs.frames, hrest, hs.conts, hs.fibers⟩ | split)
  · intro _
    unfold stepScheduling
    cases s.runQueue with
    | nil => exact ⟨hs.frames, trivial, hs.conts, hs.fibers⟩
    | cons nextFid _ =>
        dsimp only
        cases hfind : s.fibers.find? (fun fb => fb.id == nextFid) with
        | none => exact ⟨hs.frames, trivial, hs.conts, hs.fibers⟩
        | some fb =>
            dsimp only
            have hfb : FramesSafe Bad fb.frames :=
              hs.fibers fb (List.mem_of_find?_eq_some hfind)
            split <;> exact ⟨hfb, trivial, hs.conts, hs.fibers⟩

theorem stepNonRunning_safe {Bad : CodeId → Nat → Prop} (h0 : ∀ c, ¬ Bad c 0)
    {bp : BProgram} {s : State} (hs : StateSafe Bad s) :
    (∀ cause, s.mode = .unwinding cause → StateSafe Bad (stepUnwinding bp.shell s cause).2) ∧
    (∀ oid ex pf res, s.mode = .closing oid ex pf res →
      StateSafe Bad (stepClosing s oid ex pf res).2) ∧
    (∀ fs ex res, s.mode = .discarding fs ex res →
      StateSafe Bad (stepDiscarding bp.shell s fs ex res).2) ∧
    (s.mode = .scheduling → StateSafe Bad (stepScheduling s).2) :=
  stepNonRunning_safe_in (fun c _ => h0 c) hs

end Flick.Bytecode
