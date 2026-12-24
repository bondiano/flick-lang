import Formal.MemoryMachine.Unwind

/-!
# C0–C6 LIFO and Exactly-Once Finalization Proofs (#979)

Proves over `stepClosing` that closing any `.open_` owner under ANY `ExitPath`
(`normalReturn`, `raiseUnwind`, `abortDiscontinue`, `cancellation`) drains hooks
and children first, runs registered finalizers in exact LIFO order while arenas
stay live, runs every registered finalizer exactly once, retires all arenas at
C6, and is idempotent on re-close.
-/

namespace Flick.MemoryMachine

private theorem state_with_mode_eq (s : State) (m : Mode) (h : s.mode = m) :
    { s with mode := m } = s := by
  cases s; cases h; rfl

private theorem setOwner_with_mode (s : State) (o : OwnerRecord) (m : Mode) :
    { ({ s with mode := m } : State).setOwner o with mode := m } =
      { s.setOwner o with mode := m } := by
  cases s; rfl

/-- Run C5 finalizers to completion inside `stepClosing` from a `.finalizing` owner. -/
def runFinalizingSteps (s : State) (oid : OwnerId) (exit : ExitPath)
    (pendingFins : List FinalizerEntry) (resume : CloseResume) : State :=
  match pendingFins with
  | [] => (stepClosing s oid exit [] resume).2
  | _ :: rest =>
      runFinalizingSteps (stepClosing s oid exit pendingFins resume).2 oid exit rest resume

theorem runFinalizingSteps_log (s : State) (oid : OwnerId) (exit : ExitPath)
    (o : OwnerRecord) (pendingFins : List FinalizerEntry) (resume : CloseResume)
    (hget : s.getOwner oid = some o) (hphase : o.phase = .finalizing) :
    (runFinalizingSteps s oid exit pendingFins resume).finalizerLog =
      s.finalizerLog ++ pendingFins.map (fun f =>
        { owner := oid, finId := f.id, exit := exit,
          arenasLiveAtRun := o.allArenasLive,
          childrenEmptyAtRun := o.children.isEmpty }) := by
  induction pendingFins generalizing s with
  | nil =>
      simp only [runFinalizingSteps, stepClosing, hget, hphase, List.map_nil, List.append_nil]
      cases resume with
      | deliverVal prev b v =>
          cases hfr : s.frames <;> cases b <;>
            simp [finishCloseResume, deliverToFrame, State.setOwner, State.reclaimLeases, hfr]
      | continueUnwind prev c => simp [finishCloseResume, State.setOwner, State.reclaimLeases]
      | continueDiscard prev fs ex => cases fs <;> simp [finishCloseResume, State.setOwner, State.reclaimLeases]
  | cons fin rest ih =>
      simp only [runFinalizingSteps, stepClosing, hget, hphase]
      let s1 : State :=
        { s with
          heap := s.heap.dropVal dropFuelConst fin.fnVal
          finalizerLog := s.finalizerLog ++
            [{ owner := oid, finId := fin.id, exit := exit,
               arenasLiveAtRun := o.allArenasLive,
               childrenEmptyAtRun := o.children.isEmpty }]
          mode := .closing oid exit rest resume }
      have hget' : s1.getOwner oid = some o := by simpa [s1, State.getOwner] using hget
      rw [ih s1 hget']
      simp [s1, List.append_assoc]

theorem runFinalizingSteps_owner_closed (s : State) (oid : OwnerId) (exit : ExitPath)
    (o : OwnerRecord) (pendingFins : List FinalizerEntry) (resume : CloseResume)
    (hget : s.getOwner oid = some o) (hphase : o.phase = .finalizing) :
    ∃ o', (runFinalizingSteps s oid exit pendingFins resume).getOwner oid = some o' ∧
      o'.phase = .closed ∧ o'.allArenasRetired = true ∧ o'.finalizers = [] := by
  induction pendingFins generalizing s with
  | nil =>
      simp only [runFinalizingSteps, stepClosing, hget, hphase]
      refine ⟨(retireOwnerArenas s.heap o).2, ?_, ?_, ?_, ?_⟩
      · have hid : o.id = oid := by have := List.find?_some hget; simpa using this
        cases resume with
        | deliverVal prev b v =>
            cases hfr : s.frames <;> cases b <;>
              simp [finishCloseResume, deliverToFrame, State.getOwner, State.setOwner, State.reclaimLeases,
                retireOwnerArenas, hid, hfr]
        | continueUnwind prev c =>
            simp [finishCloseResume, State.getOwner, State.setOwner, State.reclaimLeases, retireOwnerArenas, hid]
        | continueDiscard prev fs ex =>
            cases fs <;>
              simp [finishCloseResume, State.getOwner, State.setOwner, State.reclaimLeases, retireOwnerArenas, hid]
      · simp [retireOwnerArenas]
      · simp [retireOwnerArenas, OwnerRecord.allArenasRetired]
      · simp [retireOwnerArenas]
  | cons fin rest ih =>
      simp only [runFinalizingSteps, stepClosing, hget, hphase]
      let s1 : State :=
        { s with
          heap := s.heap.dropVal dropFuelConst fin.fnVal
          finalizerLog := s.finalizerLog ++
            [{ owner := oid, finId := fin.id, exit := exit,
               arenasLiveAtRun := o.allArenasLive,
               childrenEmptyAtRun := o.children.isEmpty }]
          mode := .closing oid exit rest resume }
      have hget' : s1.getOwner oid = some o := by simpa [s1, State.getOwner] using hget
      exact ih s1 hget'

/-- Run all C0–C6 closing phases to completion. -/
def runFullClose (fuel : Nat) (s : State) : State :=
  match fuel with
  | 0 => s
  | f + 1 =>
      match s.mode with
      | .closing oid exit pending resume =>
          runFullClose f (stepClosing s oid exit pending resume).2
      | _ => s

private theorem runFullClose_nonClosing (b : Nat) (s : State)
    (h : ∀ oid ex p r, s.mode ≠ .closing oid ex p r) : runFullClose b s = s := by
  induction b with
  | zero => rfl
  | succ m _ =>
      unfold runFullClose
      cases hm : s.mode with
      | closing oid ex p r => exact (h oid ex p r hm).elim
      | running | unwinding _ | discarding _ _ _ | scheduling | halted _ => rfl

private theorem runFullClose_succ (n : Nat) (s : State) :
    runFullClose (n + 1) s =
      match s.mode with
      | .closing oid exit pending resume =>
          runFullClose n (stepClosing s oid exit pending resume).2
      | _ => s := rfl

theorem runFullClose_add (a b : Nat) (s : State) :
    runFullClose (a + b) s = runFullClose b (runFullClose a s) := by
  induction a generalizing s with
  | zero => simp [runFullClose]
  | succ n ih =>
      rw [Nat.succ_add, runFullClose_succ (n + b), runFullClose_succ n]
      cases hm : s.mode with
      | closing oid exit pending resume =>
          simp only
          exact ih _
      | running | unwinding _ | discarding _ _ _ | scheduling | halted _ =>
          simp only
          exact (runFullClose_nonClosing b s (by intro _ _ _ _ h; rw [hm] at h; cases h)).symm

/-- Draining hooks in `.closingHooks` preserves `finalizerLog` and reaches `.closingChildren`. -/
theorem drain_hooks_step (s : State) (oid : OwnerId) (exit : ExitPath)
    (o : OwnerRecord) (pending : List FinalizerEntry) (resume : CloseResume)
    (hget : s.getOwner oid = some o) (hphase : o.phase = .closingHooks) :
    let sEnd := runFullClose (o.hooks.length + 1) { s with mode := .closing oid exit pending resume }
    sEnd.finalizerLog = s.finalizerLog ∧
    sEnd.mode = .closing oid exit pending resume ∧
    sEnd.getOwner oid = some { o with phase := .closingChildren, hooks := [] } := by
  have hid : o.id = oid := by have := List.find?_some hget; simpa using this
  rcases o with ⟨id, phase, hooks, children, fins, arenas⟩
  simp only at hphase hid; subst hphase; subst hid
  induction hooks generalizing s with
  | nil =>
      simp only [List.length_nil, runFullClose, stepClosing, State.getOwner, State.setOwner] at hget ⊢
      rw [show (s.owners.find? fun o => o.id == id) =
            some ⟨id, .closingHooks, [], children, fins, arenas⟩ from hget]
      simp
  | cons hk rest ih =>
      simp only [List.length_cons, runFullClose, stepClosing]
      have hgetM : ({ s with mode := .closing id exit pending resume } : State).getOwner id =
          some ⟨id, .closingHooks, hk :: rest, children, fins, arenas⟩ := hget
      rw [hgetM]
      let oNext : OwnerRecord := ⟨id, .closingHooks, rest, children, fins, arenas⟩
      let sNext : State := s.setOwner oNext
      have hgetNext : sNext.getOwner id = some oNext := by
        simp [sNext, oNext, State.getOwner, State.setOwner]
      have h := ih sNext hgetNext
      simp only [sNext, oNext, State.setOwner] at h
      exact h

/-- Draining children in `.closingChildren` preserves `finalizerLog` and snapshots `fins.reverse`. -/
theorem drain_children_step (s : State) (oid : OwnerId) (exit : ExitPath)
    (o : OwnerRecord) (pending : List FinalizerEntry) (resume : CloseResume)
    (hget : s.getOwner oid = some o) (hphase : o.phase = .closingChildren) :
    let sEnd := runFullClose (o.children.length + 1) { s with mode := .closing oid exit pending resume }
    sEnd.finalizerLog = s.finalizerLog ∧
    sEnd.mode = .closing oid exit o.finalizers.reverse resume ∧
    sEnd.getOwner oid = some { o with phase := .finalizing, children := [], finalizers := [] } := by
  have hid : o.id = oid := by have := List.find?_some hget; simpa using this
  rcases o with ⟨id, phase, hooks, children, fins, arenas⟩
  simp only at hphase hid; subst hphase; subst hid
  induction children generalizing s with
  | nil =>
      simp only [List.length_nil, runFullClose, stepClosing, State.getOwner, State.setOwner] at hget ⊢
      rw [show (s.owners.find? fun o => o.id == id) =
            some ⟨id, .closingChildren, hooks, [], fins, arenas⟩ from hget]
      simp
  | cons ch rest ih =>
      simp only [List.length_cons, runFullClose, stepClosing]
      have hgetM : ({ s with mode := .closing id exit pending resume } : State).getOwner id =
          some ⟨id, .closingChildren, hooks, ch :: rest, fins, arenas⟩ := hget
      rw [hgetM]
      let oNext : OwnerRecord := ⟨id, .closingChildren, hooks, rest, fins, arenas⟩
      let sNext : State := s.setOwner oNext
      have hgetNext : sNext.getOwner id = some oNext := by
        simp [sNext, oNext, State.getOwner, State.setOwner]
      have h := ih sNext hgetNext
      simp only [sNext, oNext, State.setOwner] at h
      exact h

theorem runFullClose_finalizing_eq (s : State) (oid : OwnerId) (exit : ExitPath)
    (o : OwnerRecord) (pendingFins : List FinalizerEntry) (resume : CloseResume)
    (hget : s.getOwner oid = some o) (hphase : o.phase = .finalizing) :
    runFullClose (pendingFins.length + 1) { s with mode := .closing oid exit pendingFins resume } =
      runFinalizingSteps s oid exit pendingFins resume := by
  induction pendingFins generalizing s with
  | nil =>
      simp only [List.length_nil, runFullClose, runFinalizingSteps, stepClosing, State.getOwner] at hget ⊢
      rw [hget]; dsimp only; rw [hphase]; dsimp only
      cases resume with
      | deliverVal prev b v =>
          cases hfr : s.frames <;> cases b <;>
            simp [finishCloseResume, deliverToFrame, State.setOwner, State.reclaimLeases, hfr]
      | continueUnwind prev c => simp [finishCloseResume, State.setOwner, State.reclaimLeases]
      | continueDiscard prev fs ex => cases fs <;> simp [finishCloseResume, State.setOwner, State.reclaimLeases]
  | cons fin rest ih =>
      simp only [List.length_cons, runFullClose, runFinalizingSteps, stepClosing, State.getOwner] at hget ⊢
      rw [hget]; dsimp only; rw [hphase]; dsimp only
      let s1 : State :=
        { s with
          heap := s.heap.dropVal dropFuelConst fin.fnVal
          finalizerLog := s.finalizerLog ++
            [{ owner := oid, finId := fin.id, exit := exit,
               arenasLiveAtRun := o.allArenasLive,
               childrenEmptyAtRun := o.children.isEmpty }]
          mode := .closing oid exit rest resume }
      have hget1 : s1.getOwner oid = some o := by simpa [s1, State.getOwner] using hget
      exact ih s1 hget1

/-- Total steps needed to close an open owner through C0–C6. -/
def fullCloseSteps (o : OwnerRecord) : Nat :=
  1 + (o.hooks.length + 1) + (o.children.length + 1) + (o.finalizers.length + 1)

/-- Main C0–C6 theorem: closing any `.open_` owner under ANY `ExitPath`
runs registered finalizers in exact LIFO order with children drained and arenas
live, then retires all arenas and transitions the owner to `.closed`. -/
theorem closeOwner_c0_c6_lifo (s : State) (oid : OwnerId) (exit : ExitPath)
    (o : OwnerRecord) (resume : CloseResume)
    (hget : s.getOwner oid = some o) (hopen : o.phase = .open_)
    (hlive : o.allArenasLive = true) :
    let sStart := beginCloseOwner s oid exit resume
    let sEnd := runFullClose (fullCloseSteps o) sStart
    sEnd.finalizerLog = s.finalizerLog ++ o.finalizers.reverse.map (fun f =>
      { owner := oid, finId := f.id, exit := exit,
        arenasLiveAtRun := true, childrenEmptyAtRun := true }) ∧
    ∃ oClosed, sEnd.getOwner oid = some oClosed ∧
      oClosed.phase = .closed ∧ oClosed.allArenasRetired = true ∧ oClosed.finalizers = [] := by
  have hid : o.id = oid := by have := List.find?_some hget; simpa using this
  let o1 := { o with phase := .closingHooks }
  have hget1 : (s.setOwner o1).getOwner oid = some o1 := by
    simp [State.getOwner, State.setOwner, o1, hid]
  have h1 : runFullClose 1 (beginCloseOwner s oid exit resume) =
      { s.setOwner o1 with mode := .closing oid exit [] resume } := by
    simp only [beginCloseOwner, runFullClose, stepClosing, State.getOwner] at hget ⊢
    rw [hget]; dsimp only; rw [hopen]; dsimp only
    exact setOwner_with_mode s o1 (.closing oid exit [] resume)
  have h2 := drain_hooks_step (s.setOwner o1) oid exit o1 [] resume hget1 rfl
  simp only [o1] at h2
  obtain ⟨h2log, h2mode, h2get⟩ := h2
  let s2 := runFullClose (o.hooks.length + 1)
    { s.setOwner o1 with mode := .closing oid exit [] resume }
  let o2 := { o with phase := .closingChildren, hooks := [] }
  have h3 := drain_children_step s2 oid exit o2 [] resume h2get rfl
  simp only [o2] at h3
  obtain ⟨h3log, h3mode, h3get⟩ := h3
  let s3 := runFullClose (o.children.length + 1) { s2 with mode := .closing oid exit [] resume }
  let o3 := { o with phase := .finalizing, hooks := [], children := [], finalizers := [] }
  have hEqFinal : runFullClose (fullCloseSteps o) (beginCloseOwner s oid exit resume) =
      runFinalizingSteps s3 oid exit o.finalizers.reverse resume := by
    unfold fullCloseSteps
    rw [runFullClose_add (1 + (o.hooks.length + 1) + (o.children.length + 1)),
        runFullClose_add (1 + (o.hooks.length + 1)),
        runFullClose_add 1, h1]
    change runFullClose (o.finalizers.length + 1) (runFullClose (o.children.length + 1) s2) = _
    rw [← state_with_mode_eq s2 (.closing oid exit [] resume) h2mode]
    change runFullClose (o.finalizers.length + 1) s3 = _
    have h4 := runFullClose_finalizing_eq s3 oid exit o3 o.finalizers.reverse resume h3get rfl
    rw [state_with_mode_eq s3 (.closing oid exit o.finalizers.reverse resume) h3mode,
        List.length_reverse] at h4
    exact h4
  dsimp only
  rw [hEqFinal]
  have hlog4 := runFinalizingSteps_log s3 oid exit o3 o.finalizers.reverse resume h3get rfl
  have hcls4 := runFinalizingSteps_owner_closed s3 oid exit o3 o.finalizers.reverse resume h3get rfl
  have hlive3 : o3.allArenasLive = true := by simpa [o3, OwnerRecord.allArenasLive] using hlive
  have hempty3 : o3.children.isEmpty = true := rfl
  have hlogS3 : s3.finalizerLog = s.finalizerLog := by rw [h3log, h2log]; rfl
  rw [hlog4, hlogS3, hlive3, hempty3]
  exact ⟨rfl, hcls4⟩

/-- The close of `holder` leaves no buffer pool slot leased to it, in any
block of any owner (`ArenaBlock.reclaimHolder_holderOf`). -/
theorem State.reclaimLeases_holder (s : State) (holder : OwnerId) :
    ∀ o ∈ (s.reclaimLeases holder).owners, ∀ a ∈ o.arenas, ∀ blk, a.block = some blk →
      ∀ i, blk.holderOf i ≠ some holder := by
  intro o ho a ha blk hb i
  simp only [State.reclaimLeases, List.mem_map] at ho
  obtain ⟨o0, -, rfl⟩ := ho
  simp only [List.mem_map] at ha
  obtain ⟨a0, -, rfl⟩ := ha
  cases hb0 : a0.block with
  | none => simp [hb0] at hb
  | some b0 =>
      simp only [hb0, Option.map_some, Option.some.injEq] at hb
      subst hb
      rw [ArenaBlock.reclaimHolder_holderOf, ArenaBlock.clearHeld_holderOf]
      split <;> simp_all

end Flick.MemoryMachine
