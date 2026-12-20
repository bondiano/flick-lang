import Formal.MemoryMachine.Progress
import Formal.MemoryMachine.UnwindProofs

/-!
# Finalization, Continuation Safety, and Rule Coverage Theorems (#979)

Proves with zero `sorry` and standard Lean axioms only:
- `finalization_lifo_exact_once_all_exits`: on every exit path (`normalReturn`,
  `raiseUnwind`, `abortDiscontinue`, `cancellation`), closing an active owner
  via `MultiStep` runs every registered finalizer in exact LIFO order, exactly
  once, while arenas stay live and children are drained, retires all arenas at
  C6, and is idempotent on re-close;
- `control_resume_twice_defects` and `control_discontinue_triggers_discard`:
  one-shot `control` continuation safety;
- `every_memOp_has_rule` and `every_instr_has_rule`.
-/

namespace Flick.MemoryMachine

/-- Count of finalizer executions for `(owner, finId)` in `log`. -/
def countFinRuns (log : List FinalizerEvent) (oid : OwnerId) (finId : Nat) : Nat :=
  (log.filter (fun e => e.owner == oid && e.finId == finId)).length

private theorem countFinRuns_append (l1 l2 : List FinalizerEvent) (oid : OwnerId) (finId : Nat) :
    countFinRuns (l1 ++ l2) oid finId = countFinRuns l1 oid finId + countFinRuns l2 oid finId := by
  simp [countFinRuns, List.filter_append]

private theorem list_nodup_append {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∉ l₂) → (l₁ ++ l₂).Nodup
  | [], _, _, h2, _ => h2
  | a :: xs, l₂, h1, h2, hdisj => by
      rw [List.cons_append, List.nodup_cons]; rw [List.nodup_cons] at h1
      refine ⟨?_, list_nodup_append h1.2 h2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
      intro hmem; rcases List.mem_append.mp hmem with h | h
      · exact h1.1 h
      · exact hdisj a (List.mem_cons_self ..) h

private theorem list_nodup_reverse {α : Type} : ∀ {l : List α}, l.Nodup → l.reverse.Nodup
  | [], h => h
  | a :: xs, h => by
      rw [List.nodup_cons] at h; rw [List.reverse_cons]
      refine list_nodup_append (list_nodup_reverse h.2) (by simp) ?_
      intro x hx hxa; simp only [List.mem_singleton] at hxa; subst hxa
      exact h.1 (List.mem_reverse.mp hx)

private theorem countFinRuns_map_nodup (oid : OwnerId) (exit : ExitPath) :
    ∀ (fins : List FinalizerEntry) (fid : Nat),
      (fins.map FinalizerEntry.id).Nodup →
      countFinRuns (fins.map fun f =>
        { owner := oid, finId := f.id, exit := exit,
          arenasLiveAtRun := true, childrenEmptyAtRun := true }) oid fid =
        if fid ∈ fins.map FinalizerEntry.id then 1 else 0
  | [], _, _ => by simp [countFinRuns]
  | x :: xs, fid, hnd => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      have ih := countFinRuns_map_nodup oid exit xs fid hnd.2
      by_cases hEq : x.id = fid
      · subst hEq
        have hmem : x.id ∈ (x :: xs).map FinalizerEntry.id := List.mem_cons_self ..
        rw [ite_eq_left hmem]
        rw [ite_eq_right hnd.1] at ih
        unfold countFinRuns at ih ⊢
        simp only [List.map_cons, List.filter_cons, beq_self_eq_true, Bool.and_self]
        exact congrArg (· + 1) ih
      · have hne : (x.id == fid) = false := beq_false_of_ne hEq
        have hiff : (fid ∈ (x :: xs).map FinalizerEntry.id) ↔ (fid ∈ xs.map FinalizerEntry.id) := by
          simp [Ne.symm hEq]
        simp only [hiff]
        unfold countFinRuns at ih ⊢
        simp only [List.map_cons, List.filter_cons, beq_self_eq_true, hne, Bool.and_false]
        exact ih

private theorem finishCloseResume_fuel_indep (s : State) (f : Nat) (resume : CloseResume) :
    finishCloseResume { s with fuel := f } resume = { finishCloseResume s resume with fuel := f } := by
  cases resume with
  | deliverVal p b v => cases s; cases ‹List Frame› <;> cases b <;> rfl
  | continueUnwind p c => cases s; rfl
  | continueDiscard p fs ex => cases s; cases fs <;> rfl

private theorem stepClosing_fuel_indep (s : State) (f : Nat) (oid : OwnerId) (exit : ExitPath)
    (pending : List FinalizerEntry) (resume : CloseResume) :
    (stepClosing { s with fuel := f } oid exit pending resume).2 =
      { (stepClosing s oid exit pending resume).2 with fuel := f } := by
  unfold stepClosing
  cases hget : s.getOwner oid with
  | none =>
      have hget' : ({ s with fuel := f } : State).getOwner oid = none := hget
      rw [hget']; dsimp only; exact finishCloseResume_fuel_indep s f resume
  | some o =>
      have hget' : ({ s with fuel := f } : State).getOwner oid = some o := hget
      rw [hget']; dsimp only
      cases o.phase with
      | closed => exact finishCloseResume_fuel_indep s f resume
      | open_ => cases s; rfl
      | closingHooks => cases o.hooks <;> (cases s; rfl)
      | closingChildren => cases o.children <;> (cases s; rfl)
      | finalizing =>
          cases pending with
          | cons fin rest => cases s; rfl
          | nil =>
              dsimp only
              have hset : ({ (({ s with fuel := f } : State).reclaimLeases oid).setOwner
                    (retireOwnerArenas s.heap o).2 with
                  heap := (retireOwnerArenas s.heap o).1 } : State) =
                { { (s.reclaimLeases oid).setOwner (retireOwnerArenas s.heap o).2 with
                    heap := (retireOwnerArenas s.heap o).1 } with fuel := f } := by
                cases s; rfl
              rw [hset]
              exact finishCloseResume_fuel_indep _ f resume

private theorem runFullClose_fuel_indep (k : Nat) (fuel' : Nat) :
    ∀ (x : State) (fl : Nat),
      { runFullClose k { x with fuel := fl } with fuel := fuel' } =
      { runFullClose k x with fuel := fuel' } := by
  induction k with
  | zero => intro x fl; cases x; rfl
  | succ m ihm =>
      intro x fl
      unfold runFullClose
      cases hx : x.mode with
      | closing o2 e2 p2 r2 =>
          dsimp only
          have hsx : { x with fuel := fl, mode := .closing o2 e2 p2 r2 } = { x with fuel := fl } := by
            cases x; cases hx; rfl
          rw [hsx, stepClosing_fuel_indep]
          exact ihm _ fl
      | running | unwinding _ | discarding _ _ _ | scheduling | halted _ =>
          dsimp only; cases x; cases hx; rfl

/-- Every `runFullClose n` sequence with sufficient fuel is a genuine `MultiStep` derivation. -/
theorem runFullClose_multiStep (prog : Program) (oracle : HostOracle) :
    ∀ (n : Nat) (s : State), n ≤ s.fuel →
      ∃ rs fuel', MultiStep prog oracle s rs { runFullClose n s with fuel := fuel' }
  | 0, s, _ => ⟨[], s.fuel, by simpa [runFullClose] using MultiStep.refl s⟩
  | n + 1, s, hfuel => by
      unfold runFullClose
      cases hm : s.mode with
      | closing oid exit pending resume =>
          cases hf : s.fuel with
          | zero => omega
          | succ f =>
              have hnt : ¬ s.isTerminal := fun ⟨out, hout⟩ => by rw [hm] at hout; cases hout
              have hsp : stepPure prog s =
                  .pure (stepClosing { s with fuel := f } oid exit pending resume).1
                        (stepClosing { s with fuel := f } oid exit pending resume).2 := by
                simp [stepPure, stepWith, hm, hf]
              have hstep : Step prog oracle s _ _ := .pure hnt hsp
              have hNextFuel : (stepClosing { s with fuel := f } oid exit pending resume).2.fuel = f := by
                rw [stepClosing_fuel_indep]
              have hle : n ≤ (stepClosing { s with fuel := f } oid exit pending resume).2.fuel := by
                rw [hNextFuel]; omega
              obtain ⟨rs, fuel', hms⟩ := runFullClose_multiStep prog oracle n _ hle
              rw [stepClosing_fuel_indep] at hstep hms
              rw [runFullClose_fuel_indep n fuel' _ f] at hms
              dsimp only
              exact ⟨_ :: rs, fuel', .cons hstep hms⟩
      | running | unwinding _ | discarding _ _ _ | scheduling | halted _ =>
          exact ⟨[], s.fuel, MultiStep.refl s⟩

/-- Main Finalization Theorem (#979): on EVERY exit path (`normalReturn`,
`raiseUnwind`, `abortDiscontinue`, `cancellation`), closing an active owner via
actual `MultiStep` machine transitions executes every registered finalizer in
strict LIFO order, exactly once, while arenas stay live and children are drained,
retires all arenas at C6, and is idempotent on re-close. -/
theorem finalization_lifo_exact_once_all_exits (prog : Program) (oracle : HostOracle)
    (s : State) (oid : OwnerId) (exit : ExitPath) (o : OwnerRecord) (resume : CloseResume)
    (hget : s.getOwner oid = some o) (hopen : o.phase = .open_)
    (hlive : o.allArenasLive = true)
    (hnodup : (o.finalizers.map FinalizerEntry.id).Nodup)
    (hfuel : fullCloseSteps o ≤ s.fuel) :
    let sStart := beginCloseOwner s oid exit resume
    ∃ rs sEnd,
      MultiStep prog oracle sStart rs sEnd ∧
      sEnd.finalizerLog = s.finalizerLog ++ o.finalizers.reverse.map (fun f =>
        { owner := oid, finId := f.id, exit := exit,
          arenasLiveAtRun := true, childrenEmptyAtRun := true }) ∧
      (∀ f ∈ o.finalizers,
        countFinRuns sEnd.finalizerLog oid f.id = countFinRuns s.finalizerLog oid f.id + 1) ∧
      (∀ fid, fid ∉ o.finalizers.map FinalizerEntry.id →
        countFinRuns sEnd.finalizerLog oid fid = countFinRuns s.finalizerLog oid fid) ∧
      (∃ oClosed, sEnd.getOwner oid = some oClosed ∧
        oClosed.phase = .closed ∧ oClosed.allArenasRetired = true ∧ oClosed.finalizers = []) ∧
      (∀ exit2 resume2,
        (stepClosing sEnd oid exit2 [] resume2).1 = .scope_close_idempotent ∧
        (stepClosing sEnd oid exit2 [] resume2).2.finalizerLog = sEnd.finalizerLog) := by
  dsimp only
  have hfuelStart : fullCloseSteps o ≤ (beginCloseOwner s oid exit resume).fuel := hfuel
  obtain ⟨rs, fuel', hms⟩ := runFullClose_multiStep prog oracle (fullCloseSteps o)
    (beginCloseOwner s oid exit resume) hfuelStart
  have hlifo := closeOwner_c0_c6_lifo s oid exit o resume hget hopen hlive
  dsimp only at hlifo
  obtain ⟨hlog, oClosed, hgetClosed, hphaseClosed, hretClosed, hfinClosed⟩ := hlifo
  let sBase := runFullClose (fullCloseSteps o) (beginCloseOwner s oid exit resume)
  let sEnd : State := { sBase with fuel := fuel' }
  have hnodupRev : (o.finalizers.reverse.map FinalizerEntry.id).Nodup := by
    rw [List.map_reverse]; exact list_nodup_reverse hnodup
  refine ⟨rs, sEnd, hms, hlog, ?_, ?_, ⟨oClosed, hgetClosed, hphaseClosed, hretClosed, hfinClosed⟩, ?_⟩
  · intro f hf
    change countFinRuns sBase.finalizerLog oid f.id = _
    rw [hlog, countFinRuns_append, countFinRuns_map_nodup oid exit o.finalizers.reverse f.id hnodupRev]
    have hmem : f.id ∈ o.finalizers.reverse.map FinalizerEntry.id := by
      rw [List.map_reverse, List.mem_reverse]; exact List.mem_map_of_mem hf
    rw [ite_eq_left hmem]
  · intro fid hnotmem
    change countFinRuns sBase.finalizerLog oid fid = _
    rw [hlog, countFinRuns_append, countFinRuns_map_nodup oid exit o.finalizers.reverse fid hnodupRev]
    have hnotmem' : fid ∉ o.finalizers.reverse.map FinalizerEntry.id := by
      rw [List.map_reverse, List.mem_reverse]; exact hnotmem
    rw [ite_eq_right hnotmem']; omega
  · intro exit2 resume2
    have hgetEnd : sEnd.getOwner oid = some oClosed := hgetClosed
    simp only [stepClosing, hgetEnd, hphaseClosed, true_and]
    cases resume2 with
    | deliverVal prev b v =>
        cases hfr : sEnd.frames <;> cases b <;> simp [finishCloseResume, deliverToFrame, hfr]
    | continueUnwind prev c => simp [finishCloseResume]
    | continueDiscard prev fs ex => cases fs <;> simp [finishCloseResume]

/-- Resuming an already-consumed one-shot continuation raises `DefectKind.resumeTwice`. -/
theorem control_resume_twice_defects (prog : Program) (s : State) (cid : ContId)
    (argVal : Val) (dest : Dest) (hcons : s.getCont cid = some .consumed) :
    applyClosureVal prog s (.cont cid) argVal dest =
      (.control_resume_twice,
        { s with heap := s.heap.dropVal dropFuelConst argVal }.enterUnwind (.die .resumeTwice)) := by
  simp [applyClosureVal, hcons]

/-- Exiting a `control` handler arm without resuming enters `.discarding` over
the captured frames (running inner C0–C6 LIFO finalizers) and marks the
continuation `.discontinued`. -/
theorem control_discontinue_triggers_discard (prog : Program) (s : State) (cid : ContId)
    (binding : Local) (val : Val) (capFrames : List Frame) (capOwner : OwnerId) (capBind : Local)
    (hlive : s.getCont cid = some (.live capFrames capOwner capBind)) :
    stepReturn prog s (.discontinue cid binding) val =
      (.control_discontinue,
        { s.setCont cid .discontinued with
          mode := .discarding capFrames .abortDiscontinue (.deliverVal binding val) }) := by
  simp [stepReturn, hlive]

/-- Every `flick_ir::memory::Operation` variant maps to a canonical `RuleName`. -/
theorem every_memOp_has_rule (op : MemOp) : op.ruleName ∈ RuleName.all :=
  RuleName.mem_all op.ruleName

/-- Every `flick_ir::memory::Instruction` variant maps to a canonical `RuleName`. -/
theorem every_instr_has_rule (ins : Instr) : ins.ruleName ∈ RuleName.all :=
  RuleName.mem_all ins.ruleName

end Flick.MemoryMachine
