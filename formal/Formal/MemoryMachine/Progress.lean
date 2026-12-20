import Formal.MemoryMachine.Step

/-!
# Determinism and Progress (No-Stuck) Proofs (#979)

Proves with zero `sorry` and standard Lean axioms only:
- `step_deterministic` and `multiStep_deterministic` (given a deterministic host oracle);
- `progress_validated`: every validated program in a well-formed non-terminal
  state with a total host oracle takes a `Step` (never gets stuck outside
  defined typed errors, structured defects, and explicit faults).
-/

namespace Flick.MemoryMachine

/-! ## 1. Determinism -/

theorem step_deterministic {prog : Program} {oracle : HostOracle}
    (hdet : oracle.Deterministic)
    {s s₁ s₂ : State} {r₁ r₂ : RuleName}
    (h₁ : Step prog oracle s r₁ s₁) (h₂ : Step prog oracle s r₂ s₂) :
    r₁ = r₂ ∧ s₁ = s₂ := by
  cases h₁ with
  | pure _ hp₁ =>
      cases h₂ with
      | pure _ hp₂ => rw [hp₁] at hp₂; cases hp₂; exact ⟨rfl, rfl⟩
      | host _ hh₂ _ => rw [hp₁] at hh₂; cases hh₂
  | host _ hh₁ ho₁ =>
      cases h₂ with
      | pure _ hp₂ => rw [hh₁] at hp₂; cases hp₂
      | host _ hh₂ ho₂ =>
          rw [hh₁] at hh₂; cases hh₂
          obtain ⟨hr, hw⟩ := hdet _ _ _ _ _ _ ho₁ ho₂
          subst hr; subst hw
          exact ⟨rfl, rfl⟩

theorem step_not_terminal {prog : Program} {oracle : HostOracle}
    {s s' : State} {r : RuleName} (h : Step prog oracle s r s') : ¬ s.isTerminal := by
  cases h <;> assumption

theorem multiStep_deterministic {prog : Program} {oracle : HostOracle}
    (hdet : oracle.Deterministic)
    {s s₁ s₂ : State} {rs₁ rs₂ : List RuleName}
    (h₁ : MultiStep prog oracle s rs₁ s₁) (h₂ : MultiStep prog oracle s rs₂ s₂)
    (ht₁ : s₁.isTerminal) (ht₂ : s₂.isTerminal) :
    rs₁ = rs₂ ∧ s₁ = s₂ := by
  induction h₁ generalizing rs₂ with
  | refl =>
      cases h₂ with
      | refl => exact ⟨rfl, rfl⟩
      | cons hstep _ => exact (step_not_terminal hstep ht₁).elim
  | cons hstep₁ _ ih =>
      cases h₂ with
      | refl => exact (step_not_terminal hstep₁ ht₂).elim
      | cons hstep₂ hrest₂ =>
          obtain ⟨hr, hs⟩ := step_deterministic hdet hstep₁ hstep₂
          subst hr; subst hs
          obtain ⟨hrs, hfin⟩ := ih hrest₂ ht₁
          exact ⟨congrArg _ hrs, hfin⟩

/-! ## 2. Progress (No-Stuck for Validated Programs) -/

private theorem pure_ne_stuck {r : RuleName} {s : State} : StepAction.pure r s ≠ .stuck :=
  fun h => by cases h

private theorem host_ne_stuck {r : RuleName} {req : HostReq}
    {k : HostResp → HostWorld → State} : StepAction.host r req k ≠ .stuck :=
  fun h => by cases h

private theorem faultDrop_ne_stuck {s : State} {vals : List Val} {r : RuleName} :
    faultDrop s vals r ≠ .stuck :=
  fun h => by unfold faultDrop at h; cases h

local syntax "solve_ne_stuck" : tactic
local macro_rules
  | `(tactic| solve_ne_stuck) =>
      `(tactic| (
        try dsimp only
        first
        | exact pure_ne_stuck
        | exact host_ne_stuck
        | exact faultDrop_ne_stuck
        | (split <;> solve_ne_stuck)))

private theorem takeLocals_len (f : Frame) :
    ∀ (ls : List Local) (vs : List Val) (f' : Frame),
      takeLocals f ls = some (vs, f') → vs.length = ls.length
  | [], vs, f', h => by
      simp only [takeLocals, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; rfl
  | l :: rest, vs, f', h => by
      unfold takeLocals at h
      cases h1 : f.takeLocal l with
      | none => simp [h1] at h
      | some p =>
          simp only [h1] at h
          cases h2 : takeLocals p.2 rest with
          | none => simp [h2] at h
          | some q =>
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1]
              exact congrArg (· + 1) (takeLocals_len p.2 rest q.1 q.2 h2)

private theorem pushCallFrame_some {prog : Program} {s : State} {code : CodeId}
    {args : List Val} {dest : Dest} {fn : Function}
    (hfn : prog.getFunction code = some fn) (hlen : fn.params.length = args.length) :
    ∃ s', pushCallFrame prog s code args dest = some s' := by
  unfold pushCallFrame
  rw [hfn]; dsimp only; rw [hlen]; simp

private theorem stepIntrinsic_not_stuck (prog : Program) (s : State) (f : Frame)
    (rest : List Frame) (binding : Local) (kind : IntrinsicKind) (vals : List Val) :
    stepIntrinsic prog s f rest binding kind vals ≠ .stuck := by
  cases kind <;> unfold stepIntrinsic <;>
    first | exact stepArena_not_stuck _ _ _ _ _ _ | solve_ne_stuck

private theorem stepConstruct_not_stuck (sBase : State) (f : Frame) (rest : List Frame)
    (binding : Local) (rule : RuleName) (tag : Nat) (fields dicts : List Local)
    (rep : ValueRep) (layout : Option CellLayout) :
    stepConstruct sBase f rest binding rule tag fields dicts rep layout ≠ .stuck := by
  unfold stepConstruct; solve_ne_stuck

private theorem stepProject_not_stuck (sBase : State) (f : Frame) (rest : List Frame)
    (binding : Local) (obj : Local) (field : Nat) :
    stepProject sBase f rest binding obj field ≠ .stuck := by
  unfold stepProject; solve_ne_stuck

private theorem stepField_not_stuck (sBase : State) (f : Frame) (rest : List Frame)
    (binding : Local) (obj : Local) (label : Nat) :
    stepField sBase f rest binding obj label ≠ .stuck := by
  unfold stepField; solve_ne_stuck

private theorem stepUpdate_not_stuck (sBase : State) (f : Frame) (rest : List Frame)
    (binding : Local) (obj : Local) (fields : List (Nat × Local)) :
    stepUpdate sBase f rest binding obj fields ≠ .stuck := by
  unfold stepUpdate; solve_ne_stuck

private theorem stepDropReuse_not_stuck (sBase : State) (f : Frame) (rest : List Frame)
    (binding : Local) (obj : Local) :
    stepDropReuse sBase f rest binding obj ≠ .stuck := by
  unfold stepDropReuse; solve_ne_stuck

private theorem stepReuseTagged_not_stuck (sBase : State) (f : Frame) (rest : List Frame)
    (binding : Local) (rule : RuleName) (obj : Local) (tag : Nat)
    (fields dicts : List Local) (rep : ValueRep) (layout : Option CellLayout) :
    stepReuseTagged sBase f rest binding rule obj tag fields dicts rep layout ≠ .stuck := by
  unfold stepReuseTagged; solve_ne_stuck

private theorem stepReuseRecord_not_stuck (sBase : State) (f : Frame) (rest : List Frame)
    (binding : Local) (obj : Local) (fields : List (Nat × Local)) :
    stepReuseRecord sBase f rest binding obj fields ≠ .stuck := by
  unfold stepReuseRecord; solve_ne_stuck

private theorem stepUnboxConsume_not_stuck (sBase : State) (f : Frame) (rest : List Frame)
    (binding : Local) (obj : Local) :
    stepUnboxConsume sBase f rest binding obj ≠ .stuck := by
  unfold stepUnboxConsume; solve_ne_stuck

private theorem stepHandle_not_stuck (prog : Program) (sBase : State) (f : Frame)
    (rest : List Frame) (binding : Local) (body : Local)
    (effects : List HandlerEffect) (ret errors : Option Local) :
    stepHandle prog sBase f rest binding body effects ret errors ≠ .stuck := by
  unfold stepHandle; solve_ne_stuck

private theorem stepPerform_not_stuck (prog : Program) (sBase : State) (f : Frame)
    (rest : List Frame) (binding : Local) (effect opName : Nat)
    (dicts args : List Local) :
    stepPerform prog sBase f rest binding effect opName dicts args ≠ .stuck := by
  unfold stepPerform; solve_ne_stuck

private theorem stepOp_not_stuck (prog : Program) (s : State) (f : Frame)
    (rest : List Frame) (binding : Local) (op : MemOp)
    (hvalid : ValidOp prog op) :
    stepOp prog s f rest binding op ≠ .stuck := by
  cases op with
  | call code args =>
      obtain ⟨fn, hfn, hlen⟩ := hvalid
      unfold stepOp; dsimp only
      cases ht : takeLocals f args with
      | none => exact pure_ne_stuck
      | some p =>
          rcases p with ⟨vs, f1⟩
          have hpl := takeLocals_len f args vs f1 ht
          obtain ⟨s', hs'⟩ := pushCallFrame_some (s := { s with frames := f1 :: rest })
            (dest := .bind binding) hfn (hlen.trans hpl.symm)
          dsimp only; rw [hs']; exact pure_ne_stuck
  | within owner code args =>
      obtain ⟨fn, hfn, hlen⟩ := hvalid
      unfold stepOp; dsimp only
      cases ht : takeLocals f (owner :: args) with
      | none => exact pure_ne_stuck
      | some p =>
          rcases p with ⟨vsAll, f1⟩
          have hpl := takeLocals_len f (owner :: args) vsAll f1 ht
          cases vsAll with
          | nil => cases hpl
          | cons v0 vs =>
              rw [List.length_cons, List.length_cons] at hpl
              have hvs : vs.length = args.length := Nat.succ.inj hpl
              cases v0 with
              | owner sel =>
                  obtain ⟨s', hs'⟩ := pushCallFrame_some
                    (s := { s with frames := f1 :: rest, currentOwner := sel })
                    (dest := .restoreOwner s.currentOwner binding) hfn (hlen.trans hvs.symm)
                  dsimp only; rw [hs']; exact pure_ne_stuck
              | _ => exact pure_ne_stuck
  | withOwnerEvidence owner code args =>
      obtain ⟨fn, hfn, hlen⟩ := hvalid
      unfold stepOp; dsimp only
      cases ht : takeLocals f (owner :: args) with
      | none => exact pure_ne_stuck
      | some p =>
          rcases p with ⟨vsAll, f1⟩
          have hpl := takeLocals_len f (owner :: args) vsAll f1 ht
          cases vsAll with
          | nil => cases hpl
          | cons v0 vs =>
              rw [List.length_cons, List.length_cons] at hpl
              have hvs : vs.length = args.length := Nat.succ.inj hpl
              cases v0 with
              | unit =>
                  obtain ⟨s', hs'⟩ := pushCallFrame_some
                    (s := { s with frames := f1 :: rest, currentEvidence := none })
                    (dest := .restoreEvidence s.currentEvidence binding) hfn (hlen.trans hvs.symm)
                  dsimp only; rw [hs']; exact pure_ne_stuck
              | owner oid =>
                  obtain ⟨s', hs'⟩ := pushCallFrame_some
                    (s := { s with frames := f1 :: rest, currentEvidence := some oid })
                    (dest := .restoreEvidence s.currentEvidence binding) hfn (hlen.trans hvs.symm)
                  dsimp only; rw [hs']; exact pure_ne_stuck
              | _ => exact pure_ne_stuck
  | global name =>
      obtain ⟨code, fn, hglob, hfn, hlen⟩ := hvalid
      unfold stepOp; dsimp only
      cases ({ s with frames := f :: rest } : State).getGlobal name with
      | some ov => cases ov <;> exact pure_ne_stuck
      | none =>
          rw [hglob]; dsimp only
          obtain ⟨s', hs'⟩ := pushCallFrame_some
            (s := ({ s with frames := f :: rest } : State).setGlobal name none)
            (args := []) (dest := .initGlobal name (some binding)) hfn hlen
          rw [hs']; exact pure_ne_stuck
  | loop_ id code args =>
      obtain ⟨fn, hfn, hlen⟩ := hvalid
      unfold stepOp; dsimp only
      cases ht : takeLocals f args with
      | none => exact pure_ne_stuck
      | some p =>
          rcases p with ⟨vs, f1⟩
          have hpl := takeLocals_len f args vs f1 ht
          let h' := vs.foldl (fun acc v => acc.dupVal dropFuelConst v) s.heap
          obtain ⟨s', hs'⟩ := pushCallFrame_some
            (s := { s with heap := h', frames := f1 :: rest })
            (dest := .loop_ id code vs binding) hfn (hlen.trans hpl.symm)
          dsimp only; rw [hs']; exact pure_ne_stuck
  | functionBoundary code args =>
      obtain ⟨fn, hfn, hlen⟩ := hvalid
      unfold stepOp; dsimp only
      cases ht : takeLocals f args with
      | none => exact pure_ne_stuck
      | some p =>
          rcases p with ⟨vs, f1⟩
          have hpl := takeLocals_len f args vs f1 ht
          obtain ⟨s', hs'⟩ := pushCallFrame_some
            (s := { s with frames := f1 :: rest })
            (dest := .fnBoundary binding) hfn (hlen.trans hpl.symm)
          dsimp only; rw [hs']; exact pure_ne_stuck
  | generateStrict code args =>
      obtain ⟨fn, hfn, hlen⟩ := hvalid
      unfold stepOp; dsimp only
      cases ht : takeLocals f args with
      | none => exact pure_ne_stuck
      | some p =>
          rcases p with ⟨vs, f1⟩
          have hpl := takeLocals_len f args vs f1 ht
          obtain ⟨s', hs'⟩ := pushCallFrame_some
            (s := { s with frames := f1 :: rest })
            (dest := .genStrict [] binding) hfn (hlen.trans hpl.symm)
          dsimp only; rw [hs']; exact pure_ne_stuck
  | intrinsic kind args =>
      unfold stepOp; dsimp only
      cases takeLocals f args with
      | none => exact pure_ne_stuck
      | some p => exact stepIntrinsic_not_stuck prog { s with frames := f :: rest } p.2 rest binding kind p.1
  | construct _ _ _ _ => unfold stepOp; apply stepConstruct_not_stuck
  | constructWithDicts _ _ _ _ _ => unfold stepOp; apply stepConstruct_not_stuck
  | project _ _ _ => unfold stepOp; apply stepProject_not_stuck
  | field _ _ | fieldSlot _ _ _ => unfold stepOp; apply stepField_not_stuck
  | update _ _ => unfold stepOp; apply stepUpdate_not_stuck
  | dropReuse _ => unfold stepOp; apply stepDropReuse_not_stuck
  | reuse _ _ _ _ _ => unfold stepOp; apply stepReuseTagged_not_stuck
  | reuseWithDicts _ _ _ _ _ _ => unfold stepOp; apply stepReuseTagged_not_stuck
  | reuseRecord _ _ => unfold stepOp; apply stepReuseRecord_not_stuck
  | unboxConsume _ => unfold stepOp; apply stepUnboxConsume_not_stuck
  | handle _ _ _ _ => unfold stepOp; apply stepHandle_not_stuck
  | perform _ _ _ _ => unfold stepOp; apply stepPerform_not_stuck
  | literal _ => unfold stepOp; solve_ne_stuck
  | record _ => unfold stepOp; solve_ne_stuck
  | match_ _ _ _ => unfold stepOp; solve_ne_stuck
  | closure _ _ => unfold stepOp; solve_ne_stuck
  | task _ _ => unfold stepOp; solve_ne_stuck
  | await_ _ => unfold stepOp; solve_ne_stuck
  | apply _ _ => unfold stepOp; solve_ne_stuck
  | readOwnerEvidence => unfold stepOp; solve_ne_stuck
  | binary _ _ _ => unfold stepOp; solve_ne_stuck
  | not_ _ => unfold stepOp; solve_ne_stuck
  | neg _ _ => unfold stepOp; solve_ne_stuck
  | boxAggregate _ _ => unfold stepOp; solve_ne_stuck
  | unboxBorrow _ => unfold stepOp; solve_ne_stuck
  | serviceTag _ => unfold stepOp; solve_ne_stuck
  | dictionary _ => unfold stepOp; solve_ne_stuck
  | method _ _ => unfold stepOp; solve_ne_stuck
  | structure_ _ _ => unfold stepOp; solve_ne_stuck
  | recoveryResult _ => unfold stepOp; solve_ne_stuck
  | varMake _ => unfold stepOp; solve_ne_stuck
  | varGet _ => unfold stepOp; solve_ne_stuck
  | varSet _ _ => unfold stepOp; solve_ne_stuck
  | loopExit _ _ => unfold stepOp; solve_ne_stuck
  | unwrapOption _ => unfold stepOp; solve_ne_stuck
  | generateLazy _ _ _ _ => unfold stepOp; solve_ne_stuck
  | yield_ _ => unfold stepOp; solve_ne_stuck
  | seqOpen _ => unfold stepOp; solve_ne_stuck
  | seqNext _ => unfold stepOp; solve_ne_stuck
  | label _ => unfold stepOp; solve_ne_stuck
  | foreignCall _ _ => unfold stepOp; solve_ne_stuck

private theorem stepRunning_not_stuck (prog : Program) (s : State)
    (hwf : StateWf prog s) : stepRunning prog s ≠ .stuck := by
  unfold stepRunning
  cases hfr : s.frames with
  | nil => solve_ne_stuck
  | cons frame rest =>
      have hvb : ValidBlock prog frame.block :=
        hwf.framesValid frame (by rw [hfr]; exact List.mem_cons_self ..)
      cases hblk : frame.block with
      | mk instrs exit =>
          rw [hblk] at hvb
          unfold ValidBlock at hvb
          simp only [hblk, Block.instrs, Block.exit]
          cases hins : instrs[frame.atIdx]? with
          | none =>
              dsimp only
              cases exit <;> solve_ne_stuck
          | some ins =>
              dsimp only
              cases ins with
              | dup l => solve_ne_stuck
              | drop l => solve_ne_stuck
              | let_ binding op =>
                  dsimp only
                  have hmem : Instr.let_ binding op ∈ instrs := List.mem_of_getElem? hins
                  exact stepOp_not_stuck prog s
                    { frame with block := .mk instrs exit, atIdx := frame.atIdx + 1 }
                    rest binding op (hvb.1 _ hmem)

/-- Progress theorem: any validated program in a well-formed non-terminal state
with a total host oracle ALWAYS takes a `Step` (never gets stuck outside defined
typed errors `Outcome.raised`, structured defects `DefectKind`, and explicit
faults `FaultKind`). -/
theorem progress_validated {prog : Program} {oracle : HostOracle} {s : State}
    (_hval : Validated prog) (hwf : StateWf prog s)
    (htot : oracle.Total) (hnt : ¬ s.isTerminal) :
    ∃ r s', Step prog oracle s r s' := by
  have hnotStuck : stepPure prog s ≠ .stuck := by
    unfold stepPure stepWith
    cases hm : s.mode with
    | halted out => exact (hnt ⟨out, hm⟩).elim
    | running =>
        cases hfl : s.fuel with
        | zero => exact pure_ne_stuck
        | succ f =>
            dsimp only [hm]
            have hwf' : StateWf prog { s with fuel := f, mode := .running } :=
              ⟨hwf.framesValid, (fun _ _ _ h => by cases h), hwf.currentOwnerExists⟩
            exact stepRunning_not_stuck prog { s with fuel := f, mode := .running } hwf'
    | unwinding _ | closing _ _ _ _ | discarding _ _ _ | scheduling =>
        cases hfl : s.fuel with
        | zero => exact pure_ne_stuck
        | succ f => dsimp only [hm]; exact pure_ne_stuck
  cases hsp : stepPure prog s with
  | stuck => exact (hnotStuck hsp).elim
  | pure r s' => exact ⟨r, s', .pure hnt hsp⟩
  | host r req k =>
      obtain ⟨resp, w', ho⟩ := htot s.world req
      exact ⟨r, k resp w', .host hnt hsp ho⟩

end Flick.MemoryMachine
