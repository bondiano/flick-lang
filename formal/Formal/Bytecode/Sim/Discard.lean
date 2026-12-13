import Formal.Bytecode.Sim.Unwind

/-!
# Discarding

A discard releases a segment of frames, closing scopes and handlers on the way,
then resumes: it delivers to, or unwinds through, the stack left below, which
awaits the slot the bytecode resume names.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram}

theorem discardDone_rel (htr : translate p = .ok bp) {s b : State} (ho : Outside p bp s b)
    {r r' : DiscardResume} (hr : ResumeRel p bp s.frames b.frames r r') :
    StateRel p bp (discardDone p s r).2 (discardDone bp.shell b r').2 := by
  have hb := ho.eq
  have hheap : b.heap = s.heap := by rw [hb]
  have hcore : ∀ {s' b' : State}, b'.core = s'.core → s'.continuations = s.continuations →
      b'.continuations = b.continuations → s'.fibers = s.fibers → b'.fibers = b.fibers →
      Outside p bp s' b' := fun hc hk hk' hf hf' => ho.of_eq hc hk hk' hf hf'
  cases r with
  | deliverVal x v =>
      obtain ⟨y, rfl, hs⟩ := hr
      exact deliverToFrame_rel (aw := some (x, y)) ho hs v
  | returnNone x =>
      obtain ⟨y, rfl, hs⟩ := hr
      simp only [discardDone, DiscardResume.rebind, hheap]
      refine deliverToFrame_rel (aw := some (x, y)) ?_ ?_ _
      · exact hcore (by core_tac ho) rfl rfl rfl rfl
      · exact hs
  | resumeUnwind c =>
      obtain ⟨rfl, aw, hs⟩ := hr
      exact mode_rel ho ⟨rfl, aw, hs⟩
  | invokeAbort fn args x =>
      obtain ⟨y, rfl, hs⟩ := hr
      simp only [discardDone, DiscardResume.rebind, hheap]
      refine deliverToFrame_rel (aw := some (x, y)) ?_ ?_ _
      · exact hcore (by core_tac ho) rfl rfl rfl rfl
      · exact hs
  | invokeControl fn args cid x =>
      obtain ⟨y, rfl, hs⟩ := hr
      simp only [discardDone, DiscardResume.rebind, hheap]
      have ho' : Outside p bp { s with heap := s.heap.dropVals dropFuelConst (fn :: args) }
          { b with heap := s.heap.dropVals dropFuelConst (fn :: args) } :=
        hcore (by core_tac ho) rfl rfl rfl rfl
      have hc := getCont_rel ho'.2.1 cid
      cases hgs : ({ s with heap := s.heap.dropVals dropFuelConst (fn :: args) } : State).getCont cid <;>
        cases hgb : ({ b with heap := s.heap.dropVals dropFuelConst (fn :: args) } : State).getCont cid <;>
        simp only [hgs, hgb, OptRel] at hc ⊢ <;> (try exact hc.elim)
      · exact deliverToFrame_rel (aw := some (x, y)) ho' hs _
      · rename_i st st'
        cases st <;> cases st' <;> (try exact hc.elim) <;>
          (try exact deliverToFrame_rel (aw := some (x, y)) ho' hs _)
        obtain ⟨rfl, hcap, -⟩ := hc
        refine ⟨by core_tac ho, ⟨rfl, hcap.discard, y, rfl, hs⟩, setCont_rel ho'.2.1 cid trivial,
          by simpa [State.setCont] using ho.2.2⟩
  | loopContinue id code args x =>
      obtain ⟨y, rfl, hs⟩ := hr
      simp only [discardDone, DiscardResume.rebind, hheap]
      generalize args.foldl (fun acc v => acc.dupVal dropFuelConst v) s.heap = H
      have ho' : Outside p bp { s with heap := H } { b with heap := H } :=
        hcore (by core_tac ho) rfl rfl rfl rfl
      have hp := pushCallFrame_rel htr ho' hs (d := .loop_ id code args x)
        (d' := .loop_ id code args y) ⟨rfl, rfl⟩ code args
      cases h1 : pushCallFrame p { s with heap := H } code args (.loop_ id code args x) <;>
        cases h2 : pushCallFrame bp.shell { b with heap := H } code args (.loop_ id code args y) <;>
        simp only [h1, h2, OptRel] at hp ⊢
      · exact halt_of ho' _
      · exact hp

theorem ResumeRel.with_state {fr fr' : List Frame} {r r' : DiscardResume}
    (h : ResumeRel p bp fr fr' r r') : ResumeRel p bp fr fr' r r' := h

@[simp] theorem State.leaveAct_frames (s : State) (act : ActId) :
    (s.leaveAct act).frames = s.frames := by
  unfold State.leaveAct; split <;> rfl

theorem discardFrame_rel {s b : State} (ho : Outside p bp s b) {rest rest' : List Frame}
    (hrest : DiscardRel p bp rest rest') {r r' : DiscardResume}
    (hr : ResumeRel p bp s.frames b.frames r r') {d d' : Dest} {aw : Option (Local × Nat)}
    (hd : DestRel d d' aw) (e : ExitPath) :
    StateRel p bp (discardFrame s rest e r d).2 (discardFrame b rest' e r' d').2 := by
  have hb := ho.eq
  have hheap : b.heap = s.heap := by rw [hb]
  have hcore : ∀ {s' b' : State}, b'.core = s'.core → s'.continuations = s.continuations →
      b'.continuations = b.continuations → s'.fibers = s.fibers → b'.fibers = b.fibers →
      Outside p bp s' b' := fun hc hk hk' hf hf' => ho.of_eq hc hk hk' hf hf'
  have hplain : StateRel p bp { s with mode := .discarding rest e r }
      { b with mode := .discarding rest' e r' } := mode_rel ho ⟨rfl, hrest, hr⟩
  cases d with
  | closeScope oid prev x =>
      obtain ⟨-, rfl⟩ := hd
      simp only [discardFrame, Dest.rebind, beginCloseOwner]
      exact ⟨by core_tac ho, ⟨rfl, rfl, rfl, rfl, rfl, hrest, hr⟩, ho.2.1, ho.2.2⟩
  | layerRun oid prev x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [discardFrame, Dest.rebind, beginCloseOwner]
      exact ⟨by core_tac ho, ⟨rfl, rfl, rfl, rfl, rfl, hrest, hr⟩, ho.2.1, ho.2.2⟩
  | handle act x =>
      have hleave : Outside p bp (s.leaveAct act) (b.leaveAct act) := by
        have hact : b.getAct act = s.getAct act := by rw [hb]; rfl
        unfold State.leaveAct
        rw [hact]
        cases s.getAct act with
        | none => exact ho
        | some a => exact hcore (by core_tac ho) rfl rfl rfl rfl
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [discardFrame, Dest.rebind]
      exact mode_rel hleave ⟨rfl, hrest, by simpa [State.leaveAct_frames] using hr⟩
  | loop_ id code args x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [discardFrame, Dest.rebind, hheap]
      exact mode_rel (hcore (s' := { s with heap := s.heap.dropVals dropFuelConst args })
          (b' := { b with heap := s.heap.dropVals dropFuelConst args }) (by core_tac ho)
          rfl rfl rfl rfl) ⟨rfl, hrest, hr⟩
  | discontinue cid x =>
      have hc := getCont_rel ho.2.1 cid
      have hfin : ∀ {xs xs' : List Frame}, DiscardRel p bp xs xs' →
          StateRel p bp { s.setCont cid .discontinued with mode := .discarding (xs ++ rest) e r }
            { b.setCont cid .discontinued with mode := .discarding (xs' ++ rest') e r' } :=
        fun hx => ⟨by core_tac ho, ⟨rfl, hx.append hrest, hr⟩, setCont_rel ho.2.1 cid trivial,
          by simpa [State.setCont] using ho.2.2⟩
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [discardFrame, Dest.rebind]
      all_goals
        cases hgs : s.getCont cid with
        | none =>
            cases hgb : b.getCont cid with
            | none =>
                simp only
                exact hfin .nil
            | some => simp [hgs, hgb, OptRel] at hc
        | some st =>
            cases hgb : b.getCont cid with
            | none => simp [hgs, hgb, OptRel] at hc
            | some st' =>
                simp only [hgs, hgb, OptRel] at hc ⊢
                cases st <;> cases st' <;> simp only [ContRel] at hc <;>
                  first | exact hfin .nil | exact hfin hc.2.1.discard
  | top | bind _ | bindMulti _ | initGlobal _ _ | catch_ _ _ | catchDefect _ _ | captureExit _
  | restoreOwner _ _ | restoreEvidence _ _ | fnBoundary _ | genStrict _ _ | modifyCell _ _
  | lazyComplete _ _ =>
      obtain ⟨-, rfl⟩ := hd
      cases aw <;> exact hplain

theorem stepDiscarding_rel (htr : translate p = .ok bp) {s b : State} (ho : Outside p bp s b)
    {ds ds' : List Frame} (hds : DiscardRel p bp ds ds') {r r' : DiscardResume}
    (hr : ResumeRel p bp s.frames b.frames r r') (e : ExitPath) :
    StateRel p bp (stepDiscarding p s ds e r).2 (stepDiscarding bp.shell b ds' e r').2 := by
  cases hds with
  | nil => exact discardDone_rel htr ho hr
  | @cons f g rest rest' hfg hrest =>
      obtain ⟨⟨aw, hframe⟩, aw', hd⟩ := hfg
      exact discardFrame_rel (releaseFrameResources_outside ho hframe) hrest hr hd e

end Flick.Bytecode
