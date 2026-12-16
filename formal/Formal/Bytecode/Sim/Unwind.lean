import Formal.Bytecode.Sim.Return

/-!
# Unwinding

Unwinding pops the top frame and acts on its destination; related frames
release the same values and have related destinations, so both machines catch,
deliver, close or keep unwinding alike.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram}

theorem mode_rel {s b : State} (ho : Outside p bp s b) {m m' : Mode}
    (hm : ModeRel p bp s.frames b.frames m m') :
    StateRel p bp { s with mode := m } { b with mode := m' } :=
  ⟨by simpa [State.core] using ho.1, hm, ho.2.1, ho.2.2⟩

theorem StackRel.evidence {aw : Option (Local × Nat)} :
    ∀ {fs gs : List Frame}, StackRel p bp aw fs gs →
      gs.head?.bind Frame.evidence = fs.head?.bind Frame.evidence
  | [], [], _ => rfl
  | f :: _, g :: _, h => by
      obtain ⟨⟨T, ⟨_, _, he, _⟩, _⟩, _⟩ := h
      simp [he]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem unwindInto_rel (htr : translate p = .ok bp) {s b : State} (ho : Outside p bp s b)
    {aw : Option (Local × Nat)} (hs : StackRel p bp aw s.frames b.frames) {d d' : Dest}
    (hd : DestRel d d' aw) (c : Cause) :
    StateRel p bp (unwindInto p s c d).2 (unwindInto bp.shell b c d').2 := by
  have hb := ho.eq
  have hheap : b.heap = s.heap := by rw [hb]
  have hcore : ∀ {s' b' : State}, b'.core = s'.core → s'.continuations = s.continuations →
      b'.continuations = b.continuations → s'.fibers = s.fibers → b'.fibers = b.fibers →
      Outside p bp s' b' := fun hc hk hk' hf hf' => ho.of_eq hc hk hk' hf hf'
  have hunw : ∀ {h : Heap}, StateRel p bp { s with heap := h, mode := .unwinding c }
      { b with heap := h, mode := .unwinding c } := fun {h} =>
    mode_rel (hcore (s' := { s with heap := h }) (b' := { b with heap := h }) (by core_tac ho)
      rfl rfl rfl rfl) ⟨rfl, aw, hs⟩
  have hunw' : StateRel p bp (s.enterUnwind c) (b.enterUnwind c) := mode_rel ho ⟨rfl, aw, hs⟩
  cases d with
  | catch_ h x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [unwindInto, Dest.rebind]
      cases c with
      | fail payload =>
          cases h with
          | obj cid =>
              rw [hheap]
              cases hget : s.heap.get cid with
              | none => simp only [hget]; exact hunw'
              | some e =>
                  obtain ⟨rc, obj⟩ := e
                  cases obj with
                  | closure code caps =>
                      simp only [hget]
                      have hg := translate_getFunction htr code
                      rw [shell_getFunction]
                      revert hg
                      cases hfn : p.getFunction code <;> cases hbf : bp.getFunction code <;>
                        intro hg <;> simp only [Option.map] <;> (try exact hg.elim)
                      · exact hunw'
                      · rename_i fn bf
                        obtain ⟨site, site', hok⟩ := hg
                        obtain ⟨_, hn, -⟩ := transFunction_ok hok
                        simp only [List.length_range, hn]
                        by_cases h2 : fn.params.length = 2
                        · have hlen : fn.params.length = [Val.obj cid, payload].length := by simp [h2]
                          simp only [h2, beq_self_eq_true, ite_true]
                          refine ⟨by core_tac ho, ?_, ho.2.1, ho.2.2⟩
                          refine ⟨?_, some (x, y), ⟨rfl, rfl⟩, hs⟩
                          rw [hb]
                          have := enterFrame_rel hbf hok hlen (.bind x) (.bind y) s.currentEvidence
                          rw [hn, h2] at this
                          exact this
                        · have hne : (fn.params.length == 2) = false := by simp [h2]
                          simp only [hne]
                          exact hunw'
                  | _ => simp only [hget]; exact hunw'
          | _ => exact deliverToFrame_rel (aw := some (x, y)) ho hs payload
      | _ => simp only [hheap]; exact hunw
  | catchDefect h x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [unwindInto, Dest.rebind, hheap]
      cases c with
      | die _ =>
          refine deliverToFrame_rel (aw := some (x, y)) ?_ ?_ _
          · exact hcore (by core_tac ho) rfl rfl rfl rfl
          · exact hs
      | _ => simp only; exact hunw
  | captureExit x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [unwindInto, Dest.rebind, hheap]
      refine deliverToFrame_rel (aw := some (x, y)) ?_ ?_ _
      · exact hcore (by core_tac ho) rfl rfl rfl rfl
      · exact hs
  | handle act x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [unwindInto, Dest.rebind]
      have hact : b.getAct act = s.getAct act := by rw [hb]; rfl
      rw [hact]
      cases hga : s.getAct act with
      | none => simp only; exact hunw'
      | some a =>
          simp only
          have ho' : Outside p bp { s.removeAct act with currentOwner := a.owner }
              { b.removeAct act with currentOwner := a.owner } :=
            hcore (by core_tac ho) rfl rfl rfl rfl
          cases a.errFn with
          | none => exact mode_rel ho' ⟨rfl, some (x, y), hs⟩
          | some errFn =>
              cases c with
              | fail payload =>
                  simp only
                  refine deliverToFrame_rel (aw := some (x, y)) ?_ ?_ _
                  · exact hcore (by core_tac ho) rfl rfl rfl rfl
                  · exact hs
              | _ => exact mode_rel ho' ⟨rfl, some (x, y), hs⟩
  | discontinue cid x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [unwindInto, Dest.rebind]
      have hc := getCont_rel ho.2.1 cid
      cases hgs : s.getCont cid <;> cases hgb : b.getCont cid <;>
        simp only [hgs, hgb, OptRel] at hc ⊢ <;> (try exact hc.elim)
      · exact hunw'
      · rename_i st st'
        cases st <;> cases st' <;> (try exact hc.elim) <;> (try exact hunw')
        obtain ⟨rfl, hcap, -⟩ := hc
        refine ⟨by core_tac ho, ⟨rfl, hcap.discard, rfl, some (x, y), hs⟩,
          setCont_rel ho.2.1 cid trivial, by simpa [State.setCont] using ho.2.2⟩
  | closeScope oid prev bnd =>
      obtain ⟨-, rfl⟩ := hd
      simp only [unwindInto, Dest.rebind, beginCloseOwner]
      cases aw <;> exact ⟨by core_tac ho, ⟨rfl, rfl, rfl, rfl, rfl, _, hs⟩, ho.2.1, ho.2.2⟩
  | layerRun oid prev x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [unwindInto, Dest.rebind, beginCloseOwner]
      exact ⟨by core_tac ho, ⟨rfl, rfl, rfl, rfl, rfl, _, hs⟩, ho.2.1, ho.2.2⟩
  | restoreOwner prev x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [unwindInto, Dest.rebind]
      exact mode_rel (hcore (s' := { s with currentOwner := prev })
        (b' := { b with currentOwner := prev }) (by core_tac ho) rfl rfl rfl rfl) ⟨rfl, _, hs⟩
  | restoreEvidence prev x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [unwindInto, Dest.rebind]
      exact mode_rel (hcore (s' := { s with currentEvidence := prev })
        (b' := { b with currentEvidence := prev }) (by core_tac ho) rfl rfl rfl rfl) ⟨rfl, _, hs⟩
  | initGlobal name bnd =>
      obtain ⟨-, rfl⟩ := hd
      simp only [unwindInto, Dest.rebind]
      cases aw <;>
        exact mode_rel (hcore (s' := s.setGlobal name none) (b' := b.setGlobal name none)
          (by core_tac ho) rfl rfl rfl rfl) ⟨rfl, _, hs⟩
  | lazyComplete lid x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [unwindInto, Dest.rebind]
      exact mode_rel (hcore (s' := s.setLazy ⟨lid, .doneFail c⟩)
        (b' := b.setLazy ⟨lid, .doneFail c⟩) (by core_tac ho) rfl rfl rfl rfl) ⟨rfl, _, hs⟩
  | loop_ id code args x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [unwindInto, Dest.rebind, hheap]
      exact hunw
  | genStrict items x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [unwindInto, Dest.rebind, hheap]
      exact hunw
  | top =>
      obtain ⟨-, rfl⟩ := hd
      exact hunw'
  | bind x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      exact hunw'
  | bindMulti _ =>
      obtain ⟨-, rfl⟩ := hd
      exact hunw'
  | fnBoundary x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      exact hunw'
  | modifyCell cid x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      exact hunw'

theorem stepUnwinding_rel (htr : translate p = .ok bp) {s b : State} (ho : Outside p bp s b)
    {aw : Option (Local × Nat)} (hs : StackRel p bp aw s.frames b.frames) (c : Cause) :
    StateRel p bp (stepUnwinding p s c).2 (stepUnwinding bp.shell b c).2 := by
  unfold stepUnwinding
  cases hfs : s.frames with
  | nil =>
      cases hgs : b.frames with
      | nil => exact halt_of ho _
      | cons => rw [hfs, hgs] at hs; exact hs.elim
  | cons f rest =>
      cases hgs : b.frames with
      | nil => rw [hfs, hgs] at hs; exact hs.elim
      | cons g grest =>
          rw [hfs, hgs] at hs
          obtain ⟨hfg, aw', hd, hrest⟩ := hs
          simp only
          rw [hrest.evidence]
          refine unwindInto_rel htr ?_ hrest hd c
          have hb := ho.eq
          have hro := releaseFrameResources_outside (s := { s with frames := rest })
            (b := { b with frames := grest })
            ⟨by rw [hb]; simp [State.core], ho.2.1, ho.2.2⟩ hfg
          refine ⟨?_, hro.2.1, hro.2.2⟩
          exact congrArg (fun z : State => { z with currentEvidence := rest.head?.bind Frame.evidence })
            hro.1

end Flick.Bytecode
