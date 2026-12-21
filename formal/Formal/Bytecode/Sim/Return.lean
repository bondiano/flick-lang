import Formal.Bytecode.Sim.Apply

/-!
# Returning through a destination

`stepReturn` delivers a returned value according to the popped frame's
destination. Related destinations differ only in their binding, which the
related stack below awaits, so both machines deliver alike.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram}

theorem destRel_some {d d' : Dest} {aw : Option (Local × Nat)} {x : Local}
    (h : DestRel d d' aw) (hx : d.binding = some x) :
    ∃ y, aw = some (x, y) ∧ d' = d.rebind (some y) := by
  obtain ⟨hb, rfl⟩ := h
  rw [hx] at hb
  cases aw with
  | none => simp at hb
  | some xy => obtain ⟨x', y⟩ := xy; simp at hb; subst hb; exact ⟨y, rfl, rfl⟩

/-- `Outside` survives the same update of fields other than frames, mode,
continuations and fibers. -/
theorem Outside.of_eq {s b s' b' : State} (ho : Outside p bp s b)
    (hc : b'.core = s'.core) (hk : s'.continuations = s.continuations)
    (hk' : b'.continuations = b.continuations) (hf : s'.fibers = s.fibers)
    (hf' : b'.fibers = b.fibers) : Outside p bp s' b' :=
  ⟨hc, by rw [hk, hk']; exact ho.2.1, by rw [hf, hf']; exact ho.2.2⟩

macro "core_tac" ho:term : tactic =>
  `(tactic| (rw [($ho).eq]; simp [State.core, State.setGlobal, State.setCell, State.setLazy,
      State.removeAct, State.setOwner, State.setVar, State.setIter, State.setCont,
      State.reclaimLeases]))

theorem halt_of {s b : State} (ho : Outside p bp s b) (o : Outcome) :
    StateRel p bp (s.halt o) (b.halt o) :=
  StateRel.halted (by simpa [State.halt, State.core] using ho.1) ho.2.1 ho.2.2 o

theorem stepReturn_rel (htr : translate p = .ok bp) {s b : State} (ho : Outside p bp s b)
    {aw : Option (Local × Nat)} (hs : StackRel p bp aw s.frames b.frames) {d d' : Dest}
    (hd : DestRel d d' aw) (val : Val) :
    StateRel p bp (stepReturn p s d val).2 (stepReturn bp.shell b d' val).2 := by
  have hb := ho.eq
  have hheap : b.heap = s.heap := by rw [hb]
  have hcore : ∀ {s' b' : State}, b'.core = s'.core → s'.continuations = s.continuations →
      b'.continuations = b.continuations → s'.fibers = s.fibers → b'.fibers = b.fibers →
      Outside p bp s' b' := fun hc hk hk' hf hf' => ho.of_eq hc hk hk' hf hf'
  cases d with
  | top =>
      obtain ⟨-, rfl⟩ := hd
      exact StateRel.halted ho.1 ho.2.1 ho.2.2 _
  | bind x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      exact deliverToFrame_rel ho hs val
  | bindMulti _ =>
      obtain ⟨-, rfl⟩ := hd
      simp only [stepReturn, Dest.rebind, hheap]
      refine halt_of ?_ _
      exact hcore (by core_tac ho) rfl rfl rfl rfl
  | initGlobal name bnd =>
      obtain ⟨hbind, rfl⟩ := hd
      simp only [Dest.binding] at hbind; subst hbind
      have := deliverToFrame_rel (aw := aw)
        (hcore (s' := { s.setGlobal name (some val) with
            heap := (s.setGlobal name (some val)).heap.dupVal dropFuelConst val })
          (b' := { b.setGlobal name (some val) with
            heap := (b.setGlobal name (some val)).heap.dupVal dropFuelConst val })
          (by core_tac ho) rfl rfl rfl rfl) (by simpa [State.setGlobal] using hs) val
      cases aw <;> exact this
  | handle act x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [stepReturn, Dest.rebind]
      have hact : b.getAct act = s.getAct act := by rw [hb]; rfl
      rw [hact]
      cases hga : s.getAct act with
      | none => simp only; exact deliverToFrame_rel ho hs val
      | some a =>
          simp only
          have ho' : Outside p bp { s.removeAct act with currentOwner := a.owner }
              { b.removeAct act with currentOwner := a.owner } :=
            hcore (by core_tac ho) rfl rfl rfl rfl
          have hs' : StackRel p bp (some (x, y)) { s.removeAct act with currentOwner := a.owner }.frames
              { b.removeAct act with currentOwner := a.owner }.frames := hs
          cases hr : a.retFn with
          | none => simp only; exact deliverToFrame_rel ho' hs' val
          | some retFn =>
              simp only
              exact applyClosureVal_rel htr ho' hs' (d := .bind x) (d' := .bind y) ⟨rfl, rfl⟩ retFn val
  | discontinue cid x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [stepReturn, Dest.rebind]
      have hc := getCont_rel ho.2.1 cid
      cases hgs : s.getCont cid <;> cases hgb : b.getCont cid <;>
        simp only [hgs, hgb, OptRel] at hc ⊢ <;> (try exact hc.elim)
      · exact deliverToFrame_rel ho hs val
      · rename_i st st'
        cases st <;> cases st' <;> (try exact hc.elim) <;>
          (try exact deliverToFrame_rel ho hs val)
        obtain ⟨rfl, hcap, -⟩ := hc
        refine ⟨by core_tac ho, ⟨rfl, hcap.discard, y, rfl, hs⟩,
          setCont_rel ho.2.1 cid trivial, by simpa [State.setCont] using ho.2.2⟩
  | catch_ h x | catchDefect h x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [stepReturn, Dest.rebind, hheap]
      refine deliverToFrame_rel (aw := some (x, y)) ?_ ?_ val
      · exact hcore (by core_tac ho) rfl rfl rfl rfl
      · exact hs
  | captureExit x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [stepReturn, Dest.rebind, hheap]
      refine deliverToFrame_rel (aw := some (x, y)) ?_ ?_ _
      · exact hcore (by core_tac ho) rfl rfl rfl rfl
      · exact hs
  | closeScope oid prev bnd =>
      obtain ⟨hbind, rfl⟩ := hd
      simp only [Dest.binding] at hbind; subst hbind
      simp only [stepReturn, beginCloseOwner, Dest.rebind]
      cases aw <;>
        exact ⟨by core_tac ho, ⟨rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, hs⟩, ho.2.1, ho.2.2⟩
  | layerRun oid prev x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [stepReturn, beginCloseOwner, Dest.rebind]
      exact ⟨by core_tac ho, ⟨rfl, rfl, rfl, rfl, rfl, some (x, y), rfl, rfl, hs⟩, ho.2.1, ho.2.2⟩
  | restoreOwner prev x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [stepReturn, Dest.rebind, hheap]
      refine deliverToFrame_rel (aw := some (x, y)) ?_ ?_ val
      · exact hcore (by core_tac ho) rfl rfl rfl rfl
      · exact hs
  | restoreEvidence prev x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [stepReturn, Dest.rebind, hheap]
      refine deliverToFrame_rel (aw := some (x, y)) ?_ ?_ val
      · exact hcore (by core_tac ho) rfl rfl rfl rfl
      · exact hs
  | loop_ id code args x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [stepReturn, Dest.rebind]
      have hheap : b.heap = s.heap := by rw [hb]
      rw [hheap]
      generalize hH : args.foldl (fun acc v => acc.dupVal dropFuelConst v)
        (s.heap.dropVal dropFuelConst val) = H
      have ho' : Outside p bp { s with heap := H } { b with heap := H } :=
        hcore (by core_tac ho) rfl rfl rfl rfl
      have hp := pushCallFrame_rel htr ho' hs (d := .loop_ id code args x)
        (d' := .loop_ id code args y) ⟨rfl, rfl⟩ code args
      cases h1 : pushCallFrame p { s with heap := H } code args (.loop_ id code args x) <;>
        cases h2 : pushCallFrame bp.shell { b with heap := H } code args (.loop_ id code args y) <;>
        simp only [h1, h2, OptRel] at hp ⊢
      · exact StateRel.halted ho'.1 ho'.2.1 ho'.2.2 _
      · exact hp
  | fnBoundary x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      exact deliverToFrame_rel ho hs val
  | genStrict items x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [stepReturn, Dest.rebind, hheap]
      refine deliverToFrame_rel (aw := some (x, y)) ?_ ?_ _
      · exact hcore (by core_tac ho) rfl rfl rfl rfl
      · exact hs
  | modifyCell cid x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [stepReturn, Dest.rebind]
      have hheap : b.heap = s.heap := by rw [hb]
      have hcell : b.getCell cid = s.getCell cid := by rw [hb]; rfl
      cases val with
      | obj id =>
          rw [hheap]
          cases hget : s.heap.get id with
          | none => simp only [hget]; refine halt_of ?_ _; exact hcore (by core_tac ho) rfl rfl rfl rfl
          | some e =>
              obtain ⟨rc, obj⟩ := e
              cases obj with
              | tagged tag n fs lay =>
                  cases n with
                  | zero => simp only [hget]; refine halt_of ?_ _; exact hcore (by core_tac ho) rfl rfl rfl rfl
                  | succ n =>
                      cases n with
                      | zero => simp only [hget]; refine halt_of ?_ _; exact hcore (by core_tac ho) rfl rfl rfl rfl
                      | succ n =>
                          cases n with
                          | succ => simp only [hget]; refine halt_of ?_ _; exact hcore (by core_tac ho) rfl rfl rfl rfl
                          | zero =>
                              match fs with
                              | [resVal, newVal] =>
                                  simp only [hget, hcell]
                                  refine deliverToFrame_rel (aw := some (x, y)) ?_ ?_ _
                                  · exact hcore (by core_tac ho) rfl rfl rfl rfl
                                  · exact hs
                              | [] | [_] | _ :: _ :: _ :: _ =>
                                  simp only [hget]
                                  refine halt_of ?_ _; exact hcore (by core_tac ho) rfl rfl rfl rfl
              | _ => simp only [hget]; refine halt_of ?_ _; exact hcore (by core_tac ho) rfl rfl rfl rfl
      | _ => simp only; rw [hheap]; refine halt_of ?_ _; exact hcore (by core_tac ho) rfl rfl rfl rfl
  | lazyComplete lid x =>
      obtain ⟨y, rfl, rfl⟩ := destRel_some hd rfl
      simp only [stepReturn, Dest.rebind, hheap]
      refine deliverToFrame_rel (aw := some (x, y)) ?_ ?_ val
      · exact hcore (by core_tac ho) rfl rfl rfl rfl
      · exact hs

end Flick.Bytecode
