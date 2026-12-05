import Formal.Bytecode.Sim.Search

/-!
# Applying closures and continuations, and awaiting tasks

Both machines apply a value the same way: a closure enters its function, a
live continuation restores its captured frames above the caller, and anything
else faults. Related inputs give related results.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram}

/-- Delivering to the top frame of a related stack. -/
theorem StackRel.deliver_top {x : Local} {d : Nat} {v : Val} :
    ∀ {fs fs' : List Frame}, StackRel p bp (some (x, d)) fs fs' →
      StackRel p bp none (match fs with | top :: rest => top.setLocal x v :: rest | [] => [])
        (match fs' with | top :: rest => top.setLocal d v :: rest | [] => [])
  | [], [], _ => trivial
  | f :: fs, g :: gs, h => by
      obtain ⟨hfg, aw', hd, hrest⟩ := h
      exact ⟨hfg.deliver v, aw', hd, hrest⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem last_dest_deliver {x : Local} {v : Val} {fs : List Frame} {act : ActId} {hb : Local}
    (h : fs.getLast?.map Frame.dest = some (.handle act hb)) :
    (match fs with | top :: rest => top.setLocal x v :: rest | [] => []).getLast?.map Frame.dest =
      some (.handle act hb) := by
  cases fs with
  | nil => simp at h
  | cons top rest =>
      cases rest with
      | nil => simpa [Frame.setLocal] using h
      | cons r rs => simpa using h

theorem destRel_bind {d d' : Dest} {aw : Option (Local × Nat)} (h : DestRel d d' aw) :
    (∀ x, d = .bind x → ∃ y, d' = .bind y ∧ aw = some (x, y)) ∧
      (∀ y, d' = .bind y → ∃ x, d = .bind x) := by
  obtain ⟨hb, rfl⟩ := h
  constructor
  · intro x hd; subst hd
    cases aw with
    | none => simp [Dest.binding] at hb
    | some xd => obtain ⟨x', y⟩ := xd; simp [Dest.binding] at hb; subst hb; exact ⟨y, rfl, rfl⟩
  · intro y hd'
    cases d <;> cases aw <;> simp_all [Dest.rebind]

/-- A state halted with the same outcome on both sides. -/
theorem halt_rel {s b : State} (ho : Outside p bp s b) (h : Heap) (o : Outcome) :
    StateRel p bp ({ s with heap := h }.halt o) ({ b with heap := h }.halt o) := by
  refine ⟨?_, by simp [State.halt, ModeRel], by simpa [State.halt] using ho.2.1,
    by simpa [State.halt] using ho.2.2⟩
  rw [ho.eq]; simp [State.halt, State.core]

theorem unwind_rel {s b : State} (ho : Outside p bp s b) {aw : Option (Local × Nat)}
    (hs : StackRel p bp aw s.frames b.frames) (h : Heap) (c : Cause) :
    StateRel p bp ({ s with heap := h }.enterUnwind c) ({ b with heap := h }.enterUnwind c) := by
  refine ⟨?_, ⟨rfl, aw, by simpa [State.enterUnwind] using hs⟩,
    by simpa [State.enterUnwind] using ho.2.1, by simpa [State.enterUnwind] using ho.2.2⟩
  rw [ho.eq]; simp [State.enterUnwind, State.core]

theorem applyClosureVal_rel (htr : translate p = .ok bp) {s b : State} (ho : Outside p bp s b)
    {aw : Option (Local × Nat)} (hs : StackRel p bp aw s.frames b.frames) {d d' : Dest}
    (hd : DestRel d d' aw) (fnVal argVal : Val) :
    StateRel p bp (applyClosureVal p s fnVal argVal d).2
      (applyClosureVal bp.shell b fnVal argVal d').2 := by
  have hb := ho.eq
  have hheap : b.heap = s.heap := by rw [hb]
  cases fnVal with
  | cont cid =>
      have hc := getCont_rel ho.2.1 cid
      unfold applyClosureVal
      cases hgs : s.getCont cid <;> cases hgb : b.getCont cid <;>
        simp only [hgs, hgb, OptRel] at hc ⊢ <;> (try exact hc.elim)
      · rw [hheap]; exact halt_rel ho _ _
      · rename_i st st'
        cases st <;> cases st' <;> (try exact hc.elim)
        · rename_i capFrames capOwner capBind capFrames' capOwner' capBind'
          obtain ⟨rfl, hcap, act, hbnd, hlast⟩ := hc
          have hbd := destRel_bind hd
          cases d with
          | bind x =>
              obtain ⟨y, rfl, rfl⟩ := hbd.1 x rfl
              refine ⟨?_, ?_, setCont_rel ho.2.1 cid trivial, by simpa [State.setCont] using ho.2.2⟩
              · rw [hb]; simp [State.setCont, State.core]
              · simp only [State.setCont, ModeRel]
                exact Segment.stack
                  (retarget_segment (StackRel.deliver_top hcap) ⟨act, hbnd, last_dest_deliver hlast⟩)
                  hs
          | _ =>
              cases d' with
              | bind y => obtain ⟨x, hx⟩ := hbd.2 y rfl; cases hx
              | _ => simp only; rw [hheap]; exact halt_rel ho _ _
        · rw [hheap]; exact unwind_rel ho hs _ _
        · rw [hheap]; exact unwind_rel ho hs _ _
  | obj cid =>
      unfold applyClosureVal
      rw [hheap]
      cases hget : s.heap.get cid with
      | none => simp only [hget]; exact halt_rel ho _ _
      | some e =>
          obtain ⟨rc, obj⟩ := e
          cases obj with
          | closure code caps =>
              simp only [hget]
              have hp := pushCallFrame_rel htr ho hs hd code [.obj cid, argVal]
              cases h1 : pushCallFrame p s code [.obj cid, argVal] d <;>
                cases h2 : pushCallFrame bp.shell b code [.obj cid, argVal] d' <;>
                simp only [h1, h2, OptRel] at hp ⊢
              · exact halt_rel ho _ _
              · exact hp
          | _ => simp only [hget]; exact halt_rel ho _ _
  | _ => unfold applyClosureVal; simp only; rw [hheap]; exact halt_rel ho _ _

theorem awaitTaskVal_rel (htr : translate p = .ok bp) {s b : State} (ho : Outside p bp s b)
    {aw : Option (Local × Nat)} (hs : StackRel p bp aw s.frames b.frames) {d d' : Dest}
    (hd : DestRel d d' aw) (taskVal : Val) :
    StateRel p bp (awaitTaskVal p s taskVal d).2 (awaitTaskVal bp.shell b taskVal d').2 := by
  have hheap : b.heap = s.heap := by rw [ho.eq]
  cases taskVal with
  | obj cid =>
      unfold awaitTaskVal
      rw [hheap]
      cases hget : s.heap.get cid with
      | none => simp only [hget]; exact halt_rel ho _ _
      | some e =>
          obtain ⟨rc, obj⟩ := e
          cases obj with
          | task code caps =>
              simp only [hget]
              have hp := pushCallFrame_rel htr ho hs hd code [.obj cid, .unit]
              cases h1 : pushCallFrame p s code [.obj cid, .unit] d <;>
                cases h2 : pushCallFrame bp.shell b code [.obj cid, .unit] d' <;>
                simp only [h1, h2, OptRel] at hp ⊢
              · exact halt_rel ho _ _
              · exact hp
          | _ => simp only [hget]; exact halt_rel ho _ _
  | _ => unfold awaitTaskVal; simp only; rw [hheap]; exact halt_rel ho _ _

end Flick.Bytecode
