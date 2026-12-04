import Formal.Bytecode.Sim.Segment

/-!
# Searching related stacks

Handler search and splitting at a loop or function-boundary frame look only at
destinations, which related frames share up to their bindings, so both
machines cut their stacks at the same place.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram}

theorem destRel_handle {d d' : Dest} {aw : Option (Local × Nat)} (h : DestRel d d' aw) :
    (∀ act x, d = .handle act x → ∃ y, d' = .handle act y ∧ aw = some (x, y)) ∧
      (∀ act y, d' = .handle act y → ∃ x, d = .handle act x) := by
  obtain ⟨hb, rfl⟩ := h
  constructor
  · intro act x hd; subst hd
    cases aw with
    | none => simp [Dest.binding] at hb
    | some xd => obtain ⟨x', y⟩ := xd; simp [Dest.binding] at hb; subst hb; exact ⟨y, rfl, rfl⟩
  · intro act y hd'
    cases d <;> cases aw <;> simp_all [Dest.rebind]

/-- Related stacks find the same handler at the same depth. -/
theorem findHandlerFrame_rel {s b : State} (hact : b.activations = s.activations)
    (effect op : Nat) :
    ∀ {aw₀ aw : Option (Local × Nat)} {above above' frames frames' : List Frame},
      Segment p bp aw₀ above above' aw → StackRel p bp aw frames frames' →
        OptRel (fun (r : List Frame × Frame × List Frame × Activation × InstalledOp)
            (r' : List Frame × Frame × List Frame × Activation × InstalledOp) =>
            r.2.2.2 = r'.2.2.2 ∧ ∃ aw₁ aw₂, Segment p bp aw₀ r.1 r'.1 aw₁ ∧
              FrameRel p bp aw₁ r.2.1 r'.2.1 ∧ DestRel r.2.1.dest r'.2.1.dest aw₂ ∧
              StackRel p bp aw₂ r.2.2.1 r'.2.2.1)
          (findHandlerFrame s effect op above frames) (findHandlerFrame b effect op above' frames')
  | _, _, _, _, [], [], _, _ => by simp [findHandlerFrame, OptRel]
  | aw₀, aw, above, above', f :: fs, g :: gs, hseg, hs => by
      obtain ⟨hfg, aw', hd, hrest⟩ := hs
      have hnext := findHandlerFrame_rel hact effect op (Segment.snoc hseg hfg hd) hrest
      have hh := destRel_handle hd
      unfold findHandlerFrame
      cases hfd : f.dest with
      | handle act x =>
          obtain ⟨y, hgd, haw⟩ := hh.1 act x hfd
          simp only [hgd, State.getAct, hact]
          cases hf : s.activations.find? (fun a => a.id == act) with
          | none => exact hnext
          | some a =>
              cases hi : a.ops.find? (fun o => o.effect == effect && o.name == op) with
              | none => simp only [hi]; exact hnext
              | some iop =>
                  simp only [hi, OptRel]
                  exact ⟨trivial, aw, aw', hseg, hfg, hd, hrest⟩
      | _ =>
          have hgd : ∀ act y, g.dest ≠ .handle act y := by
            intro act y he; obtain ⟨x, hx⟩ := hh.2 act y he; rw [hfd] at hx; cases hx
          revert hnext; generalize hG : g.dest = gd
          cases gd <;> (try exact absurd hG (hgd _ _)) <;> exact id
  | _, _, _, _, [], _ :: _, _, hs => hs.elim
  | _, _, _, _, _ :: _, [], _, hs => hs.elim

/-- Related stacks split at the same frame selected by its destination. -/
theorem splitAtDest_rel {α : Type} (sel : Dest → Option α)
    (Q : α → α → Option (Local × Nat) → Prop)
    (hsel : ∀ d d' aw, DestRel d d' aw → OptRel (fun a a' => Q a a' aw) (sel d) (sel d')) :
    ∀ {aw : Option (Local × Nat)} {frames frames' : List Frame}, StackRel p bp aw frames frames' →
      OptRel (fun (r r' : List Frame × Frame × α × List Frame) =>
          ∃ aw₁ aw₂, Segment p bp aw r.1 r'.1 aw₁ ∧ FrameRel p bp aw₁ r.2.1 r'.2.1 ∧
            DestRel r.2.1.dest r'.2.1.dest aw₂ ∧ Q r.2.2.1 r'.2.2.1 aw₂ ∧
            StackRel p bp aw₂ r.2.2.2 r'.2.2.2)
        (splitAtDest sel frames) (splitAtDest sel frames')
  | _, [], [], _ => by simp [splitAtDest, OptRel]
  | aw, f :: fs, g :: gs, hs => by
      obtain ⟨hfg, aw', hd, hrest⟩ := hs
      have hq := hsel _ _ _ hd
      have ih := splitAtDest_rel sel Q hsel hrest
      unfold splitAtDest
      revert hq
      cases sel f.dest <;> cases sel g.dest <;> intro hq
      · revert ih
        cases splitAtDest sel fs <;> cases splitAtDest sel gs <;> simp only [OptRel, Option.map] <;>
          intro ih
        · trivial
        · exact ih
        · exact ih
        · obtain ⟨aw₁, aw₂, h1, h2, h3, h4, h5⟩ := ih
          exact ⟨aw₁, aw₂, ⟨hfg, aw', hd, h1⟩, h2, h3, h4, h5⟩
      · exact hq.elim
      · exact hq.elim
      · exact ⟨aw, aw', rfl, hfg, hd, hq, hrest⟩
  | _, [], _ :: _, hs => hs.elim
  | _, _ :: _, [], hs => hs.elim

end Flick.Bytecode
