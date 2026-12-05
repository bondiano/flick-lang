import Formal.Bytecode.Sim.Frames

/-!
# Segments of related stacks

`Segment aw xs xs' aw₂` relates the top part of two stacks whose top frame
awaits `aw` and whose last frame's destination delivers to `aw₂`, so it
composes with a related rest of the stack awaiting `aw₂`. Handler search,
splitting at a loop or function boundary, and resuming a continuation cut and
join stacks through it.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

def Segment (p : Program) (bp : BProgram) :
    Option (Local × Nat) → List Frame → List Frame → Option (Local × Nat) → Prop
  | aw, [], [], aw₂ => aw = aw₂
  | aw, f :: fs, g :: gs, aw₂ =>
      FrameRel p bp aw f g ∧ ∃ aw', DestRel f.dest g.dest aw' ∧ Segment p bp aw' fs gs aw₂
  | _, _, _, _ => False

variable {p : Program} {bp : BProgram}

theorem Segment.stack {aw aw₂ : Option (Local × Nat)} :
    ∀ {xs xs' ys ys' : List Frame}, Segment p bp aw xs xs' aw₂ → StackRel p bp aw₂ ys ys' →
      StackRel p bp aw (xs ++ ys) (xs' ++ ys')
  | [], [], _, _, h, hs => by simp only [Segment] at h; subst h; exact hs
  | f :: fs, g :: gs, _, _, h, hs => by
      obtain ⟨hfg, aw', hd, hrest⟩ := h
      exact ⟨hfg, aw', hd, Segment.stack hrest hs⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem StackRel.split {aw : Option (Local × Nat)} :
    ∀ {xs xs' ys ys' : List Frame}, xs.length = xs'.length →
      StackRel p bp aw (xs ++ ys) (xs' ++ ys') →
        ∃ aw₂, Segment p bp aw xs xs' aw₂ ∧ StackRel p bp aw₂ ys ys'
  | [], [], _, _, _, hs => ⟨aw, rfl, hs⟩
  | f :: fs, g :: gs, _, _, hlen, hs => by
      obtain ⟨hfg, aw', hd, hrest⟩ := hs
      obtain ⟨aw₂, hseg, hys⟩ := StackRel.split (Nat.succ.inj hlen) hrest
      exact ⟨aw₂, ⟨hfg, aw', hd, hseg⟩, hys⟩
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen

theorem Segment.discard {aw aw₂ : Option (Local × Nat)} :
    ∀ {xs xs' : List Frame}, Segment p bp aw xs xs' aw₂ → DiscardRel p bp xs xs'
  | [], [], _ => .nil
  | f :: fs, g :: gs, h => by
      obtain ⟨hfg, aw', hd, hrest⟩ := h
      exact .cons ⟨⟨aw, hfg⟩, aw', hd⟩ (Segment.discard hrest)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem StackRel.discard {aw : Option (Local × Nat)} :
    ∀ {xs xs' : List Frame}, StackRel p bp aw xs xs' → DiscardRel p bp xs xs'
  | [], [], _ => .nil
  | f :: fs, g :: gs, h => by
      obtain ⟨hfg, aw', hd, hrest⟩ := h
      exact .cons ⟨⟨aw, hfg⟩, aw', hd⟩ (StackRel.discard hrest)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem DiscardRel.append {xs xs' ys ys' : List Frame} (h : DiscardRel p bp xs xs')
    (h' : DiscardRel p bp ys ys') : DiscardRel p bp (xs ++ ys) (xs' ++ ys') := by
  induction h with
  | nil => exact h'
  | cons hab _ ih => exact .cons hab ih

theorem Segment.snoc {aw aw₁ aw₂ : Option (Local × Nat)} :
    ∀ {xs xs' : List Frame} {f g : Frame}, Segment p bp aw xs xs' aw₁ → FrameRel p bp aw₁ f g →
      DestRel f.dest g.dest aw₂ → Segment p bp aw (xs ++ [f]) (xs' ++ [g]) aw₂
  | [], [], _, _, h, hfg, hd => by
      simp only [Segment] at h; subst h; exact ⟨hfg, aw₂, hd, rfl⟩
  | _ :: _, _ :: _, _, _, h, hfg, hd => by
      obtain ⟨h1, aw', hd', hrest⟩ := h
      exact ⟨h1, aw', hd', Segment.snoc hrest hfg hd⟩
  | [], _ :: _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, h, _, _ => h.elim

/-! ## Retargeting a resumed handler frame -/

theorem retarget_segment {x : Local} {d : Nat} :
    ∀ {aw : Option (Local × Nat)} {fs fs' : List Frame}, StackRel p bp aw fs fs' →
      (∃ act hb, fs.getLast?.map Frame.dest = some (.handle act hb)) →
        Segment p bp aw (retargetHandle x fs) (retargetHandle d fs') (some (x, d))
  | _, [], [], _, ⟨_, _, h⟩ => by simp at h
  | aw, [f], [g], hs, ⟨act, hb, hl⟩ => by
      obtain ⟨hfg, aw', ⟨hbind, hreb⟩, -⟩ := hs
      simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hl
      have hg : g.dest = .handle act (aw'.map Prod.snd).get! := by
        rw [hreb, hl]; cases aw' <;> simp_all [Dest.binding, Dest.rebind]
      simp only [retargetHandle, hl, hg]
      refine ⟨hfg, some (x, d), ⟨by simp [Dest.binding], by simp [Dest.rebind]⟩, rfl⟩
  | aw, f :: f2 :: fs, g :: g2 :: gs, hs, hl => by
      obtain ⟨hfg, aw', hd, hrest⟩ := hs
      have hl' : ∃ act hb, (f2 :: fs).getLast?.map Frame.dest = some (.handle act hb) := by
        obtain ⟨act, hb, h⟩ := hl; exact ⟨act, hb, by simpa using h⟩
      simp only [retargetHandle]
      exact ⟨hfg, aw', hd, retarget_segment hrest hl'⟩
  | _, [_], [], hs, _ => hs.elim
  | _, [], _ :: _, hs, _ => hs.elim
  | _, _ :: _, [], hs, _ => hs.elim
  | _, [_], _ :: _ :: _, hs, _ => by obtain ⟨_, _, _, h⟩ := hs; exact absurd h id
  | _, _ :: _ :: _, [_], hs, _ => by obtain ⟨_, _, _, h⟩ := hs; exact absurd h id

end Flick.Bytecode
