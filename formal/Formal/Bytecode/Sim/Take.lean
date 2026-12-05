import Formal.Bytecode.Sim.Intrinsic

/-!
# Operands

The translation picks each operand's slot from its tokens; on frames whose
locals line up with those tokens, consuming or borrowing the memory operands
and the slots yields the same values and frames that still line up.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem takeToks_cons {T T2 T3 : Tokens} {l : Local} {ls : List Local} {s : Nat} {ss : List Nat}
    (h1 : takeTok T l = .ok (s, T2)) (h2 : takeToks T2 ls = .ok (ss, T3)) :
    takeToks T (l :: ls) = .ok (s :: ss, T3) := by
  simp [takeToks, h1, h2, bind, Except.bind, pure, Except.pure]

theorem takeToks_append {ls₁ : List Local} :
    ∀ {T T2 T3 : Tokens} {ls₂ : List Local} {ss₁ ss₂ : List Nat},
      takeToks T ls₁ = .ok (ss₁, T2) → takeToks T2 ls₂ = .ok (ss₂, T3) →
        takeToks T (ls₁ ++ ls₂) = .ok (ss₁ ++ ss₂, T3) := by
  induction ls₁ with
  | nil =>
      intro T T2 T3 ls₂ ss₁ ss₂ h1 h2
      simp only [takeToks, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1; simpa using h2
  | cons l ls ih =>
      intro T T2 T3 ls₂ ss₁ ss₂ h1 h2
      simp only [takeToks, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h1
      obtain ⟨⟨s, Ta⟩, ha, ⟨ss, Tb⟩, hb, h⟩ := h1
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact takeToks_cons ha (ih hb h2)

theorem takeOpt_toks {T T' : Tokens} {o : Option Local} {so : Option Nat}
    (h : takeOpt T o = .ok (so, T')) : takeToks T o.toList = .ok (so.toList, T') := by
  cases o with
  | none =>
      simp only [takeOpt, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
  | some l =>
      simp only [takeOpt, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨⟨s, T2⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simpa [Option.toList] using takeToks_cons h1 (rfl : takeToks _ [] = .ok ([], _))

/-- A frame whose locals are replaced. -/
theorem takeLocals_frame {f : Frame} :
    ∀ {ls : List Local} {vs : List Val} {f1 : Frame}, takeLocals f ls = some (vs, f1) →
      f1 = { f with locals := f1.locals }
  | [], _, f1, h => by simp only [takeLocals, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]
  | l :: ls, vs, f1, h => by
      unfold takeLocals at h
      cases h1 : f.takeLocal l with
      | none => simp [h1] at h
      | some p =>
          obtain ⟨v, fa⟩ := p
          simp only [h1] at h
          cases h2 : takeLocals fa ls with
          | none => simp [h2] at h
          | some q =>
              obtain ⟨vs', fb⟩ := q
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              have ha : fa = { f with locals := fa.locals } := by
                rw [Frame.takeLocal_eq] at h1
                cases ht : takeEntry f.locals l with
                | none => simp [ht] at h1
                | some r => simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
                            rw [← h1.2]
              rw [takeLocals_frame h2, ha]

/-- Consuming the operands `ls` (memory) and `ss` (bytecode) chosen by the tokens. -/
theorem takeLocals_rel {T T' : Tokens} {ls : List Local} {ss : List Nat}
    (h : takeToks T ls = .ok (ss, T')) :
    ∀ {f g : Frame}, LocalsRel T f.locals g.locals → (T.map Prod.snd).Nodup →
      ∃ vs f1 g1, takeLocals f ls = some (vs, f1) ∧ takeLocals g ss = some (vs, g1) ∧
        LocalsRel T' f1.locals g1.locals ∧ (T'.map Prod.snd).Nodup ∧
        (∀ s ∈ T'.map Prod.snd, s ∈ T.map Prod.snd) ∧
        f1 = { f with locals := f1.locals } ∧ g1 = { g with locals := g1.locals } := by
  induction ls generalizing T ss with
  | nil =>
      intro f g hl hnd
      simp only [takeToks, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], f, g, rfl, rfl, hl, hnd, fun _ h => h, rfl, rfl⟩
  | cons l ls ih =>
      intro f g hl hnd
      simp only [takeToks, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨⟨s, T2⟩, h1, ⟨ss', T3⟩, h2, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨v, fl, gl, hf, hg, hl2, hnd2, hsub2, -, -⟩ := takeTok_rel h1 hl hnd
      obtain ⟨vs, f1, g1, hf1, hg1, hl3, hnd3, hsub3, hfe, hge⟩ :=
        ih h2 (f := { f with locals := fl }) (g := { g with locals := gl }) hl2 hnd2
      refine ⟨v :: vs, f1, g1, ?_, ?_, hl3, hnd3, fun x hx => hsub2 (hsub3 x hx), ?_, ?_⟩
      · simp [takeLocals, Frame.takeLocal_eq, hf, hf1]
      · simp [takeLocals, Frame.takeLocal_eq, hg, hg1]
      · rw [hfe]
      · rw [hge]

theorem getLocal_rel {T : Tokens} {l : Local} {s : Nat} (h : peekTok T l = .ok s) {f g : Frame}
    (hl : LocalsRel T f.locals g.locals) (hnd : (T.map Prod.snd).Nodup) :
    ∃ v, f.getLocal l = some v ∧ g.getLocal s = some v := by
  obtain ⟨v, hf, hg⟩ := peekTok_rel h hl hnd
  exact ⟨v, hf, hg⟩

theorem takeLocal_rel {T T' : Tokens} {l : Local} {s : Nat} (h : takeTok T l = .ok (s, T'))
    {f g : Frame} (hl : LocalsRel T f.locals g.locals) (hnd : (T.map Prod.snd).Nodup) :
    ∃ v f1 g1, f.takeLocal l = some (v, f1) ∧ g.takeLocal s = some (v, g1) ∧
      LocalsRel T' f1.locals g1.locals ∧ (T'.map Prod.snd).Nodup ∧
      (∀ x ∈ T'.map Prod.snd, x ∈ T.map Prod.snd) ∧
      f1 = { f with locals := f1.locals } ∧ g1 = { g with locals := g1.locals } := by
  obtain ⟨v, fl, gl, hf, hg, hl2, hnd2, hsub, -, -⟩ := takeTok_rel h hl hnd
  exact ⟨v, { f with locals := fl }, { g with locals := gl }, by simp [Frame.takeLocal_eq, hf],
    by simp [Frame.takeLocal_eq, hg], hl2, hnd2, fun x hx => hsub hx, rfl, rfl⟩

end Flick.Bytecode
