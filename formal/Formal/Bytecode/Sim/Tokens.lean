import Formal.Bytecode.Translate

/-!
# Tokens and frame locals

A memory frame keys its locals by local and a bytecode frame by slot. Under
the translation's tokens `T` the two lists line up entry for entry: same
values in the same order, the memory keys being `T`'s locals and the bytecode
keys `T`'s slots (`LocalsRel`). Since slots are distinct, consuming the newest
token of a local finds the same entry in both lists (`takeTok_rel`).
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem bind_eq_ok {ε α β : Type} {e : Except ε α} {k : α → Except ε β} {y : β} :
    (e >>= k) = .ok y ↔ ∃ x, e = .ok x ∧ k x = .ok y := by
  cases e <;> simp [bind, Except.bind]

/-- `fl` (memory) and `gl` (bytecode) hold the same values in the same order,
keyed by the locals and the slots of `T`. -/
def LocalsRel (T : Tokens) (fl gl : List (Local × Val)) : Prop :=
  fl.map Prod.fst = T.map Prod.fst ∧ gl.map Prod.fst = T.map Prod.snd ∧
    fl.map Prod.snd = gl.map Prod.snd

theorem LocalsRel.cons {T : Tokens} {fl gl : List (Local × Val)} (h : LocalsRel T fl gl)
    (l : Local) (s : Nat) (v : Val) : LocalsRel ((l, s) :: T) ((l, v) :: fl) ((s, v) :: gl) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by simp [h1], by simp [h2], by simp [h3]⟩

theorem LocalsRel.nil : LocalsRel [] [] [] := ⟨rfl, rfl, rfl⟩

/-- The list form of `Frame.takeLocal`. -/
def takeEntry (xs : List (Nat × Val)) (k : Nat) : Option (Val × List (Nat × Val)) :=
  match xs.find? (fun p => p.1 == k) with
  | none => none
  | some (_, v) => some (v, Frame.takeLocal.removeFirst k xs)

theorem Frame.takeLocal_eq (f : Frame) (l : Local) :
    f.takeLocal l = (takeEntry f.locals l).map fun (v, ls) => (v, { f with locals := ls }) := by
  unfold Frame.takeLocal takeEntry
  cases f.locals.find? (fun p => p.1 == l) with
  | none => rfl
  | some p => rfl

theorem Frame.getLocal_eq (f : Frame) (l : Local) :
    f.getLocal l = (f.locals.find? fun p => p.1 == l).map Prod.snd := rfl

theorem takeEntry_cons_eq {k : Nat} {v : Val} {xs : List (Nat × Val)} :
    takeEntry ((k, v) :: xs) k = some (v, xs) := by
  simp [takeEntry, Frame.takeLocal.removeFirst]

theorem takeEntry_cons_ne {k k' : Nat} {v : Val} {xs : List (Nat × Val)} (h : k ≠ k') :
    takeEntry ((k, v) :: xs) k' =
      (takeEntry xs k').map fun (w, ys) => (w, (k, v) :: ys) := by
  have hb : (k == k') = false := by simp [h]
  unfold takeEntry
  simp only [List.find?_cons, hb, Frame.takeLocal.removeFirst]
  cases xs.find? (fun p => p.1 == k') with
  | none => rfl
  | some p => simp

/-- Consuming the newest token of `l` takes the same value from both frames. -/
theorem takeTok_rel {T T' : Tokens} {l : Local} {s : Nat} (h : takeTok T l = .ok (s, T')) :
    ∀ {fl gl : List (Local × Val)}, LocalsRel T fl gl → (T.map Prod.snd).Nodup →
      ∃ v fl' gl', takeEntry fl l = some (v, fl') ∧ takeEntry gl s = some (v, gl') ∧
        LocalsRel T' fl' gl' ∧ (T'.map Prod.snd).Nodup ∧ (T'.map Prod.snd) ⊆ (T.map Prod.snd) ∧ s ∈ (T.map Prod.snd) ∧ s ∉ (T'.map Prod.snd) := by
  induction T generalizing T' with
  | nil => simp [takeTok] at h
  | cons hd T ih =>
      obtain ⟨k, s0⟩ := hd
      intro fl gl hrel hnd
      obtain ⟨h1, h2, h3⟩ := hrel
      cases fl with
      | nil => simp at h1
      | cons fe fl =>
      cases gl with
      | nil => simp at h2
      | cons ge gl =>
      obtain ⟨kf, vf⟩ := fe
      obtain ⟨kg, vg⟩ := ge
      simp only [List.map_cons, List.cons.injEq] at h1 h2 h3
      obtain ⟨rfl, h1⟩ := h1
      obtain ⟨rfl, h2⟩ := h2
      obtain ⟨rfl, h3⟩ := h3
      simp only [List.map_cons, List.nodup_cons] at hnd
      unfold takeTok at h
      by_cases hk : kf = l
      · subst hk
        simp only [beq_self_eq_true, ite_true, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨vf, fl, gl, takeEntry_cons_eq, takeEntry_cons_eq, ⟨h1, h2, h3⟩, hnd.2, ?_, ?_, hnd.1⟩
        · intro x hx; simp at hx ⊢; exact Or.inr hx
        · simp
      · have hb : (kf == l) = false := by simp [hk]
        simp only [hb] at h
        cases hrest : takeTok T l with
        | error e => simp [hrest] at h
        | ok r =>
            obtain ⟨s1, T1⟩ := r
            simp only [hrest] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨v, fl', gl', hf, hg, hrel', hnd', hsub, hmem, hnot⟩ :=
              ih hrest ⟨h1, h2, h3⟩ hnd.2
            have hne : kg ≠ s := fun e => hnd.1 (e ▸ hmem)
            refine ⟨v, (kf, vf) :: fl', (kg, vf) :: gl', ?_, ?_, hrel'.cons kf kg vf, ?_, ?_, ?_, ?_⟩
            · rw [takeEntry_cons_ne hk, hf]; rfl
            · rw [takeEntry_cons_ne hne, hg]; rfl
            · simp only [List.map_cons, List.nodup_cons]
              exact ⟨fun hx => hnd.1 (hsub hx), hnd'⟩
            · intro x hx
              simp only [List.map_cons, List.mem_cons] at hx ⊢
              rcases hx with hx | hx
              · exact Or.inl hx
              · exact Or.inr (hsub hx)
            · simp only [List.map_cons, List.mem_cons]; exact Or.inr hmem
            · simp only [List.map_cons, List.mem_cons, not_or]
              exact ⟨Ne.symm hne, hnot⟩

/-- Borrowing the newest token of `l` reads the same value in both frames. -/
theorem peekTok_rel {T : Tokens} {l : Local} {s : Nat} (h : peekTok T l = .ok s) :
    ∀ {fl gl : List (Local × Val)}, LocalsRel T fl gl → (T.map Prod.snd).Nodup →
      ∃ v, (fl.find? fun p => p.1 == l).map Prod.snd = some v ∧
        (gl.find? fun p => p.1 == s).map Prod.snd = some v := by
  induction T with
  | nil => simp [peekTok] at h
  | cons hd T ih =>
      obtain ⟨k, s0⟩ := hd
      intro fl gl hrel hnd
      obtain ⟨h1, h2, h3⟩ := hrel
      cases fl with
      | nil => simp at h1
      | cons fe fl =>
      cases gl with
      | nil => simp at h2
      | cons ge gl =>
      obtain ⟨kf, vf⟩ := fe
      obtain ⟨kg, vg⟩ := ge
      simp only [List.map_cons, List.cons.injEq] at h1 h2 h3
      obtain ⟨rfl, h1⟩ := h1
      obtain ⟨rfl, h2⟩ := h2
      obtain ⟨rfl, h3⟩ := h3
      simp only [List.map_cons, List.nodup_cons] at hnd
      unfold peekTok at h
      by_cases hk : kf = l
      · subst hk
        simp only [List.find?_cons, beq_self_eq_true, Except.ok.injEq] at h
        subst h
        exact ⟨vf, by simp, by simp⟩
      · have hb : (kf == l) = false := by simp [hk]
        simp only [List.find?_cons, hb] at h
        have hrest : peekTok T l = .ok s := by unfold peekTok; exact h
        obtain ⟨v, hf, hg⟩ := ih hrest ⟨h1, h2, h3⟩ hnd.2
        have hmem : s ∈ (T.map Prod.snd) := by
          unfold peekTok at hrest
          split at hrest
          · rename_i a b hfind
            simp only [Except.ok.injEq] at hrest; subst hrest
            exact List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hfind, rfl⟩
          · simp at hrest
        have hne : (kg == s) = false := by
          simp only [beq_eq_false_iff_ne]; exact fun e => hnd.1 (e ▸ hmem)
        exact ⟨v, by simp [hb, hf], by simp [hne, hg]⟩

end Flick.Bytecode
