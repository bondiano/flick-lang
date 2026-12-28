import Formal.FlatHeap.FlatListSim

/-!
# Boxing a Flat List (`Formal.FlatHeap.FlatListBox`)

An item with another header turns a flat list into an ordinary one, in place
and whoever else has the list. `boxItems_ok` says that no owner of any value
can tell, and that the counts stay exact.
-/

namespace Flick.FlatHeap

open Flick.MemoryMachine

private theorem All₂.length_eq {α β : Type} {r : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, All₂ r xs ys → xs.length = ys.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => congrArg (· + 1) (All₂.length_eq hs)

private theorem All₂.and_mem_right {α β : Type} {r : α → β → Prop} : ∀ {xs : List α} {ys : List β},
    All₂ r xs ys → All₂ (fun a b => r a b ∧ b ∈ ys) xs ys
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons ⟨h, List.mem_cons_self⟩
      (hs.and_mem_right.imp fun ⟨a, b⟩ => ⟨a, List.mem_cons_of_mem _ b⟩)

private theorem All₂.map_eq {α β γ : Type} {r : α → β → Prop} {f : α → γ} {g : β → γ}
    (hr : ∀ {a b}, r a b → f a = g b) : ∀ {xs : List α} {ys : List β},
      All₂ r xs ys → xs.map f = ys.map g
  | _, _, .nil => rfl
  | _, _, .cons h hs => by
      rw [List.map_cons, List.map_cons, hr h, All₂.map_eq (f := f) (g := g) hr hs]

namespace FlatHeap

variable {lt : Nat} {h : FlatHeap} {R : List FlatVal}

/-- The objects made for some items have their fields, and nothing else changes. -/
private theorem allocItems_ok {hd : ItemHeader} : ∀ {fss : List (List FlatVal)} {h : FlatHeap}
    {R : List FlatVal}, Counted lt h (fss.flatten ++ R) →
      Counted lt (h.allocItems hd fss).1 ((h.allocItems hd fss).2 ++ R) ∧
      (∀ q s, h.get q = some s → (h.allocItems hd fss).1.get q = some s) ∧
      All₂ (fun v fs => ∃ q, v = .ptr q ∧ h.get q = none ∧
        (h.allocItems hd fss).1.get q = some ⟨hd.kind, 1, hd.payload fs⟩)
        (h.allocItems hd fss).2 fss
  | [], _, _, hc => ⟨hc, fun _ _ => id, .nil⟩
  | fs :: fss, h, R, hc => by
      rw [List.flatten_cons, List.append_assoc] at hc
      have hc₁ := alloc_counted (kind := hd.kind) hc (hd.payload_ok lt fs) (hd.children_payload fs)
      obtain ⟨hc₂, old, new⟩ := allocItems_ok (hd := hd) (R := .ptr h.nextPtr :: R)
        (hc₁.of_refs fun p => refs_move p _ _ _)
      have old₁ : ∀ q s, h.get q = some s → (h.alloc hd.kind (hd.payload fs)).1.get q = some s :=
        fun q s hq => by rw [get_alloc_ne h _ _ (Nat.ne_of_lt (hc.lt_next hq))]; exact hq
      refine ⟨hc₂.of_refs fun p => (refs_move p _ _ _).symm, fun q s hq => old q s (old₁ q s hq),
        .cons ⟨_, rfl, hc.get_next, old _ _ (get_alloc_self h _ _)⟩ (new.imp ?_)⟩
      rintro v gs ⟨q, hv, hq, hg⟩
      refine ⟨q, hv, ?_, hg⟩
      cases hq' : h.get q with
      | none => rfl
      | some s => rw [old₁ q s hq'] at hq; cases hq

/-- **Boxing.** A flat list becomes an ordinary one where it is: it keeps its
address and count, so every pointer to it stays valid, no other object changes,
and every value of the heap, whoever has it, stands for the same data. -/
theorem boxItems_ok (hc : Counted lt h R) (p : Nat) :
    Counted lt (h.boxItems lt p) R ∧
    (∀ n v, h.Live v → (h.boxItems lt p).view lt n v = h.view lt n v) ∧
    (∀ q s, h.get q = some s → ∃ s', (h.boxItems lt p).get q = some s' ∧ s'.rc = s.rc ∧
      (q ≠ p → s' = s)) ∧
    ∀ hd k ws, h.payloadOf (.ptr p) = some (.flatList hd k ws) →
      ∃ items, items.length = k ∧ (h.boxItems lt p).payloadOf (.ptr p) = some (ordList lt items) := by
  have same : (∀ hd k ws, h.payloadOf (.ptr p) ≠ some (.flatList hd k ws)) →
      h.boxItems lt p = h := fun hne => by
    unfold boxItems
    split
    · exact absurd ‹_› (hne _ _ _)
    · rfl
  by_cases hflat : ∃ hd k ws, h.payloadOf (.ptr p) = some (.flatList hd k ws)
  case neg =>
    have hne : ∀ hd k ws, h.payloadOf (.ptr p) ≠ some (.flatList hd k ws) :=
      fun hd k ws e => hflat ⟨hd, k, ws, e⟩
    rw [same hne]
    exact ⟨hc, fun _ _ _ => rfl, fun q s hs => ⟨s, hs, rfl, fun _ => rfl⟩,
      fun hd k ws e => absurd e (hne hd k ws)⟩
  case pos =>
    obtain ⟨hd, len, ws, hpl⟩ := hflat
    obtain ⟨s, hs, hsp⟩ : ∃ s, h.get p = some s ∧ s.payload = .flatList hd len ws := by
      simpa [payloadOf, FlatVal.ptr, FlatVal.ptr?] using hpl
    obtain ⟨hok, hlen⟩ : (FlatPayload.flatList hd len ws).Ok lt := hsp ▸ hc.lists p s hs
    simp only [boxItems, hpl, setPayload, rcOf_eq hs]
    -- the words are out of the list
    have hc₁ : Counted lt (h.set p ⟨.tagged, s.rc, ordList lt []⟩)
        ((chunks hd.arity len ws).flatten ++ R) := by
      rw [flatten_chunks hlen]
      refine set_counted hc hs (hc.used p s hs) (ordList_ok lt []) ?_ fun q _ => ?_ <;>
        simp only [hsp, FlatPayload.children, ordList, refs_append, refs_nil] <;> omega
    -- each item has an object
    obtain ⟨hc₂, old, new⟩ := allocItems_ok (hd := hd) hc₁
    revert hc₂ old new
    generalize (h.set p ⟨.tagged, s.rc, ordList lt []⟩).allocItems hd (chunks hd.arity len ws) = r
    obtain ⟨h₂, items⟩ := r
    intro hc₂ old new
    have hp₂ : h₂.get p = some ⟨.tagged, s.rc, ordList lt []⟩ := old p _ (get_set_self h p _)
    simp only [rcOf_eq hp₂]
    have hp₃ := get_set_self h₂ p ⟨.tagged, s.rc, ordList lt items⟩
    -- the list has the objects
    have hc₃ : Counted lt (h₂.set p ⟨.tagged, s.rc, ordList lt items⟩) R := by
      refine set_counted hc₂ hp₂ (hc.used p s hs) (ordList_ok lt items) ?_ fun q _ => ?_ <;>
        simp only [FlatPayload.children, ordList, refs_append, refs_nil] <;> omega
    have others : ∀ q t, q ≠ p → h.get q = some t →
        (h₂.set p ⟨.tagged, s.rc, ordList lt items⟩).get q = some t := fun q t hq ht => by
      rw [get_set_ne h₂ _ hq]
      exact old q t (by rw [get_set_ne h _ hq]; exact ht)
    refine ⟨hc₃, ?_, fun q t ht => ?_, fun hd' k ws' e => ?_⟩
    · intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
          intro v hv
          cases n with
          | zero => rfl
          | succ n =>
              cases hvp : v.ptr? with
              | none => rw [view_scalar hvp, view_scalar hvp]
              | some q =>
                  obtain ⟨t, ht⟩ := hv q hvp
                  obtain rfl := ptr_of_ptr? hvp
                  by_cases hq : q = p
                  · subst hq
                    rw [view_ordinary hp₃ rfl, view_flat hs hsp]
                    refine congrArg Data.list (All₂.map_eq (fun {v fs} hv => ?_)
                      (All₂.and_mem_right new))
                    obtain ⟨⟨q', rfl, hq', hg⟩, hfs⟩ := hv
                    have hne : q' ≠ q := fun e => by rw [e, get_set_self] at hq'; cases hq'
                    rw [view_item ((get_set_ne h₂ _ hne).trans hg) rfl hok]
                    cases n with
                    | zero => rfl
                    | succ m =>
                        simp only [itemData, inner]
                        rw [List.map_congr_left fun w hw => ih m (by omega) w
                          (hc.live_child hs (by rw [hsp]; exact mem_of_mem_chunks hfs w hw))]
                  · rw [view_ptr ht, view_ptr (others q t hq ht)]
                    refine FlatPayload.data_congr
                      (fun w hw => ih n (Nat.lt_succ_self n) w (hc.live_child ht hw))
                      (fun w hw => ?_) ?_
                    · cases n with
                      | zero => rfl
                      | succ m => simp [inner, ih m (by omega) w (hc.live_child ht hw)]
                    · cases n <;> simp [inner]
    · by_cases hq : q = p
      · subst hq
        rw [hs] at ht
        cases ht
        exact ⟨_, hp₃, rfl, fun hne => absurd rfl hne⟩
      · exact ⟨t, others q t hq ht, rfl, fun _ => rfl⟩
    · cases e
      exact ⟨items, by rw [new.length_eq, chunks_length], payloadOf_ptr hp₃⟩

end FlatHeap

end Flick.FlatHeap
