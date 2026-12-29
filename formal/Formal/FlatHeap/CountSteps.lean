import Formal.FlatHeap.Counts

/-!
# Counting Up, Dropping and Taking Apart (`Formal.FlatHeap.CountSteps`)

The steps on many objects that the operations on flat lists consist of keep
the counts exact (`Formal.FlatHeap.Counts`): one more pointer to some values
(`dupVals_counted`), dropping values with everything only they lead to
(`release_counted`), and giving up a pointer to an object for the pointers in
its fields (`takeApart_counted`), which moves them out of an object with one
owner and copies them otherwise.
-/

namespace Flick.FlatHeap

open Flick.MemoryMachine

namespace FlatHeap

variable {lt : Nat} {h : FlatHeap} {R : List FlatVal}

/-! ## Counting up -/

theorem dupVal_ptr {v : FlatVal} {p : Nat} {s : FlatSlot} (hv : v.ptr? = some p)
    (hp : h.get p = some s) : h.dupVal v = h.set p { s with rc := s.rc + 1 } := by
  rw [ptr_of_ptr? hv]
  simp [FlatVal.ptr, dupVal, incRc, hp]

theorem dupVal_scalar {v : FlatVal} (hv : v.ptr? = none) : h.dupVal v = h := by
  rcases v with _ | ⟨t, q⟩
  · rfl
  · cases t <;> simp [FlatVal.ptr?] at hv <;> rfl

/-- One more pointer to an object that is there. -/
theorem dupVal_counted {v : FlatVal} (hc : Counted lt h R) (hv : h.Live v) :
    Counted lt (h.dupVal v) (v :: R) := by
  cases hvp : v.ptr? with
  | none =>
      rw [dupVal_scalar hvp]
      exact hc.of_refs fun p => by rw [refs_cons, refs_eq_zero (by simp [hvp]), Nat.zero_add]
  | some p =>
      obtain ⟨s, hs⟩ := hv p hvp
      rw [dupVal_ptr hvp hs, ptr_of_ptr? hvp]
      refine set_counted hc hs (Nat.succ_pos _) (hc.lists p s hs) ?_ fun q hq => ?_
      · rw [refs_cons, refs_ptr, ite_eq_left rfl]; simp only; omega
      · rw [refs_cons, refs_ptr, ite_eq_right hq, Nat.zero_add]

/-- Counting up changes no object but its count. -/
theorem dupVal_payload (h : FlatHeap) (v : FlatVal) (q : Nat) :
    ((h.dupVal v).get q).map (·.payload) = (h.get q).map (·.payload) := by
  cases hvp : v.ptr? with
  | none => rw [dupVal_scalar hvp]
  | some p =>
      cases hp : h.get p with
      | none => rw [ptr_of_ptr? hvp]; simp [FlatVal.ptr, dupVal, incRc, hp]
      | some s =>
          rw [dupVal_ptr hvp hp]
          by_cases hq : q = p
          · subst hq; rw [get_set_self, hp]; rfl
          · rw [get_set_ne _ _ hq]

theorem live_of_payload {h' : FlatHeap} {v : FlatVal}
    (hp : ∀ q, (h'.get q).map (·.payload) = (h.get q).map (·.payload)) (hv : h.Live v) :
    h'.Live v := fun q hq => by
  obtain ⟨s, hs⟩ := hv q hq
  have := hp q
  rw [hs] at this
  cases hg : h'.get q with
  | none => simp [hg] at this
  | some t => exact ⟨t, rfl⟩

theorem dupVals_nextPtr (h : FlatHeap) (vs : List FlatVal) : (h.dupVals vs).nextPtr = h.nextPtr := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih =>
      refine (ih (h.dupVal v)).trans ?_
      unfold dupVal
      split
      · exact incRc_nextPtr h _
      · rfl

/-- One more pointer to each object of `vs`. -/
theorem dupVals_counted {vs : List FlatVal} : ∀ {h : FlatHeap} {R : List FlatVal},
    Counted lt h R → (∀ v ∈ vs, h.Live v) →
      Counted lt (h.dupVals vs) (vs ++ R) ∧
      ∀ q, ((h.dupVals vs).get q).map (·.payload) = (h.get q).map (·.payload) := by
  induction vs with
  | nil => exact fun hc _ => ⟨hc, fun _ => rfl⟩
  | cons v vs ih =>
      intro h R hc hl
      have hd := dupVal_counted hc (hl v List.mem_cons_self)
      obtain ⟨hc', hp⟩ := ih hd fun w hw =>
        live_of_payload (dupVal_payload h v) (hl w (List.mem_cons_of_mem _ hw))
      exact ⟨hc'.of_refs fun p => (refs_move p v vs R).symm,
        fun q => (hp q).trans (dupVal_payload h v q)⟩

/-! ## Dropping -/

/-- `h'` has no objects but those of `h`, with the same fields. -/
def Within (h' h : FlatHeap) : Prop :=
  ∀ p s', h'.get p = some s' → ∃ s, h.get p = some s ∧ s'.payload = s.payload

theorem Within.refl (h : FlatHeap) : Within h h := fun _ s hs => ⟨s, hs, rfl⟩

theorem Within.trans {h₁ h₂ h₃ : FlatHeap} (a : Within h₁ h₂) (b : Within h₂ h₃) : Within h₁ h₃ :=
  fun p s hs => by
    obtain ⟨t, ht, e⟩ := a p s hs
    obtain ⟨u, hu, e'⟩ := b p t ht
    exact ⟨u, hu, e.trans e'⟩

theorem within_remove (h : FlatHeap) (p : Nat) : Within (h.remove p) h := fun q s hs => by
  by_cases hq : q = p
  · subst hq; rw [get_remove_self] at hs; cases hs
  · rw [get_remove_ne h hq] at hs; exact ⟨s, hs, rfl⟩

private theorem remove_slots_lt {p : Nat} {s : FlatSlot} (hp : h.get p = some s) :
    (h.remove p).slots.length < h.slots.length := by
  simp only [get, Option.map_eq_some_iff] at hp
  obtain ⟨e, he, -⟩ := hp
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he⟩

/-- What a drop does: it takes one pointer, and frees what nothing points to
any more. -/
private def DropOk (lt : Nat) (h h' : FlatHeap) (R : List FlatVal) : Prop :=
  Counted lt h' R ∧ Within h' h ∧ h'.slots.length ≤ h.slots.length ∧ h'.nextPtr = h.nextPtr

private theorem dropVals_ok {fuel : Nat}
    (one : ∀ {h : FlatHeap} {v : FlatVal} {R : List FlatVal}, h.slots.length ≤ fuel →
      Counted lt h (v :: R) → DropOk lt h (h.dropVal fuel v) R) :
    ∀ {vs : List FlatVal} {h : FlatHeap} {R : List FlatVal}, h.slots.length ≤ fuel →
      Counted lt h (vs ++ R) → DropOk lt h (h.dropVals fuel vs) R
  | [], h, _, _, hc => ⟨hc, .refl h, Nat.le_refl _, rfl⟩
  | v :: vs, h, R, hf, hc => by
      obtain ⟨hc₁, hw₁, hl₁, hn₁⟩ := one hf hc
      obtain ⟨hc₂, hw₂, hl₂, hn₂⟩ := dropVals_ok one (vs := vs) (Nat.le_trans hl₁ hf) hc₁
      exact ⟨hc₂, hw₂.trans hw₁, Nat.le_trans hl₂ hl₁, hn₂.trans hn₁⟩

private theorem dropVal_ok : ∀ {fuel : Nat} {h : FlatHeap} {v : FlatVal} {R : List FlatVal},
    h.slots.length ≤ fuel → Counted lt h (v :: R) → DropOk lt h (h.dropVal fuel v) R := by
  intro fuel
  induction fuel with
  | zero =>
      intro h v R hf hc
      cases hvp : v.ptr? with
      | none =>
          have : h.dropVal 0 v = h := by
            rcases v with _ | ⟨t, q⟩
            · rfl
            · cases t <;> simp [FlatVal.ptr?] at hvp <;> rfl
          rw [this]
          exact ⟨hc.of_refs fun p => by
            rw [refs_cons, refs_eq_zero (vs := [v]) (by simp [hvp]), Nat.zero_add],
            .refl h, Nat.le_refl _, rfl⟩
      | some p =>
          obtain ⟨s, hs⟩ := hc.live_root List.mem_cons_self p hvp
          have := remove_slots_lt hs
          omega
  | succ fuel ih =>
      intro h v R hf hc
      cases hvp : v.ptr? with
      | none =>
          have : h.dropVal (fuel + 1) v = h := by
            rcases v with _ | ⟨t, q⟩
            · rfl
            · cases t <;> simp [FlatVal.ptr?] at hvp <;> rfl
          rw [this]
          exact ⟨hc.of_refs fun p => by
            rw [refs_cons, refs_eq_zero (vs := [v]) (by simp [hvp]), Nat.zero_add],
            .refl h, Nat.le_refl _, rfl⟩
      | some p =>
          obtain ⟨s, hs⟩ := hc.live_root List.mem_cons_self p hvp
          obtain rfl := ptr_of_ptr? hvp
          have hlt := remove_slots_lt hs
          have hpos := hc.used p s hs
          simp only [FlatVal.ptr, dropVal, hs]
          split
          · obtain ⟨hc', hw, hl, hn⟩ := dropVals_ok ih (h := h.remove p) (by omega)
              (remove_counted hc hs (by omega))
            exact ⟨hc', hw.trans (within_remove h p), by simp only [dropVals] at hl; omega, hn⟩
          · refine ⟨set_counted hc hs (by simp only; omega) (hc.lists p s hs) ?_ fun q hq => ?_,
              fun q t hq => ?_, ?_, rfl⟩
            · rw [refs_cons, refs_ptr, ite_eq_left rfl]; simp only; omega
            · rw [refs_cons, refs_ptr, ite_eq_right hq, Nat.zero_add]
            · by_cases hqp : q = p
              · subst hqp; rw [get_set_self] at hq; cases hq; exact ⟨s, hs, rfl⟩
              · rw [get_set_ne h _ hqp] at hq; exact ⟨t, hq, rfl⟩
            · simp only [set, List.length_cons]
              exact hlt

/-- Dropping `vs` takes one pointer for each of them and frees exactly what
nothing points to any more; everything else stays as it is. -/
theorem release_counted {vs : List FlatVal} (hc : Counted lt h (vs ++ R)) :
    Counted lt (h.release vs) R ∧ Within (h.release vs) h ∧ (h.release vs).nextPtr = h.nextPtr :=
  let ⟨hc', hw, _, hn⟩ := dropVals_ok dropVal_ok (Nat.le_refl _) hc
  ⟨hc', hw, hn⟩

/-! ## Taking objects apart -/

theorem payloadOf_ptr {p : Nat} {s : FlatSlot} (hp : h.get p = some s) :
    h.payloadOf (.ptr p) = some s.payload := by
  simp [payloadOf, FlatVal.ptr, FlatVal.ptr?, hp]

theorem fieldsOf_ptr {p : Nat} {s : FlatSlot} (hp : h.get p = some s) :
    h.fieldsOf (.ptr p) = s.payload.children := by
  simp [fieldsOf, payloadOf_ptr hp]

theorem takeApart_snd (h : FlatHeap) (v : FlatVal) : (h.takeApart v).2 = h.fieldsOf v := by
  unfold takeApart
  split
  · rename_i hv; simp [fieldsOf, payloadOf, hv]
  · split <;> rfl

/-- Whoever takes an object apart gives up a pointer to it and owns its fields,
whether they were moved or copied. -/
theorem takeApart_counted {v : FlatVal} (hc : Counted lt h (v :: R)) :
    Counted lt (h.takeApart v).1 (h.fieldsOf v ++ R) ∧ Within (h.takeApart v).1 h ∧
      (h.takeApart v).1.nextPtr = h.nextPtr := by
  cases hvp : v.ptr? with
  | none =>
      simp only [takeApart, hvp, fieldsOf, payloadOf, Option.bind_none, Option.map_none,
        Option.getD_none, List.nil_append]
      exact ⟨hc.of_refs fun p => by
        rw [refs_cons, refs_eq_zero (vs := [v]) (by simp [hvp]), Nat.zero_add], .refl h, trivial⟩
  | some p =>
      obtain ⟨s, hs⟩ := hc.live_root List.mem_cons_self p hvp
      obtain rfl := ptr_of_ptr? hvp
      simp only [takeApart, hvp, fieldsOf_ptr hs]
      split
      · rename_i h1
        rw [rcOf_eq hs] at h1
        exact ⟨remove_counted hc hs h1, within_remove h p, rfl⟩
      · obtain ⟨hd, hp⟩ := dupVals_counted hc fun w hw => hc.live_child hs hw
        obtain ⟨hr, hw, hn⟩ := release_counted (vs := [FlatVal.ptr p])
          (R := s.payload.children ++ R) (hd.of_refs fun q => by rw [refs_move]; rfl)
        refine ⟨hr, hw.trans fun q t ht => ?_, hn.trans ?_⟩
        · have := hp q
          rw [ht] at this
          cases hg : h.get q with
          | none => simp [hg] at this
          | some u => exact ⟨u, rfl, by simpa [hg] using this⟩
        · exact dupVals_nextPtr h _

end FlatHeap

end Flick.FlatHeap
