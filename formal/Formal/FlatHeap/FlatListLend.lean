import Formal.FlatHeap.FlatListPut

/-!
# Lending the Items of a List (`Formal.FlatHeap.FlatListLend`)

`lendItem_ok` is the step of an iterator, which gives out an item of a list it
keeps and reuses the object of an earlier item when nothing else has kept it:
the counts stay exact, the item is the one the list has, and nothing changes
for the owners of other values, the list among them.
-/

namespace Flick.FlatHeap

open Flick.MemoryMachine

namespace FlatHeap

variable {lt : Nat} {h : FlatHeap} {R : List FlatVal}

/-- **Lending an item.** An iterator gets item `i` of a list that something in
`R` keeps, and an object for its next item. When nothing else has the object
`spare`, its old fields are released before those of this item replace them. -/
theorem lendItem_ok {p : Nat} {spare : FlatVal} (hc : Counted lt h (spare :: R))
    (hp : .ptr p ∈ R) (i : Nat) :
    Counted lt (h.lendItem lt p i spare).1
      ((h.lendItem lt p i spare).2.1 :: (h.lendItem lt p i spare).2.2 :: R) ∧
    Keeps lt h (h.lendItem lt p i spare).1 R ∧
    ∀ n ds d, h.view lt (n + 1) (.ptr p) = .list ds → ds[i]? = some d →
      (h.lendItem lt p i spare).1.view lt n (h.lendItem lt p i spare).2.1 = d := by
  obtain ⟨hcr, hkr, hvr⟩ := readItem_ok hc (hc.live_root (List.mem_cons_of_mem _ hp)) i
  have hkR : Keeps lt h (h.readItem p i).1 R := fun v hv n =>
    hkr n v (hc.live_root (List.mem_cons_of_mem _ hv))
  unfold lendItem
  split
  · rename_i hd k ws hpl
    split
    · rename_i hu
      obtain ⟨q, rfl, h1, hh⟩ := usable_some hu
      obtain ⟨s, hs⟩ := hc.live_root (List.mem_cons_of_mem _ hp) p rfl
      have hsp : s.payload = .flatList hd k ws := by
        rw [payloadOf_ptr hs] at hpl; exact Option.some.inj hpl
      have hok := (headerOf_some hh).choose_spec.choose_spec.2.2.2.2
      have ha : (h.takeApart (.ptr q)).1 = h.remove q := by
        simp [takeApart, FlatVal.ptr, FlatVal.ptr?, h1]
      -- the old fields are released
      obtain ⟨hc₁, hw₁, hn₁⟩ := takeApart_counted hc
      have hk₁ := takeApart_keeps hc
      obtain ⟨hc₂, hw₂, hn₂⟩ := release_counted hc₁
      have hk₂ := release_keeps hc₁
      have hfree : ((h.takeApart (.ptr q)).1.release (h.fieldsOf (.ptr q))).get q = none :=
        get_none_within hw₂ (by rw [ha]; exact get_remove_self h q)
      have hlt : q < ((h.takeApart (.ptr q)).1.release (h.fieldsOf (.ptr q))).nextPtr := by
        obtain ⟨t, ht⟩ := hc.live_root List.mem_cons_self q rfl
        rw [hn₂, hn₁]
        exact hc.lt_next ht
      have hw := hw₂.trans hw₁
      simp only [takeApart_snd]
      revert hc₂ hk₂ hfree hlt hw
      generalize (h.takeApart (.ptr q)).1.release (h.fieldsOf (.ptr q)) = h₂
      intro hc₂ hk₂ hfree hlt hw
      -- the new ones are counted once more
      obtain ⟨s₂, hs₂⟩ := hc₂.live_root hp p rfl
      obtain ⟨s', hs', he⟩ := hw p s₂ hs₂
      rw [hs] at hs'
      cases hs'
      have hsub : ∀ w ∈ itemAt hd.arity ws i, w ∈ s.payload.children := fun w hw => by
        rw [hsp]; exact List.mem_of_mem_drop (List.mem_of_mem_take hw)
      have hl₂ : ∀ w ∈ itemAt hd.arity ws i, h₂.Live w := fun w hw =>
        hc₂.live_child hs₂ (he ▸ hsub w hw)
      have hki : Keeps lt h h₂ (itemAt hd.arity ws i) :=
        hc.keeps_within hc₂ hw (fun w hw => hc.live_child hs (hsub w hw)) hl₂
      obtain ⟨hc₃, hp₃⟩ := dupVals_counted hc₂ hl₂
      have hk₃ : Keeps lt h₂ (h₂.dupVals (itemAt hd.arity ws i)) (itemAt hd.arity ws i ++ R) :=
        fun v hv n => dupVals_keeps hc₂ hl₂ n v
          ((List.mem_append.mp hv).elim (hl₂ v) hc₂.live_root)
      have hfree₃ : (h₂.dupVals (itemAt hd.arity ws i)).get q = none := by
        have := hp₃ q
        rwa [hfree, Option.map_none, Option.map_eq_none_iff] at this
      -- and the object has them
      obtain ⟨hc₄, hk₄, hg₄⟩ := close_ok (kind := hd.kind)
        (pl := hd.payload (itemAt hd.arity ws i)) hc₃ hfree₃ (by rw [dupVals_nextPtr]; exact hlt)
        (hd.payload_ok lt _) (hd.children_payload _)
      have hl₄ := hc₄.live_root List.mem_cons_self
      have hk₅ := dupVals_keeps (vs := [.ptr q]) hc₄ (by simpa using hl₄)
      refine ⟨dupVal_counted hc₄ hl₄, ((((hk₁.right).trans hk₂).trans hk₃.right).trans
          hk₄.right).trans fun v hv n => hk₅ n v (hc₄.live_root (List.mem_cons_of_mem _ hv)),
        fun n ds d hds hd' => (hk₅ n _ hl₄).trans ?_⟩
      rw [view_flat hs hsp] at hds
      cases hds
      have hi : i < k := by
        have := (List.getElem?_eq_some_iff.mp hd').1
        rwa [List.length_map, chunks_length] at this
      rw [List.getElem?_map, chunks_getElem? ws hi] at hd'
      cases hd'
      exact (view_item hg₄ rfl hok n).trans
        (itemData_keeps ((hki.trans hk₃.left).trans hk₄.left) hd n)
    · revert hcr hkR hvr
      generalize h.readItem p i = r
      obtain ⟨h₁, item⟩ := r
      intro hcr hvr hkR
      have hcr' : Counted lt h₁ ([spare] ++ (item :: R)) :=
        hcr.of_refs fun r => refs_move r item [spare] R
      obtain ⟨hc₂, -, -⟩ := release_counted hcr'
      have hk₂ := release_keeps hcr'
      have hl := hc₂.live_root List.mem_cons_self
      have hk₃ := dupVals_keeps (vs := [item]) hc₂ (by simpa using hl)
      refine ⟨dupVal_counted hc₂ hl, (hkR.trans fun v hv => hk₂ v (List.mem_cons_of_mem _ hv)).trans
          fun v hv n => hk₃ n v (hc₂.live_root (List.mem_cons_of_mem _ hv)),
        fun n ds d hds hd' => ?_⟩
      exact ((hk₃ n item hl).trans (hk₂ item List.mem_cons_self n)).trans (hvr n ds d hds hd')
  · exact ⟨hcr, hkR, hvr⟩

end FlatHeap

end Flick.FlatHeap
