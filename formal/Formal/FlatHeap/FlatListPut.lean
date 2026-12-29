import Formal.FlatHeap.FlatListEdits

/-!
# Putting Items into a List (`Formal.FlatHeap.FlatListPut`)

`putItem_ok` is the other half of a map in place: whatever the item is, the
list stands for the same items with this one at `i`. An item with another
header turns the list into an ordinary one first. The counts stay exact, and
nothing changes for the owners of other values.
-/

namespace Flick.FlatHeap

open Flick.MemoryMachine

namespace FlatHeap

variable {lt : Nat} {h : FlatHeap} {R : List FlatVal}

theorem get_none_within {h' : FlatHeap} (hw : Within h' h) {p : Nat} (hp : h.get p = none) :
    h'.get p = none := by
  cases hg : h'.get p with
  | none => rfl
  | some s => obtain ⟨t, ht, -⟩ := hw p s hg; rw [hp] at ht; cases ht

/-- What `putItem_ok` says, for a list that is not flat. -/
private theorem putObject_ok {p len i : Nat} {item : FlatVal}
    (hc : Counted lt h (.ptr p :: item :: R)) (hp : h.OwnList p len) (hi : i < len)
    (hne : ∀ hd n ws, h.payloadOf (.ptr p) ≠ some (.flatList hd n ws)) :
    Counted lt (h.putObject lt p i item) (.ptr p :: R) ∧
    (h.putObject lt p i item).OwnList p len ∧ Keeps lt h (h.putObject lt p i item) R ∧
    (∀ v ∈ R, (h.putObject lt p i item).payloadOf v = h.payloadOf v) ∧
    ∀ n ds, h.view lt (n + 1) (.ptr p) = .list ds →
      (h.putObject lt p i item).view lt (n + 1) (.ptr p) = .list (ds.set i (h.view lt n item)) := by
  obtain ⟨h1, hlen⟩ := hp
  obtain ⟨s, hs⟩ := hc.live_root List.mem_cons_self p rfl
  obtain ⟨hc₀, hk₀, hfree, hlt⟩ := open_ok hc h1 hs
  obtain ⟨hl, hview⟩ := ordinary_list (lt := lt) hs hne
  unfold putObject
  rw [← fieldsOf_ptr hs] at hc₀ hk₀
  revert hc₀ hk₀ hl hview
  generalize h.fieldsOf (.ptr p) = items
  intro hc₀ hk₀ hl hview
  have hi' : i < items.length := by omega
  obtain ⟨hc₁, hw₁, hn₁⟩ := release_counted (vs := [items.getD i .unit])
    (R := items.set i item ++ R) (hc₀.of_refs fun q => by
      have := refs_set (q := q) hi' item
      rw [refs_append, refs_append, refs_append, refs_cons q item R]
      omega)
  have hk₁ := release_keeps (vs := [items.getD i .unit])
    (R := items.set i item ++ R) (hc₀.of_refs fun q => by
      have := refs_set (q := q) hi' item
      rw [refs_append, refs_append, refs_append, refs_cons q item R]
      omega)
  have hfree₁ := get_none_within hw₁ hfree
  obtain ⟨hc₂, hk₂, hg⟩ := close_ok (kind := .tagged) (pl := ordList lt (items.set i item))
    hc₁ hfree₁ (by rw [hn₁]; exact hlt) (ordList_ok lt _)
  have hk : Keeps lt h _ (items.set i item ++ R) := ((hk₀.mono fun v hv => by
    rcases List.mem_append.mp hv with hv | hv
    · exact (List.mem_or_eq_of_mem_set hv).elim (List.mem_append_left _)
        fun e => List.mem_append_right _ (e ▸ List.mem_cons_self)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)).trans hk₁).trans hk₂
  refine ⟨hc₂, ownList_of_get hg rfl
    (by simp [ordList, FlatPayload.len, FlatPayload.children]; omega), hk.right, fun v hv => ?_,
    fun n ds hds => ?_⟩
  · have hv' : v.ptr? ≠ some p := ptr_ne_of_owner hc h1 (List.mem_cons_of_mem _ hv)
    refine (payloadOf_congr fun q hq => get_place_ne _ _ fun (e : q = p) => hv' (e ▸ hq)).trans ?_
    refine (payloadOf_within hw₁ (hc₁.live_root (List.mem_append_right _ hv))).trans ?_
    exact payloadOf_congr fun q hq => get_remove_ne h fun e => hv' (e ▸ hq)
  · obtain rfl := hview n ds hds
    rw [view_ordinary hg rfl, hk.left.map n, List.map_set]

/-- **Putting an item in.** The only owner of a list gives it `item` for its
item `i`, which is released. The list stands for the same items but for this
one, whether the item fits into a flat list or turns it into an ordinary one;
the spare object handed back has no pointers if the one before had none. -/
theorem putItem_ok {p len i : Nat} {item spare : FlatVal}
    (hc : Counted lt h (.ptr p :: item :: spare :: R)) (hp : h.OwnList p len) (hi : i < len)
    (hb : h.Blank spare) :
    Counted lt (h.putItem lt p i item spare).1 (.ptr p :: (h.putItem lt p i item spare).2 :: R) ∧
    (h.putItem lt p i item spare).1.OwnList p len ∧
    (h.putItem lt p i item spare).1.Blank (h.putItem lt p i item spare).2 ∧
    Keeps lt h (h.putItem lt p i item spare).1 R ∧
    ∀ n ds, h.view lt (n + 1) (.ptr p) = .list ds →
      (h.putItem lt p i item spare).1.view lt (n + 1) (.ptr p) =
        .list (ds.set i (h.view lt n item)) := by
  obtain ⟨h1, hlen⟩ := hp
  obtain ⟨s, hs⟩ := hc.live_root List.mem_cons_self p rfl
  by_cases hflat : ∃ hd k ws, s.payload = .flatList hd k ws
  case neg =>
    have hne : ∀ hd n ws, h.payloadOf (.ptr p) ≠ some (.flatList hd n ws) := fun hd n ws e =>
      hflat ⟨hd, n, ws, by rw [payloadOf_ptr hs] at e; exact Option.some.inj e⟩
    have he : h.putItem lt p i item spare = (h.putObject lt p i item, spare) := by
      unfold putItem
      split
      · exact absurd ‹_› (hne _ _ _)
      · rfl
    obtain ⟨hc', ho, hk, hpl, hv⟩ := putObject_ok hc ⟨h1, hlen⟩ hi hne
    rw [he]
    exact ⟨hc', ho, hb.congr (hpl _ List.mem_cons_self),
      hk.mono fun _ => List.mem_cons_of_mem _, hv⟩
  case pos =>
    obtain ⟨hd, k, ws, hpl⟩ := hflat
    have hpl' : h.payloadOf (.ptr p) = some (.flatList hd k ws) := by rw [payloadOf_ptr hs, hpl]
    obtain rfl : k = len := by simpa [lenOf, hpl', FlatPayload.len] using hlen
    by_cases hfit : h.headerOf lt item = some hd
    case neg =>
      obtain ⟨hc₁, hv₁, hg₁, hbox⟩ := boxItems_ok (p := p) hc
      obtain ⟨items, hl, hpl₁⟩ := hbox hd k ws hpl'
      obtain ⟨s₁, hs₁, hrc, -⟩ := hg₁ p s hs
      have ho : (h.boxItems lt p).OwnList p k :=
        ⟨by rw [rcOf_eq hs₁, hrc, ← rcOf_eq hs, h1], by
          simp [lenOf, hpl₁, ordList, FlatPayload.len, FlatPayload.children, hl]⟩
      obtain ⟨hc₂, ho₂, hk₂, hpl₂, hv₂⟩ := putObject_ok hc₁ ho hi
        (by rw [hpl₁]; exact fun _ _ _ e => nomatch e)
      simp only [putItem, hpl', hfit, ite_false]
      refine ⟨hc₂, ho₂, hb.congr ((hpl₂ _ List.mem_cons_self).trans (payloadOf_congr fun q hq => ?_)),
        Keeps.trans (fun v hv n => hv₁ n v (hc.live_root (by simp [hv])))
          (hk₂.mono fun _ => List.mem_cons_of_mem _), fun n ds hds => ?_⟩
      · obtain ⟨t, ht⟩ := hc.live_root (v := spare) (by simp) q hq
        obtain ⟨t', ht', -, he⟩ := hg₁ q t ht
        rw [ht, ht', he fun e => ptr_ne_of_owner hc h1 (v := spare) (by simp) (e ▸ hq)]
      · rw [← hv₁ n item (hc.live_root (by simp))]
        exact hv₂ n ds (by rw [hv₁ _ _ (hc.live_root List.mem_cons_self), hds])
    case pos =>
      obtain ⟨hok, hwl⟩ : (FlatPayload.flatList hd k ws).Ok lt := hpl ▸ hc.lists p s hs
      obtain ⟨hc₀, hk₀, hfree, hlt⟩ := open_ok hc h1 hs
      rw [hpl] at hc₀ hk₀
      simp only [FlatPayload.children] at hc₀ hk₀
      have hsplit := split_at_item hd.arity i ws
      obtain ⟨others, ho⟩ : ∃ others, others =
        ws.take (i * hd.arity) ++ ws.drop (i * hd.arity + hd.arity) := ⟨_, rfl⟩
      have hothers : ∀ w ∈ others, w ∈ ws := fun w hw => (List.mem_append.mp (ho ▸ hw)).elim
        List.mem_of_mem_take List.mem_of_mem_drop
      -- the old item is released
      have hc₀' : Counted lt (h.remove p) (itemAt hd.arity ws i ++ (item :: (others ++ spare :: R))) :=
        hc₀.of_refs fun q => by
          have hq := congrArg (refs q) hsplit
          simp only [refs_append] at hq
          rw [refs_append, refs_cons q item, refs_append, ho, refs_append, refs_append,
            refs_cons q item (spare :: R)]
          omega
      obtain ⟨hc₁, hw₁, hn₁⟩ := release_counted hc₀'
      have hk₁ := release_keeps hc₀'
      have hk₀₁ : Keeps lt h _ (item :: (others ++ spare :: R)) := (hk₀.mono fun v hv => by
        simp only [List.mem_cons, List.mem_append] at hv ⊢
        rcases hv with rfl | hv | hv
        · exact .inr (.inl rfl)
        · exact .inl (hothers v hv)
        · exact .inr (.inr hv)).trans hk₁
      have hsame₁ : ∀ v ∈ item :: (others ++ spare :: R), v ∈ item :: spare :: R →
          ((h.remove p).release (itemAt hd.arity ws i)).payloadOf v = h.payloadOf v :=
        fun v hv hv' => (payloadOf_within hw₁ (hc₁.live_root hv)).trans
          (payloadOf_congr fun q hq => get_remove_ne h fun e => ptr_ne_of_owner hc h1 hv' (e ▸ hq))
      have hitem₁ := hsame₁ item List.mem_cons_self List.mem_cons_self
      have hspare₁ := hsame₁ spare (by simp) (by simp)
      simp only [putItem, hpl', hfit, ite_true]
      have hfit₁ : ((h.remove p).release (itemAt hd.arity ws i)).headerOf lt item = some hd := by
        rw [headerOf, hitem₁]; exact hfit
      have hfree₁ := get_none_within hw₁ hfree
      have hlt₁ : p < ((h.remove p).release (itemAt hd.arity ws i)).nextPtr := by
        rw [hn₁]; exact hlt
      revert hw₁ hc₁ hk₀₁ hitem₁ hspare₁ hfit₁ hfree₁ hlt₁
      generalize (h.remove p).release (itemAt hd.arity ws i) = h₁
      intro hc₁ hw₁ hk₀₁ hitem₁ hspare₁ hfit₁ hfree₁ hlt₁
      -- the new one is taken apart
      obtain ⟨hc₂, hw₂, hn₂⟩ := takeApart_counted hc₁
      have hk₂ := takeApart_keeps hc₁
      obtain ⟨q, t, rfl, ht, -, hfl, -⟩ := headerOf_some hfit₁
      have hqp : q ≠ p := fun e => by rw [e, hfree₁] at ht; cases ht
      rw [takeApart_snd]
      -- its fields are in the list
      have hput : ∀ r, refs r (putAt hd.arity ws i (h₁.fieldsOf (.ptr q))) =
          refs r (h₁.fieldsOf (.ptr q)) + refs r others := fun r => by
        simp only [putAt, ho, refs_append]; omega
      have hok' : (FlatPayload.flatList hd k
          (putAt hd.arity ws i (h₁.fieldsOf (.ptr q)))).Ok lt :=
        ⟨hok, by rw [putAt_length hwl hi hfl, hwl]⟩
      obtain ⟨hc₃, hk₃, hg₃⟩ := close_ok (kind := .flatList) (R := spare :: R)
        (hc₂.of_refs fun r => by
          rw [refs_append, hput, refs_append, refs_append, Nat.add_assoc])
        (get_none_within hw₂ hfree₁) (by rw [hn₂]; exact hlt₁) hok'
      have hkf : Keeps lt h h₁ (h₁.fieldsOf (.ptr q)) := fun v hv n => by
        have hf : h₁.fieldsOf (.ptr q) = h.fieldsOf (.ptr q) := by
          rw [fieldsOf, hitem₁, fieldsOf]
        have hvl : h.Live v := hc.live_field (v := .ptr q) (hf ▸ hv)
        have hvl₀ : (h.remove p).Live v := fun r hr => by
          have hrp : r ≠ p := fun e => by
            obtain ⟨u, hu⟩ := hc.live_root (v := .ptr q) (by simp) q rfl
            have := refs_edges hc.keys hu p
            have := refs_pos (p := p) (by rwa [hf, fieldsOf_ptr hu] at hv) (e ▸ hr)
            have := (hc.sole_owner h1).2
            omega
          obtain ⟨u, hu⟩ := hvl r hr
          exact ⟨u, (get_remove_ne h hrp).trans hu⟩
        have a := hc.keeps_within hc₀ (within_remove h p) (vs := [v])
          (fun x hx => List.mem_singleton.mp hx ▸ hvl) (fun x hx => List.mem_singleton.mp hx ▸ hvl₀)
        have b := hc₀.keeps_within hc₁ hw₁ (vs := [v])
          (fun x hx => List.mem_singleton.mp hx ▸ hvl₀)
          (fun x hx => List.mem_singleton.mp hx ▸ hc₁.live_field hv)
        exact (a.trans b) v List.mem_cons_self n
      have hkn : Keeps lt h _ (putAt hd.arity ws i (h₁.fieldsOf (.ptr q)) ++ spare :: R) :=
        Keeps.trans (h₁ := (h₁.takeApart (.ptr q)).1) (Keeps.mono ((hkf.trans hk₂.left).append
          ((hk₀₁.mono fun _ => List.mem_cons_of_mem _).trans hk₂.right)) fun v hv => by
            simp only [putAt, ho, List.mem_append] at hv ⊢
            rcases hv with ((hv | hv) | hv) | hv
            · exact .inr (.inl (.inl hv))
            · exact .inl hv
            · exact .inr (.inl (.inr hv))
            · exact .inr (.inr hv)) hk₃
      have hview : ∀ n ds, h.view lt (n + 1) (.ptr p) = .list ds →
          ((h₁.takeApart (.ptr q)).1.place p ⟨.flatList, 1, .flatList hd k
            (putAt hd.arity ws i (h₁.fieldsOf (.ptr q)))⟩).view lt (n + 1) (.ptr p) =
          .list (ds.set i (h.view lt n (.ptr q))) := fun n ds hds => by
        rw [view_flat hs hpl] at hds
        cases hds
        rw [view_flat hg₃ rfl, List.map_congr_left fun fs hfs =>
            itemData_keeps (hkn.left.mono (mem_of_mem_chunks hfs)) hd n, chunks_putAt hwl hi hfl,
          List.map_set, view_fitting hfit n, fieldsOf, hitem₁, fieldsOf]
      split
      · rename_i hcond
        obtain ⟨hsp, hu⟩ := hcond
        obtain ⟨q', hq', hr1, -⟩ := usable_some hu
        cases hq'
        have ha : (h₁.takeApart (.ptr q)).1 = h₁.remove q := by
          simp [takeApart, FlatVal.ptr, FlatVal.ptr?, hr1]
        rw [ha] at hc₃ hk₃ hg₃ hkn hview ⊢
        rw [show (FlatVal.ptr q).ptr?.getD 0 = q from rfl]
        have hrefs : ∀ r, refs r (spare :: R) = refs r R := fun r => by
          rw [refs_cons, refs_eq_zero (vs := [spare]) (by simp [hsp]), Nat.zero_add]
        obtain ⟨hc₄, hk₄, hg₄⟩ := close_ok (p := q) (kind := hd.kind)
          (pl := hd.payload (List.replicate hd.arity .unit)) (R := .ptr p :: R)
          (hc₃.of_refs fun r => by
            rw [refs_append, refs_replicate_unit, Nat.zero_add, refs_cons, refs_cons r _ (spare :: R),
              hrefs])
          (by rw [get_place_ne _ _ hqp, get_remove_self]) (hc₁.lt_next ht)
          (hd.payload_ok lt _) (hd.children_payload _)
        refine ⟨hc₄.of_refs fun r => refs_move r _ [_] _, ownList_of_get
          ((get_place_ne _ _ (Ne.symm hqp)).trans hg₃) rfl rfl, fun w hw => ?_,
          (hkn.right.mono fun _ => List.mem_cons_of_mem _).trans
            (hk₄.right.mono fun _ => List.mem_cons_of_mem _), fun n ds hds => ?_⟩
        · rw [fieldsOf_ptr hg₄, hd.children_payload] at hw
          rw [List.eq_of_mem_replicate hw]
          rfl
        · rw [hk₄.right (.ptr p) List.mem_cons_self]
          exact hview n ds hds
      · refine ⟨hc₃, ownList_of_get hg₃ rfl rfl, hb.congr ?_,
          hkn.right.mono fun _ => List.mem_cons_of_mem _, hview⟩
        refine (payloadOf_congr fun r hr => get_place_ne _ _ fun (e : r = p) =>
          ptr_ne_of_owner hc h1 (v := spare) (by simp) (e ▸ hr)).trans ?_
        exact (payloadOf_within hw₂ (hc₂.live_root (by simp))).trans hspare₁

end FlatHeap

end Flick.FlatHeap
