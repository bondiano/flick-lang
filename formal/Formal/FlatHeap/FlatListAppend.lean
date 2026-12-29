import Formal.FlatHeap.FlatListEdits

/-!
# Appending Flat Lists (`Formal.FlatHeap.FlatListAppend`)

`append_ok`: the result of an append stands for the items of the first list and
then those of the second, whichever layouts the two have and whoever else has
them. The counts stay exact, whether the words are moved or copied, and the
owners of all other values see the same data as before.
-/

namespace Flick.FlatHeap

open Flick.MemoryMachine

namespace FlatHeap

variable {lt : Nat} {h : FlatHeap} {R : List FlatVal}

theorem extended_children (pl : FlatPayload) (m : Nat) (more : List FlatVal) :
    (pl.extended lt m more).children = pl.children ++ more := by
  cases pl <;> rfl

/-- The words after those of the list at `p` are in the result, in place or in
a new list, and nothing else changes. -/
private theorem extend_ok {p m : Nat} {s : FlatSlot} {more : List FlatVal}
    (hc : Counted lt h (.ptr p :: (more ++ R))) (hs : h.get p = some s)
    (hok : (s.payload.extended lt m more).Ok lt) :
    Counted lt (h.extend lt p m more).1 ((h.extend lt p m more).2 :: R) ∧
    Keeps lt h (h.extend lt p m more).1 (s.payload.children ++ (more ++ R)) ∧
    ∃ q kind, (h.extend lt p m more).2 = .ptr q ∧
      (h.extend lt p m more).1.get q = some ⟨kind, 1, s.payload.extended lt m more⟩ := by
  obtain ⟨hc₁, hw₁, hn₁⟩ := takeApart_counted hc
  have hk₁ := takeApart_keeps hc
  rw [fieldsOf_ptr hs] at hc₁ hk₁
  have hc₁' : Counted lt (h.takeApart (.ptr p)).1 ((s.payload.children ++ more) ++ R) := by
    rw [List.append_assoc]; exact hc₁
  simp only [extend, hs]
  split
  · rename_i h1
    have hfree : (h.takeApart (.ptr p)).1.get p = none := by
      rw [show (h.takeApart (.ptr p)).1 = h.remove p by
        simp [takeApart, FlatVal.ptr, FlatVal.ptr?, rcOf_eq hs, h1]]
      exact get_remove_self h p
    obtain ⟨hc₂, hk₂, hg⟩ := close_ok (kind := s.kind) hc₁' hfree
      (by rw [hn₁]; exact hc.lt_next hs) hok (extended_children _ m more)
    rw [List.append_assoc] at hk₂
    exact ⟨hc₂, hk₁.trans hk₂, p, s.kind, rfl, hg⟩
  · have hk₂ := alloc_keeps (kind := s.kind) hc₁' hok (extended_children _ m more)
    exact ⟨alloc_counted hc₁' hok (extended_children _ m more),
      hk₁.trans fun v hv n => hk₂ n v (hc₁.live_root hv), _, s.kind, rfl, get_alloc_self _ _ _⟩

/-- `append` for two lists that can follow each other as they are. -/
private theorem join_ok {p r : Nat} (hc : Counted lt h (.ptr p :: .ptr r :: R))
    (hp : h.IsList lt p) (hr : h.IsList lt r) (hj : h.joinable lt p r = true) :
    let t := h.takeTail p r
    let out := t.1.extend lt p (h.lenOf (.ptr r)) t.2
    Counted lt out.1 (out.2 :: R) ∧ Keeps lt h out.1 R ∧
    ∀ n ds es, h.view lt (n + 1) (.ptr p) = .list ds → h.view lt (n + 1) (.ptr r) = .list es →
      out.1.view lt (n + 1) out.2 = .list (ds ++ es) := by
  intro t out
  obtain ⟨s, hs, hsp⟩ := hp
  obtain ⟨u, hu, hup⟩ := hr
  have hc' : Counted lt h (.ptr r :: (.ptr p :: R)) := hc.of_refs fun q => refs_move q _ [_] _
  obtain ⟨hc₁, hw₁, -⟩ := takeApart_counted hc'
  have hk₁ := takeApart_keeps hc'
  rw [fieldsOf_ptr hu] at hc₁ hk₁
  have swap : ∀ {h' : FlatHeap} {more : List FlatVal}, Counted lt h' (more ++ (.ptr p :: R)) →
      Counted lt h' (.ptr p :: (more ++ R)) := fun hc => hc.of_refs fun q => (refs_move q _ _ _).symm
  -- the list at `p` is still there, with the same words, and they mean the same
  have stays : ∀ {h' : FlatHeap} {more : List FlatVal}, Within h' h →
      Counted lt h' (.ptr p :: (more ++ R)) → ∃ s', h'.get p = some s' ∧ s'.payload = s.payload ∧
        Keeps lt h h' s.payload.children := fun hw hc₂ => by
    obtain ⟨s', hs'⟩ := hc₂.live_root List.mem_cons_self p rfl
    obtain ⟨s'', hs'', he⟩ := hw p s' hs'
    rw [hs] at hs''
    cases hs''
    exact ⟨s', hs', he, hc.keeps_within hc₂ hw (fun v hv => hc.live_child hs hv)
      fun v hv => hc₂.live_child hs' (he ▸ hv)⟩
  rcases hsp with ⟨hd, k, ws, hsp⟩ | ⟨ord, items, lay, hsp⟩
  · obtain ⟨hok, hwl⟩ : (FlatPayload.flatList hd k ws).Ok lt := hsp ▸ hc.lists p s hs
    rcases hup with ⟨hd', m, us, hup⟩ | ⟨ord, items, lay, hup⟩
    · -- two flat lists with the same header
      obtain ⟨-, hul⟩ : (FlatPayload.flatList hd' m us).Ok lt := hup ▸ hc.lists r u hu
      obtain rfl : hd = hd' := by simpa [joinable, payloadOf_ptr hs, payloadOf_ptr hu, hsp, hup] using hj
      have ht : t = ((h.takeApart (.ptr r)).1, us) := by
        refine Prod.ext ?_ ?_ <;>
          simp only [t, takeTail, payloadOf_ptr hs, payloadOf_ptr hu, hsp, hup, takeApart_snd,
            fieldsOf_ptr hu, FlatPayload.children]
      have hlen : h.lenOf (.ptr r) = m := by simp [lenOf, payloadOf_ptr hu, hup, FlatPayload.len]
      rw [hup] at hc₁ hk₁
      simp only [FlatPayload.children] at hc₁ hk₁
      simp only [out, ht, hlen]
      obtain ⟨s', hs', he, hkp⟩ := stays hw₁ (swap hc₁)
      obtain ⟨hc₂, hk₂, q, kind, hq, hg⟩ := extend_ok (m := m) (swap hc₁) hs' (by
        rw [he, hsp]
        exact ⟨hok, by simp only [List.length_append, hwl, hul, Nat.add_mul]⟩)
      rw [he] at hk₂ hg
      rw [hsp] at hkp hk₂ hg
      have hkw : Keeps lt h _ (ws ++ us) := (hkp.append hk₁.left).trans
        (hk₂.mono fun v hv => by
          rw [← List.append_assoc]; exact List.mem_append_left _ hv)
      refine ⟨hc₂, (hk₁.right.mono fun _ => List.mem_cons_of_mem _).trans hk₂.right.right,
        fun n ds es hds hes => ?_⟩
      rw [view_flat hs hsp] at hds
      rw [view_flat hu hup] at hes
      cases hds
      cases hes
      rw [hq, view_flat hg rfl, List.map_congr_left fun fs hfs =>
        itemData_keeps (hkw.mono (mem_of_mem_chunks hfs)) hd n, chunks_append hwl, List.map_append]
    · -- the objects of the second list are taken apart
      have hfit : ∀ v ∈ items, h.headerOf lt v = some hd := by
        simpa [joinable, payloadOf_ptr hs, payloadOf_ptr hu, hsp, hup, fieldsOf_ptr hu,
          FlatPayload.children] using hj
      rw [hup] at hc₁ hk₁
      simp only [FlatPayload.children] at hc₁ hk₁
      obtain ⟨he₂, hc₂, hk₂, hw₂, -⟩ := takeApartAll_ok hc₁
      have hf : items.map (h.takeApart (.ptr r)).1.fieldsOf = items.map h.fieldsOf :=
        List.map_congr_left fun v hv => fieldsOf_within hw₁ (hc₁.live_root (by simp [hv]))
      rw [hf] at he₂ hc₂ hk₂
      have ht : t = (((h.takeApart (.ptr r)).1.takeApartAll items).1,
          (items.map h.fieldsOf).flatten) := by
        refine Prod.ext ?_ ?_ <;>
          simp only [t, takeTail, payloadOf_ptr hs, payloadOf_ptr hu, hsp, hup, takeApart_snd,
            fieldsOf_ptr hu, FlatPayload.children, he₂]
      have hlen : h.lenOf (.ptr r) = items.length := by
        simp [lenOf, payloadOf_ptr hu, hup, FlatPayload.len, FlatPayload.children]
      have hfl : ∀ fs ∈ items.map h.fieldsOf, fs.length = hd.arity := fun fs hfs => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hfs
        exact (headerOf_some (hfit v hv)).choose_spec.choose_spec.2.2.2.1
      simp only [out, ht, hlen]
      obtain ⟨s', hs', he, hkp⟩ := stays (hw₂.trans hw₁) (swap hc₂)
      obtain ⟨hc₃, hk₃, q, kind, hq, hg⟩ := extend_ok (m := items.length) (swap hc₂) hs' (by
        rw [he, hsp]
        exact ⟨hok, by simp only [List.length_append, hwl, flatten_length hfl, List.length_map,
          Nat.add_mul]⟩)
      rw [he] at hk₃ hg
      rw [hsp] at hkp hk₃ hg
      have hkf : Keeps lt h ((h.takeApart (.ptr r)).1.takeApartAll items).1
          (items.map h.fieldsOf).flatten := by
        refine hc.keeps_within hc₂ (hw₂.trans hw₁) (fun w hw => ?_)
          fun w hw => hc₂.live_root (List.mem_append_left _ hw)
        obtain ⟨_, hfs, hw⟩ := List.mem_flatten.mp hw
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hfs
        exact hc.live_field hw
      have hkw : Keeps lt h _ (ws ++ (items.map h.fieldsOf).flatten) := (hkp.append hkf).trans
        (hk₃.mono fun v hv => by
          rw [← List.append_assoc]; exact List.mem_append_left _ hv)
      refine ⟨hc₃, ((hk₁.right.trans hk₂.right).mono fun _ => List.mem_cons_of_mem _).trans
        hk₃.right.right, fun n ds es hds hes => ?_⟩
      rw [view_flat hs hsp] at hds
      rw [view_ordinary hu hup] at hes
      cases hds
      cases hes
      have hch := chunks_flatten hfl
      rw [List.length_map] at hch
      rw [hq, view_flat hg rfl, List.map_congr_left fun fs hfs =>
          itemData_keeps (hkw.mono (mem_of_mem_chunks hfs)) hd n, chunks_append hwl,
        List.map_append, hch, List.map_map]
      exact congrArg (Data.list <| _ ++ ·)
        (List.map_congr_left fun v hv => (view_fitting (hfit v hv) n).symm)
  · -- two ordinary lists
    rcases hup with ⟨hd', m, us, hup⟩ | ⟨ord', items', lay', hup⟩
    · simp [joinable, payloadOf_ptr hs, payloadOf_ptr hu, hsp, hup] at hj
    · have ht : t = ((h.takeApart (.ptr r)).1, items') := by
        refine Prod.ext ?_ ?_ <;>
          simp only [t, takeTail, payloadOf_ptr hs, payloadOf_ptr hu, hsp, hup, takeApart_snd,
            fieldsOf_ptr hu, FlatPayload.children]
      rw [hup] at hc₁ hk₁
      simp only [FlatPayload.children] at hc₁ hk₁
      simp only [out, ht]
      obtain ⟨s', hs', he, hkp⟩ := stays hw₁ (swap hc₁)
      obtain ⟨hc₂, hk₂, q, kind, hq, hg⟩ := extend_ok (m := h.lenOf (.ptr r)) (swap hc₁) hs' (by
        rw [he, hsp]; exact ordList_ok lt _)
      rw [he] at hk₂ hg
      rw [hsp] at hkp hk₂ hg
      have hkw : Keeps lt h _ (items ++ items') := (hkp.append hk₁.left).trans
        (hk₂.mono fun v hv => by
          rw [← List.append_assoc]; exact List.mem_append_left _ hv)
      refine ⟨hc₂, (hk₁.right.mono fun _ => List.mem_cons_of_mem _).trans hk₂.right.right,
        fun n ds es hds hes => ?_⟩
      rw [view_ordinary hs hsp] at hds
      rw [view_ordinary hu hup] at hes
      cases hds
      cases hes
      rw [hq, view_ordinary hg rfl, ← List.map_append]
      exact congrArg Data.list (hkw.map n)

/-- **Appending.** Whoever appends gives up both lists and gets one that stands
for the items of the first and then those of the second. -/
theorem append_ok {p r : Nat} (hc : Counted lt h (.ptr p :: .ptr r :: R))
    (hp : h.IsList lt p) (hr : h.IsList lt r) :
    Counted lt (h.append lt p r).1 ((h.append lt p r).2 :: R) ∧
    Keeps lt h (h.append lt p r).1 R ∧
    ∀ n ds es, h.view lt (n + 1) (.ptr p) = .list ds → h.view lt (n + 1) (.ptr r) = .list es →
      (h.append lt p r).1.view lt (n + 1) (h.append lt p r).2 = .list (ds ++ es) := by
  have hc' : Counted lt h (.ptr r :: (.ptr p :: R)) := hc.of_refs fun q => refs_move q _ [_] _
  unfold append
  split
  · rename_i h0
    have hk := release_keeps (vs := [.ptr p]) hc
    refine ⟨(release_counted (vs := [.ptr p]) hc).1, hk.mono fun _ => List.mem_cons_of_mem _,
      fun n ds es hds hes => ?_⟩
    obtain ⟨ds', hds', hl⟩ := view_list hp n
    rw [hds] at hds'
    cases hds'
    rw [List.length_eq_zero_iff.mp (hl.trans h0), List.nil_append, hk _ List.mem_cons_self, hes]
  · split
    · rename_i h0
      have hk := release_keeps (vs := [.ptr r]) hc'
      refine ⟨(release_counted (vs := [.ptr r]) hc').1, hk.mono fun _ => List.mem_cons_of_mem _,
        fun n ds es hds hes => ?_⟩
      obtain ⟨es', hes', hl⟩ := view_list hr n
      rw [hes] at hes'
      cases hes'
      rw [List.length_eq_zero_iff.mp (hl.trans h0), List.append_nil, hk _ List.mem_cons_self, hds]
    · split
      · exact join_ok hc hp hr ‹_›
      · -- both lists get objects for their items first
        obtain ⟨hc₁, hv₁, hg₁, hb₁⟩ := boxItems_ok (p := p) hc
        obtain ⟨hc₂, hv₂, hg₂, hb₂⟩ := boxItems_ok (p := r) hc₁
        have ordinary : ∀ {h : FlatHeap} {R : List FlatVal} {q : Nat}, Counted lt h R →
            h.IsList lt q → ∃ s ord items lay, (h.boxItems lt q).get q = some s ∧
              s.payload = .tagged lt ord items lay ∧ items.length = h.lenOf (.ptr q) := by
          intro h R q hc hq
          obtain ⟨-, -, hg, hb⟩ := boxItems_ok (p := q) hc
          obtain ⟨s, hs, hsp⟩ := hq
          obtain ⟨s', hs', -⟩ := hg q s hs
          rcases hsp with ⟨hd, k, ws, hsp⟩ | ⟨ord, items, lay, hsp⟩
          · obtain ⟨items, hl, hpl⟩ := hb hd k ws (by rw [payloadOf_ptr hs, hsp])
            rw [payloadOf_ptr hs'] at hpl
            exact ⟨s', _, items, none, hs', Option.some.inj hpl, by
              simp [hl, lenOf, payloadOf_ptr hs, hsp, FlatPayload.len]⟩
          · have : h.boxItems lt q = h := by
              unfold boxItems
              rw [payloadOf_ptr hs, hsp]
            rw [this] at hs' ⊢
            exact ⟨s, ord, items, lay, hs, hsp, by
              simp [lenOf, payloadOf_ptr hs, hsp, FlatPayload.len, FlatPayload.children]⟩
        obtain ⟨s, ord, items, lay, hs, hsp, -⟩ := ordinary hc hp
        by_cases hpr : p = r
        · subst hpr
          rename_i hj
          obtain ⟨u, hu, ⟨hd, k, ws, hup⟩ | ⟨ord, items, lay, hup⟩⟩ := hp <;>
            simp [joinable, payloadOf_ptr hu, hup] at hj
        · obtain ⟨u, hu, hup⟩ := hr
          obtain ⟨u₁, hu₁, -, he⟩ := hg₁ r u hu
          obtain rfl := he (Ne.symm hpr)
          have hr₁ : (h.boxItems lt p).IsList lt r := ⟨u₁, hu₁, hup⟩
          obtain ⟨u₂, ord', items', lay', hu₂, hup₂, hl⟩ := ordinary hc₁ hr₁
          obtain ⟨s₂, hs₂, -, he₂⟩ := hg₂ p s hs
          obtain rfl := he₂ hpr
          have hlen : ((h.boxItems lt p).boxItems lt r).lenOf (.ptr r) = h.lenOf (.ptr r) := by
            rw [lenOf, payloadOf_ptr hu₂, hup₂]
            simp only [Option.map_some, Option.getD_some, FlatPayload.len, FlatPayload.children, hl,
              lenOf, payloadOf_ptr hu, payloadOf_ptr hu₁]
          obtain ⟨hc₃, hk₃, hv₃⟩ := join_ok hc₂ ⟨s₂, hs₂, .inr ⟨ord, items, lay, hsp⟩⟩
            ⟨u₂, hu₂, .inr ⟨ord', items', lay', hup₂⟩⟩
            (by simp [joinable, payloadOf_ptr hs₂, payloadOf_ptr hu₂, hsp, hup₂])
          rw [hlen] at hc₃ hk₃ hv₃
          have hv : ∀ v ∈ FlatVal.ptr p :: .ptr r :: R, ∀ n,
              ((h.boxItems lt p).boxItems lt r).view lt n v = h.view lt n v := fun v hm n =>
            (hv₂ n v (hc₁.live_root hm)).trans (hv₁ n v (hc.live_root hm))
          exact ⟨hc₃, Keeps.trans (fun v hm n => hv v (by simp [hm]) n) hk₃,
            fun n ds es hds hes => hv₃ n ds es (by rw [hv _ (by simp), hds])
              (by rw [hv _ (by simp), hes])⟩

end FlatHeap

end Flick.FlatHeap
