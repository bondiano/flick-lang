import Formal.Revision.Contracts

/-!
# An accepted statement shows **guarantee**

The clauses of the statement are about the arguments and any result `r` of the type, not only one
that a body returns. The contract of the function says nothing of them there, so the checker is
asked of the `ensure` clauses of both revisions too (`Revised.givesUnder`).
-/

namespace Flick.Contract

open Flick.FixedWidth Flick.Refine Flick.Omega

variable {S : Program} {old new : Revised}

/-- **An accepted statement shows guarantee**, for clauses over the integers. `hadm'` is what the
checker shows of the new `ensure` clauses under the old `require` clauses, and `hadm` of the old
ones under both, each for any result. -/
theorem guarantee_of_statement {s : Fn} {data data' : List (Name × Decl)} {T T' : Name → Prop}
    (hT : Comparable old new)
    (hold : ∀ d ∈ Ty.datasAll old.withResult, T d) (hnew : ∀ d ∈ Ty.datasAll new.withResult, T' d)
    (hdata : Widens old.program data T) (hdata' : Widens new.program data' T')
    (hreq : Admitted old.program old.fn.toSpec)
    (hadm' : Admitted (new.program.withData data')
      (new.givesUnder (resultName old new) old.needs).toSpec)
    (hadm : Admitted (old.program.withData data) (old.givesUnder (resultName old new)
      (old.needs ++ new.gives (resultName old new))).toSpec)
    (hst : guaranteeStatement old new = some (S, s)) (hs : Meets S s) :
    Guarantee .exact old.program new.program old.fn.toSpec new.fn.toSpec := by
  intro vals v hallows hv hpromises
  obtain ⟨rfl, rfl, hrefs⟩ := asked_eq hst
  generalize hr : resultName old new = r at *
  have hfresh : ∀ x, _ → x ≠ r := fun x h => Nat.ne_of_lt (hr ▸ lt_resultName (x := x) h)
  have hshares : ∀ {ts : List Ty}, (∀ d, Reached old.program ts d →
      Reached old.program old.types d) → Shares old.program
      (merged old.program new.program old.ren old.clauseRen new.ren) (Reached old.program ts) :=
    fun hts => merged_shares hT.apart fun d h => hT.shared d (hts d h)
  obtain ⟨m, hm⟩ := HasTys.marked (hshares fun _ h => h.param) vals _ (fun _ h => .named h)
    hallows.1
  obtain ⟨mr, hmr⟩ := HasTy.marked (hshares fun _ h => h) v old.fn.result (fun d h => .named (by
    simp only [Revised.types, Ty.datasAll, List.mem_append]; exact .inl h)) hv
  have hln : old.names.length = (old.fn.params.map (·.2)).length := by simp [Revised.names]
  have hlen : new.names.length = old.names.length := by simpa [Revised.names] using hT.length
  have hlv : old.names.length = vals.length := hln.trans hallows.1.length.symm
  have hvals : ∀ f, (m f).length = old.names.length := fun f =>
    (hm.typed f).length.trans hln.symm
  let m' : (Val → Val) → List Val := fun f => m f ++ [mr f]
  have hid : m' id = vals ++ [v] := by simp only [m', hm.same, hmr.same]
  have hty : HasTys old.program (m' .standIn) old.withResult := .snoc (hmr.typed _) (hm.typed _)
  have hty' : HasTys new.program (m' .standIn) new.withResult :=
    .snoc (HasTy.same hT.sameTypes _ _ hT.result (fun _ h => .named (by
        simp only [Revised.types, Ty.datasAll, List.mem_append]; exact .inl h)) (hmr.typed _))
      (HasTys.same hT.sameTypes _ _ hT.params (fun _ h => (Reached.named h).param) (hm.typed _))
  have hxs : ∀ {xs : List Name}, xs.Nodup → (∀ x ∈ xs, x ≠ r) → (xs ++ [r]).Nodup :=
    fun h h' => List.nodup_append.mpr ⟨h, by simp, fun x hx y hy => by
      rw [List.mem_singleton.mp hy]; exact h' x hx⟩
  have hxs₁ := hxs hT.names fun x hx => hfresh x (.inl hx)
  have hxs₂ := hxs hT.names' fun x hx => hfresh x (.inr (.inl hx))
  -- the clauses
  have hneeds : ∀ c ∈ old.needs, c.names.length ≤ old.names.length ∧ c.Fits m' := by
    intro c hc
    have href := hrefs c (by simp [hc])
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨Nat.le_refl _, .of_keeps hT.apartClauses hT.sharedClauses href fun hC => ?_⟩
    simp only [m', List.take_left' (hvals _)]
    exact hm.image hC
  have hgives : ∀ {R : Revised}, (∀ d e, R.ren d = R.ren e → d = e) →
      (∀ d, Reached old.program old.types d → R.ren d = d) →
      R.names.length = old.names.length →
      ∀ c ∈ R.gives r, (c.side.close c.ren c.term).refs = [] →
        c.names.length = old.names.length + 1 ∧ c.Fits m' := by
    intro R hinj hshared hl c hc href
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨by simp [hl], .of_keeps hinj hshared href fun hC => .take _ ?_⟩
    exact (hm.image ⟨hC.tuple, fun d k n h => hC.data d k n h.param⟩).snoc (hmr.image hC)
  have hall : ∀ c ∈ (old.needs ++ new.gives r) ++ old.gives r,
      c.names.length ≤ old.names.length + 1 ∧ c.Fits m' := by
    intro c hc
    have href := hrefs c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact ⟨Nat.le_succ_of_le (hneeds c hc).1, (hneeds c hc).2⟩
      · have := hgives hT.apart' hT.shared' hlen c hc href
        exact ⟨Nat.le_of_eq this.1, this.2⟩
    · have := hgives hT.apart hT.shared rfl c hc href
      exact ⟨Nat.le_of_eq this.1, this.2⟩
  have hdecided : ∀ before c after,
      (old.needs ++ new.gives r) ++ old.gives r = before ++ c :: after →
      (∀ q ∈ before, q.Holds .strict (m' .standIn)) → c.Decided (m' .standIn) :=
    forall_split
      (forall_split
        (fun before c after heq => hreq.decided_alone (by
          simp only [m', List.take_left' (hvals _)]; exact hm.typed _) heq)
        (fun before c after heq hb => hadm'.decided hxs₂
          (by simp [Revised.withResult, Revised.names])
          (HasTys.same hdata'.same _ _ rfl hnew hty')
          (fun c hc => by simpa [hlen] using (hall c (by simp [hc])).1)
          (fun c hc => (hall c (by simp [hc])).2)
          (fun c hc => hb c (List.mem_append_left _ hc)) heq
          (fun c hc => hb c (List.mem_append_right _ hc))))
      (fun before c after heq hb => hadm.decided hxs₁ (by simp [Revised.withResult, Revised.names])
        (HasTys.same hdata.same _ _ rfl hold hty)
        (fun c hc => by simpa using (hall c (List.mem_append_left _ hc)).1)
        (fun c hc => (hall c (List.mem_append_left _ hc)).2)
        (fun c hc => hb c (List.mem_append_left _ hc)) heq
        (fun c hc => hb c (List.mem_append_right _ hc)))
  have hints : HasTys (merged old.program new.program old.ren old.clauseRen new.ren)
      (m' fun _ => .int 0) (Ty.atInts old.withResult) := by
    rw [Revised.withResult, Ty.atInts_snoc]
    have h0 : ∀ _ : Val, inRange 32 true 0 := fun _ => by decide
    exact .snoc (hmr.ints h0 (Ty.atInt_is _)) (hm.ints h0 (Ty.atInts_is _))
  have hshown := claims_follow hs hxs₁
    (by rw [← (Ty.atInts_is _).length]; simp [Revised.withResult, Revised.names])
    (fun c hc => by simpa using (hall c hc).1) hints (fun c hc => (hall c hc).2) hdecided
    (by
      rw [hid]
      intro c hc
      rcases List.mem_append.mp hc with hc | hc <;> obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      · have := hallows.2 t ht
        simp only [Claim.Holds, HoldsWith]
        rw [bindAll_take, List.take_left' hlv.symm]
        exact this
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
        exact (gives_holds (hlen.trans hlv) fun h =>
          hfresh r (.inr (.inr (.inr ⟨e, he, h⟩))) rfl).mpr (hpromises e he))
  intro e he
  have := hshown _ (List.mem_map_of_mem (List.mem_map_of_mem he))
  rw [hid] at this
  exact (gives_holds hlv fun h => hfresh r (.inr (.inr (.inl ⟨e, he, h⟩))) rfl).mp this

end Flick.Contract
