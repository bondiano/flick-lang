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
theorem guarantee_of_statement {s : Fn} {r : Name} (hT : Comparable old new)
    (hsep : Separate old new) (hr : old.Free r) (hr' : new.Free r)
    (hreq : Admitted old.program old.fn.toSpec)
    (hadm' : Admitted (new.program.assuming old.needs) (new.givesUnder r old.needs).toSpec)
    (hadm : Admitted (old.program.assuming (old.needs ++ new.gives r))
      (old.givesUnder r (old.needs ++ new.gives r)).toSpec)
    (hst : guaranteeStatement r old new = some (S, s)) (hs : Meets S s) :
    Guarantee .exact old.program new.program old.fn.toSpec new.fn.toSpec := by
  intro vals v hallows hv hpromises
  obtain ⟨⟨first, hfirst, hS⟩, rfl, hrefs⟩ := asked_eq hst
  rw [Revised.gives_part hfirst] at hS
  have hold := hsep.apart_old hT (r := r)
  have hnew := hsep.apart_new hT
  have hshares : ∀ {ts : List Ty}, (∀ d, Reached old.program ts d →
      Reached old.program old.types d) → Shares old.program S (Reached old.program ts) :=
    fun hts => hS ▸ declaring_shares hT.apart (fun d h => hT.shared d (hts d h))
      fun _ _ h hdecl _ hc _ he => .field h hdecl hc he
  obtain ⟨m, hm⟩ := HasTys.marked (hshares fun _ h => h.param) vals _ (fun _ h => .named h)
    hallows.1
  obtain ⟨mr, hmr⟩ := HasTy.marked (hshares fun _ h => h) v old.fn.result (fun d h => .named (by
    simp only [Revised.types, Ty.datasAll, List.mem_append]; exact .inl h)) hv
  have hln : old.names.length = (old.fn.params.map (·.2)).length := by simp [Revised.names]
  have hlen := hT.length_names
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
  have hxs : ∀ {xs : List Name}, xs.Nodup → r ∉ xs → (xs ++ [r]).Nodup :=
    fun h h' => List.nodup_append.mpr ⟨h, by simp, fun x hx y hy => by
      rw [List.mem_singleton.mp hy]; exact fun h => h' (h ▸ hx)⟩
  have hpre : ∀ (R : Revised), R.names.Nodup → R.Free r →
      ((R.fn.params ++ [(r, R.fn.result)]).map (·.1)).Nodup := fun R h h' => by
    rw [List.map_append]; exact hxs h fun hx => h'.1 (List.mem_append_left _ hx)
  have hpar : ∀ (R : Revised), (R.params ++ [(r, R.fn.result.atInt)]).map (·.1) =
      (R.fn.params ++ [(r, R.fn.result)]).map (·.1) := fun R => by
    simp only [List.map_append, R.params_names]; rfl
  have hpre' : ∀ (R : Revised), (R.fn.params ++ [(r, R.fn.result)]).map (·.2) = R.withResult :=
    fun R => by simp [Revised.withResult]
  have hplen : ∀ (R : Revised), (R.fn.params ++ [(r, R.fn.result)]).length = R.names.length + 1 :=
    fun R => by simp [Revised.names]
  -- the clauses
  have hneeds : ∀ c ∈ old.needs, c.params.length ≤ old.names.length ∧ c.Fits m' := by
    intro c hc
    have href := hrefs c (by simp [hc])
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨Nat.le_of_eq old.params_length, .of_keeps hT.apartClauses hT.sharedClauses href
      fun hC => ?_⟩
    simp only [Claim.names, old.params_names, m', List.take_left' (hvals _)]
    exact hm.image hC
  have hgives : ∀ {R : Revised}, (∀ d e, R.ren d = R.ren e → d = e) →
      (∀ d, Reached old.program old.types d → R.ren d = d) →
      R.names.length = old.names.length →
      ∀ c ∈ R.gives r, (c.side.close c.ren c.term).refs = [] →
        c.params.length = old.names.length + 1 ∧ c.Fits m' := by
    intro R hinj hshared hl c hc href
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨by simp [R.params_length, hl], .of_keeps hinj hshared href fun hC => .take _ ?_⟩
    exact (hm.image ⟨hC.tuple, fun d k n h => hC.data d k n h.param⟩).snoc (hmr.image hC)
  have hall : ∀ c ∈ (old.needs ++ new.gives r) ++ old.gives r,
      c.params.length ≤ old.names.length + 1 ∧ c.Fits m' := by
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
        (fun before c after heq hb => hadm'.decided (hpre new hT.names' hr') (hpar new)
          (by
            rw [hpre']
            exact HasTys.same hnew.widens.same _ _ rfl (fun d hd => hnew d (.own (by
              rwa [Revised.withResult, Ty.datasAll_snoc] at hd))) hty')
          (fun c hc => by simpa [hplen, hlen] using (hall c (by simp [hc])).1)
          (fun c hc => (hall c (by simp [hc])).2)
          (fun c hc => hb c (List.mem_append_left _ hc)) heq
          (fun c hc => hb c (List.mem_append_right _ hc))))
      (fun before c after heq hb => hadm.decided (hpre old hT.names hr) (hpar old)
        (by
          rw [hpre']
          exact HasTys.same hold.widens.same _ _ rfl (fun d hd => hold d (.own (by
            rwa [Revised.withResult, Ty.datasAll_snoc] at hd))) hty)
        (fun c hc => by simpa [hplen] using (hall c (List.mem_append_left _ hc)).1)
        (fun c hc => (hall c (List.mem_append_left _ hc)).2)
        (fun c hc => hb c (List.mem_append_left _ hc)) heq
        (fun c hc => hb c (List.mem_append_right _ hc)))
  have hints : HasTys S (m' fun _ => .int 0) (Ty.atInts old.withResult) := by
    rw [Revised.withResult, Ty.atInts_snoc]
    have h0 : ∀ _ : Val, inRange 32 true 0 := fun _ => by decide
    exact .snoc (hmr.ints h0 (Ty.atInt_is _)) (hm.ints h0 (Ty.atInts_is _))
  have hl : (old.asked ++ [r]).length = (Ty.atInts old.withResult).length := by
    simp [Ty.atInts_length, Revised.withResult, hT.asked.length, Revised.names]
  have hshown := claims_follow hs
    (by
      rw [List.map_fst_zip (Nat.le_of_eq hl)]
      exact hxs hT.asked.nodup fun hx => hr.1 (List.mem_append_right _ hx))
    (fun c hc => by
      rw [List.length_zip, ← hl, Nat.min_self]
      simpa [hT.asked.length] using (hall c hc).1)
    (by rw [List.map_snd_zip (Nat.le_of_eq hl.symm)]; exact hints)
    (fun c hc => (hall c hc).2) hdecided
    (by
      rw [hid]
      intro c hc
      rcases List.mem_append.mp hc with hc | hc <;> obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      · have := hallows.2 t ht
        simp only [Claim.Holds, Claim.names, old.params_names, HoldsWith]
        rw [bindAll_take, List.take_left' hlv.symm]
        exact this
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
        exact (gives_holds (hlen.trans hlv) (hr'.2 e he)).mpr (hpromises e he))
  intro e he
  have := hshown _ (List.mem_map_of_mem (List.mem_map_of_mem he))
  rw [hid] at this
  exact (gives_holds hlv (hr.2 e he)).mp this

end Flick.Contract
