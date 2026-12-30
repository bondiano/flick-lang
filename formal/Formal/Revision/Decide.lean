import Formal.Revision.Equal
import Formal.Revision.Search
import Formal.Revision.Unchanged

/-!
# Deciding that a function is unchanged

The rule as the compiler runs it (`flick-core/src/project/comparison/identity.rs`): one name is
compared at a time, its definition, its contract and, for a data type, its declaration, and the
search goes on with all that these read. `unchanged_sound`: a function that it accepts is
unchanged.

The terms here do not say which types their parts have. The compiler compares those too, and
reads the types that they name, so it accepts less.
-/

namespace Flick.Contract

/-- What a definition can read: another, or a data type. -/
inductive Key where
  | code (d : Def)
  | type (d : Name)
  deriving DecidableEq, Repr

/-- The same clauses, each a function of the parameters. -/
def Spec.sameClauses (g g' : Spec) (cs ds : List Term) : Bool :=
  beqAll Term.beq (cs.map (Term.canon (g.params.map (·.1)).reverse))
    (ds.map (Term.canon (g'.params.map (·.1)).reverse))

def Spec.same (g g' : Spec) : Bool :=
  Ty.beqs (Ty.erases (g.params.map (·.2))) (Ty.erases (g'.params.map (·.2))) &&
    g.result.erase.beq g'.result.erase &&
    g.sameClauses g' g.requires g'.requires && g.sameClauses g' g.ensures g'.ensures

def Spec.reads (g : Spec) : List Key :=
  (Ty.datasAll (g.params.map (·.2)) ++ g.result.datas).map .type ++
    ((g.requires ++ g.ensures).flatMap Term.refs).map .code

/-- The contracts of one name: both have none, or the same. -/
def compareContracts (P Q : Program) : Def → Option (List Key)
  | .method _ | .operator _ => some []
  | .value f =>
    match P.fn? f, Q.fn? f with
    | none, none => some []
    | some g, some g' => if g.toSpec.same g'.toSpec then some g'.toSpec.reads else none
    | _, _ => none

def Decl.same (d e : Decl) : Bool :=
  d.place.1 == e.place.1 &&
    beqAll (fun a b => a.1 == b.1 && Ty.beqs a.2 b.2) d.place.2 e.place.2

/-- What `k` reads where both programs have the same under it, else `none`. -/
def compare (P Q : Program) : Key → Option (List Key)
  | .code d =>
    match P.code? d, Q.code? d with
    | some t, some u =>
      if (t.canon []).beq (u.canon []) then
        (compareContracts P Q d).map (u.refs.map .code ++ ·)
      else none
    | _, _ => none
  | .type d =>
    match P.decl? d, Q.decl? d with
    | none, none => some []
    | some old, some new =>
      if old.same new then some ((new.ctors.flatMap fun c => Ty.datasAll c.2).map .type) else none
    | _, _ => none

/-- Whether the function is the same in both programs with all that it reaches. -/
def unchanged (P Q : Program) (fuel : Nat) (d : Def) : Bool :=
  sameFrom (compare P Q) fuel [.code d] [.code d]

variable {P Q : Program}

theorem Decl.same_sound {d e : Decl} (h : d.same e = true) : d.place = e.place := by
  simp only [Decl.same, Bool.and_eq_true, beq_iff_eq] at h
  refine Prod.ext h.1 (beqAll_sound (fun a b h => ?_) _ h.2)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact Prod.ext h.1 (Ty.beqs_sound _ h.2)

theorem Spec.same_sound {S : Def → Prop} {T : Name → Prop} {g g' : Spec} (h : g.same g' = true)
    (hS : ∀ d, .code d ∈ g'.reads → S d) (hT : ∀ d, .type d ∈ g'.reads → T d) :
    SameContract S T g g' := by
  simp only [Spec.same, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hp, hr⟩, hreq⟩, hens⟩ := h
  refine SameContract.symm ⟨(Ty.beqs_sound _ hp).symm, (Ty.beq_sound _ hr).symm, fun d hd => ?_,
    ⟨(beqAll_sound (fun _ _ => Term.beq_sound _) _ hreq).symm, fun c hc d hd => hS d ?_⟩,
    ⟨(beqAll_sound (fun _ _ => Term.beq_sound _) _ hens).symm, fun c hc d hd => hS d ?_⟩⟩
  · exact hT d (List.mem_append_left _ (List.mem_map_of_mem hd))
  · exact List.mem_append_right _ (List.mem_map_of_mem
      (List.mem_flatMap.mpr ⟨c, List.mem_append_left _ hc, hd⟩))
  · exact List.mem_append_right _ (List.mem_map_of_mem
      (List.mem_flatMap.mpr ⟨c, List.mem_append_right _ hc, hd⟩))

/-- A set that is closed under what the comparison reads holds only what is unchanged. -/
theorem Unchanged.of_closed {S : Key → Prop}
    (h : ∀ k, S k → ∃ reads, compare P Q k = some reads ∧ ∀ r ∈ reads, S r) :
    Unchanged P Q (fun d => S (.code d)) (fun d => S (.type d)) := by
  have hcode : ∀ d, S (.code d) → ∃ t u rs, P.code? d = some t ∧ Q.code? d = some u ∧
      t.canon [] = u.canon [] ∧ (∀ e ∈ u.refs, S (.code e)) ∧
      compareContracts P Q d = some rs ∧ ∀ r ∈ rs, S r := by
    intro d hd
    obtain ⟨reads, hc, hr⟩ := h _ hd
    simp only [compare] at hc
    split at hc <;> try simp at hc
    next t u ht hu =>
    obtain ⟨hb, rs, hrs, rfl⟩ := hc
    exact ⟨t, u, rs, ht, hu, Term.beq_sound _ hb,
      fun e he => hr _ (List.mem_append_left _ (List.mem_map_of_mem he)), hrs,
      fun r hmem => hr r (List.mem_append_right _ hmem)⟩
  have htype : ∀ d, S (.type d) → (P.decl? d = none ∧ Q.decl? d = none) ∨
      ∃ old new, P.decl? d = some old ∧ Q.decl? d = some new ∧ old.place = new.place ∧
        ∀ c ∈ new.ctors, ∀ e ∈ Ty.datasAll c.2, S (.type e) := by
    intro d hd
    obtain ⟨reads, hc, hr⟩ := h _ hd
    simp only [compare] at hc
    split at hc
    · next hp hq => exact .inl ⟨hp, hq⟩
    · next old new hp hq =>
      split at hc <;> simp only [reduceCtorEq, Option.some.injEq] at hc
      next hs =>
      subst hc
      exact .inr ⟨old, new, hp, hq, Decl.same_sound hs, fun c hc e he =>
        hr _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨c, hc, he⟩))⟩
    · simp at hc
  refine ⟨fun d hd => ?_, fun d hd t ht => ?_, fun f hf => ?_, ⟨fun d hd => ?_,
    fun d old hd hold c hc e he => ?_⟩⟩
  · obtain ⟨t, _, _, ht, -⟩ := hcode d hd
    simp [ht]
  · obtain ⟨t', u, _, ht', hu, hc, hr, -⟩ := hcode d hd
    obtain rfl := Option.some.inj (ht.symm.trans ht')
    exact ⟨fun e he => hr e (by rwa [← Term.refs_canon [], ← hc, Term.refs_canon]), u, hu, hc⟩
  · obtain ⟨_, _, rs, -, -, -, -, hrs, hr⟩ := hcode _ hf
    simp only [compareContracts] at hrs
    split at hrs
    · next hp hq => exact .inl ⟨hp, hq⟩
    · next g g' hp hq =>
      split at hrs <;> simp only [reduceCtorEq, Option.some.injEq] at hrs
      next hs =>
      subst hrs
      exact .inr ⟨g, g', hp, hq, Spec.same_sound hs (fun d hd => hr _ hd) (fun d hd => hr _ hd)⟩
    · simp at hrs
  · rcases htype d hd with ⟨hp, hq⟩ | ⟨_, _, hp, hq, hs, -⟩
    · rw [hp, hq]; exact .none
    · rw [hp, hq]; exact .some (.of_place hs)
  · rcases htype d hd with ⟨hp, -⟩ | ⟨old', new, hp, -, hs, hr⟩
    · simp [hp] at hold
    · obtain rfl := Option.some.inj (hold.symm.trans hp)
      obtain ⟨-, us, hus, heq⟩ := Decl.ctor_same (.of_place hs) (k := c.1) (ts := c.2) hc
      exact hr _ hus e (by rwa [← Ty.datasAll_places new.params, ← heq, Ty.datasAll_places])

/-- **A function that the search accepts is unchanged.** -/
theorem unchanged_sound {fuel : Nat} {d : Def} (h : unchanged P Q fuel d = true) :
    ∃ S T, S d ∧ Unchanged P Q S T :=
  have ⟨S, hd, hS⟩ := sameFrom_closed h
  ⟨fun d => S (.code d), fun d => S (.type d), hd, .of_closed hS⟩

end Flick.Contract
