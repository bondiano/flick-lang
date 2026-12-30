import Formal.Revision.Compared

/-!
# A pair that the compiler compared

`FormalCert/Gen/Revision.lean` has pairs of functions as the compiler reads them. `Source` is one
of them, with the names that the compiler gives: a data type that the types of the function do not
reach gets one of its revision, and a parameter that the source does not name gets one too.

`Pair.check` decides `Comparable` and `Separate` for such a pair (`Pair.comparable`,
`Pair.separate`), so neither is assumed of it. An answer of `false` says nothing.
-/

namespace Flick.Contract

/-! ## Names for data types -/

/-- The names of each pair change places. -/
def swaps : List (Name × Name) → Name → Name
  | [], d => d
  | (a, b) :: rest, d => swaps rest (if d = a then b else if d = b then a else d)

theorem swaps_inj : (names : List (Name × Name)) → ∀ d e, swaps names d = swaps names e → d = e
  | [], _, _, h => h
  | (a, b) :: rest, d, e, h => by
    have := swaps_inj rest _ _ h
    grind

/-- A table in which no name stands twice. -/
def distinctNames (names : List (Name × Name)) : Bool :=
  decide (names.map (·.1) ++ names.map (·.2)).Nodup

theorem swaps_other : {names : List (Name × Name)} → {d : Name} →
    d ∉ names.map (·.1) ++ names.map (·.2) → swaps names d = d
  | [], _, _ => rfl
  | (a, b) :: rest, d, h => by
    simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append, not_or] at h
    rw [swaps, ite_eq_right h.1, ite_eq_right h.2.2.1]
    exact swaps_other (by rw [List.mem_append, not_or]; exact ⟨h.2.1, h.2.2.2⟩)

/-- **Such a table is what it says**: each type gets the name that stands beside it. -/
theorem swaps_of_mem : {names : List (Name × Name)} → distinctNames names = true →
    ∀ {d n : Name}, (d, n) ∈ names → swaps names d = n
  | (a, b) :: rest, h, d, n, hd => by
    simp only [distinctNames, List.map_cons, List.cons_append, decide_eq_true_eq] at h
    have hb : b ∉ rest.map (·.1) ++ rest.map (·.2) := by grind
    have hrest : distinctNames rest = true := by
      simp only [distinctNames, decide_eq_true_eq]; grind
    rcases List.mem_cons.mp hd with heq | hd
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [swaps, ite_eq_left rfl]
      exact swaps_other hb
    · have hda : d ≠ a ∧ d ≠ b := by
        have : d ∈ rest.map (·.1) := List.mem_map_of_mem hd
        grind
      rw [swaps, ite_eq_right hda.1, ite_eq_right hda.2]
      exact swaps_of_mem hrest hd

/-- The data types in the fields of a type. -/
def Program.inFields (P : Program) (d : Name) : List Name :=
  match P.decl? d with
  | some decl => decl.ctors.flatMap fun c => Ty.datasAll c.2
  | none => []

/-- The data types that `found` reaches in as many steps. -/
def Program.reach (P : Program) : Nat → List Name → List Name
  | 0, found => found
  | n + 1, found => P.reach n (found ++ (found.flatMap P.inFields).filter fun d => d ∉ found)

/-- The data types that values of the types are made of. -/
def Program.reached (P : Program) (ts : List Ty) : List Name :=
  P.reach P.data.length (Ty.datasAll ts)

/-! ## The pair -/

/-- A function of one revision as the compiler has it. -/
structure Source where
  name : Name
  fn : Fn
  /-- The other functions with a contract that it reaches. -/
  others : List (Name × Fn)
  data : List (Name × Decl)
  /-- The definitions without a contract. -/
  code : List (Def × Term)
  /-- What the body and the clauses reach, each in front of those it names. -/
  reaches : List Def
  /-- Each data type with the name that its revision has for it. -/
  named : List (Name × Name)
  asked : List Name

def Source.program (s : Source) : Program where
  data := s.data
  defs := s.code
  fns := (s.name, s.fn) :: s.others

/-- The names in a statement. A data type that the types reach keeps its own. -/
def Source.apart (s : Source) (ts : List Ty) : Name → Name :=
  swaps (s.named.filter fun d => !(s.program.reached ts).contains d.1)

def Source.revised (s : Source) : Revised where
  program := s.program
  fn := s.fn
  defs := s.reaches
  ren := s.apart (s.fn.result :: s.fn.params.map (·.2))
  clauseRen := s.apart (s.fn.params.map (·.2))
  asked := s.asked

/-- Two functions that are compared, and the name of the result in a statement. -/
structure Pair where
  old : Source
  new : Source
  result : Name

/-! ## What is known of it -/

def Program.closedUnder (P : Program) (found : List Name) (ts : List Ty) : Bool :=
  (Ty.datasAll ts).all (· ∈ found) && found.all fun d => (P.inFields d).all (· ∈ found)

def Decl.has (d : Decl) (c : Name × List Ty) : Bool :=
  d.place.2.any fun e => c.1 == e.1 && Ty.beqs c.2 e.2

/-- The same constructors with the same fields, in any order. -/
def Decl.matches (d e : Decl) : Bool :=
  d.params.length == e.params.length && d.place.2.all e.has && e.place.2.all d.has

def Program.sameDecl (P Q : Program) (d : Name) : Bool :=
  match P.decl? d, Q.decl? d with
  | none, none => true
  | some decl, some decl' => decl.matches decl'
  | _, _ => false

def Program.distinct (P : Program) : Bool := P.data.all fun d => decide (d.2.ctors.map (·.1)).Nodup

def Revised.checkAsked (R : Revised) : Bool :=
  R.asked.length == R.names.length && decide R.asked.Nodup &&
    (R.fn.body :: R.fn.requires).all fun t =>
      (R.names.zip R.asked).all fun p => p.1 == p.2 || !t.vars.contains p.1

/-- The names for data types that the revision has in a declaration or in the type of a
function. -/
def Revised.typeNames (R : Revised) : List Name :=
  (R.program.data.flatMap fun d => d.2.ctors.flatMap fun c => Ty.datasAll c.2) ++
    (R.program.fns.flatMap fun f => Ty.datasAll (f.2.params.map (·.2)) ++ f.2.result.datas) ++
    (Ty.datasAll (R.fn.params.map (·.2)) ++ R.fn.result.datas)

/-- Whether each data type has a name of the revision, and all these names are different. -/
def Source.checkNames (s : Source) : Bool :=
  s.data.map (·.1) == s.named.map (·.1) && distinctNames s.named

/-- Whether the functions have one type and a statement keeps apart what it has to. -/
def Pair.check (p : Pair) : Bool :=
  let (old, new) := (p.old.revised, p.new.revised)
  let types := old.fn.params.map (·.2)
  let all := old.program.reached old.types
  let given := old.program.reached types
  (p.old.checkNames && p.new.checkNames) &&
  (decide (old.Free p.result) && decide (new.Free p.result)) &&
  old.fn.result.erase.beq new.fn.result.erase &&
  Ty.beqs (Ty.erases types) (Ty.erases (new.fn.params.map (·.2))) &&
  (old.program.closedUnder all old.types && old.program.closedUnder given types) &&
  all.all (old.program.sameDecl new.program) &&
  (decide old.names.Nodup && decide new.names.Nodup) &&
  (old.checkAsked && new.checkAsked) &&
  (old.program.distinct && new.program.distinct) &&
  (all.all fun d => old.ren d == d && new.ren d == d) &&
  (given.all fun d => old.clauseRen d == d && new.clauseRen d == d) &&
  (old.program.data.all fun d => given.contains d.1 ||
    !old.typeNames.contains (old.clauseRen d.1) && !new.typeNames.contains (old.clauseRen d.1)) &&
  new.program.data.all fun d => all.contains d.1 || !old.typeNames.contains (new.ren d.1)

variable {P Q : Program} {ts : List Ty} {d : Name}

theorem Program.mem_of_decl {decl : Decl} (h : P.decl? d = some decl) : (d, decl) ∈ P.data := by
  obtain ⟨l, r, h, -⟩ := List.lookup_eq_some_iff.mp h
  exact h ▸ by simp

theorem Program.mem_of_inFields {e : Name} (h : e ∈ P.inFields d) :
    ∃ decl, P.decl? d = some decl ∧ ∃ c ∈ decl.ctors, e ∈ Ty.datasAll c.2 := by
  unfold inFields at h
  split at h
  · next decl hd => exact ⟨decl, hd, List.mem_flatMap.mp h⟩
  · simp at h

theorem Program.reach_sound : (n : Nat) → {found : List Name} →
    (∀ d ∈ found, Reached P ts d) → ∀ d ∈ P.reach n found, Reached P ts d
  | 0, _, h => h
  | n + 1, _, h => reach_sound n fun d hd => by
    rcases List.mem_append.mp hd with hd | hd
    · exact h d hd
    · obtain ⟨e, he, hd⟩ := List.mem_flatMap.mp (List.mem_filter.mp hd).1
      obtain ⟨decl, hdecl, c, hc, hd⟩ := mem_of_inFields hd
      exact .field (h e he) hdecl hc hd

theorem Program.reached_sound (h : d ∈ P.reached ts) : Reached P ts d :=
  reach_sound _ (fun _ h => .named h) d h

theorem Program.closedUnder_mem {found : List Name} (h : P.closedUnder found ts = true)
    (hd : Reached P ts d) : d ∈ found := by
  simp only [closedUnder, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  induction hd with
  | named hd => exact h.1 _ hd
  | field _ hdecl hc he ih =>
    exact h.2 _ ih _ (by simp only [inFields, hdecl]; exact List.mem_flatMap.mpr ⟨_, hc, he⟩)

theorem Decl.has_sound {d : Decl} {c : Name × List Ty} (h : d.has c = true) : c ∈ d.place.2 := by
  obtain ⟨e, he, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact (Prod.ext h.1 (Ty.beqs_sound _ h.2) : c = e) ▸ he

theorem Program.sameDecl_sound (h : P.sameDecl Q d = true) :
    Option.Rel Decl.Same (P.decl? d) (Q.decl? d) := by
  unfold sameDecl at h
  split at h
  · next hp hq => rw [hp, hq]; exact .none
  · next hp hq =>
    rw [hp, hq]
    simp only [Decl.matches, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    exact .some ⟨h.1.1, fun c => ⟨fun hc => Decl.has_sound (h.1.2 c hc),
      fun hc => Decl.has_sound (h.2 c hc)⟩⟩
  · simp at h

theorem eq_of_nodup {α : Type} {k : Name} {a b : α} : {l : List (Name × α)} →
    (l.map (·.1)).Nodup → (k, a) ∈ l → (k, b) ∈ l → a = b
  | (e, c) :: l, h, ha, hb => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · exact (Prod.mk.inj ha).2.trans (Prod.mk.inj hb).2.symm
    · exact absurd (Prod.mk.inj ha).1 (h.1 _ hb)
    · exact absurd (Prod.mk.inj hb).1 (h.1 _ ha)
    · exact eq_of_nodup h.2 ha hb

theorem Program.distinct_sound (h : P.distinct = true) : P.Distinct := by
  intro d decl hd k ts us hts hus
  have hn := List.all_eq_true.mp h _ (mem_of_decl hd)
  simp only [decide_eq_true_eq] at hn
  exact eq_of_nodup hn hts hus

theorem Revised.checkAsked_sound {R : Revised} (h : R.checkAsked = true) : R.Asked := by
  simp only [checkAsked, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem Revised.Names.mem {R : Revised} (h : R.Names d) : d ∈ R.typeNames := by
  simp only [typeNames, List.mem_append, List.mem_flatMap]
  cases h with
  | field he hc hd => exact .inl (.inl ⟨_, Program.mem_of_decl he, _, hc, hd⟩)
  | fn hf hd =>
    obtain ⟨l, r, h, -⟩ := List.lookup_eq_some_iff.mp hf
    exact .inl (.inr ⟨(_, _), h ▸ List.mem_append_right _ (.head _), List.mem_append.mp hd⟩)
  | own hd => exact .inr (List.mem_append.mp hd)

theorem mem_of_declared (h : P.decl? d ≠ none) : ∃ decl, (d, decl) ∈ P.data := by
  obtain ⟨decl, h⟩ := Option.ne_none_iff_exists'.mp h
  exact ⟨decl, P.mem_of_decl h⟩

variable {p : Pair}

theorem Source.checkNames_sound {s : Source} (h : s.checkNames = true) {ts : List Ty} {d n : Name}
    (hd : (d, n) ∈ s.named) (hr : d ∉ s.program.reached ts) : s.apart ts d = n := by
  simp only [checkNames, Bool.and_eq_true] at h
  refine swaps_of_mem ?_ (List.mem_filter.mpr ⟨hd, by simpa using hr⟩)
  have := h.2
  simp only [distinctNames, decide_eq_true_eq] at this ⊢
  exact this.sublist (.append (List.filter_sublist.map _) (List.filter_sublist.map _))

theorem Pair.comparable (h : p.check = true) : Comparable p.old.revised p.new.revised := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hresult⟩, hparams⟩, hall, hgiven⟩, hdecl⟩, hnames⟩, hasked⟩, hdistinct⟩,
    hren⟩, hclause⟩, -⟩, -⟩ := h
  have hmem := fun d h => Program.closedUnder_mem (d := d) hall h
  have hmem' := fun d h => Program.closedUnder_mem (d := d) hgiven h
  exact {
    result := Ty.beq_sound _ hresult
    params := Ty.beqs_sound _ hparams
    decl := fun d hd => Program.sameDecl_sound (hdecl d (hmem d hd))
    names := hnames.1
    names' := hnames.2
    asked := Revised.checkAsked_sound hasked.1
    asked' := Revised.checkAsked_sound hasked.2
    distinct := Program.distinct_sound hdistinct.1
    distinct' := Program.distinct_sound hdistinct.2
    apart := swaps_inj _
    apartClauses := swaps_inj _
    apart' := swaps_inj _
    apartClauses' := swaps_inj _
    shared := fun d hd => (hren d (hmem d hd)).1
    shared' := fun d hd => (hren d (hmem d hd)).2
    sharedClauses := fun d hd => (hclause d (hmem' d hd)).1
    sharedClauses' := fun d hd => (hclause d (hmem' d hd)).2 }

theorem Pair.separate (h : p.check = true) : Separate p.old.revised p.new.revised := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  constructor
  · intro d hd
    obtain ⟨decl, hd⟩ := mem_of_declared hd
    exact (h.1.2 _ hd).imp Program.reached_sound fun hn =>
      ⟨fun h => hn.1 h.mem, fun h => hn.2 h.mem⟩
  · intro d hd
    obtain ⟨decl, hd⟩ := mem_of_declared hd
    exact (h.2 _ hd).imp Program.reached_sound fun hn h => hn h.mem

theorem Pair.free (h : p.check = true) :
    p.old.revised.Free p.result ∧ p.new.revised.Free p.result := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.2

end Flick.Contract
