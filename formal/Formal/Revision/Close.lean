import Formal.Revision.Carry
import Formal.Revision.SameValue

/-!
# A body with its definitions in place

`closed.rs`: the definitions that a body reaches are closed one after another, each after those it
names, and then the body. A data type that is not in the type of the function gets a name of its
revision. `Term.close_closes` ties this to `Closes`, so that a run is carried over to the closed
body; `merged_shares` and `merged_distinct` are about the declarations that both revisions bring.
-/

namespace Flick.Contract

mutual
/-- The term with the code of `known` for each name, and other names for the constructors. -/
def Term.close (κ : Ctor → Ctor) (known : Def → Option Term) : Term → Term
  | .ref d => (known d).getD (.ref d)
  | .con c => .con (κ c)
  | .var x => .var x
  | .int n => .int n
  | .bool b => .bool b
  | .unit => .unit
  | .add a b => .add (a.close κ known) (b.close κ known)
  | .sub a b => .sub (a.close κ known) (b.close κ known)
  | .neg a => .neg (a.close κ known)
  | .cmp op a b => .cmp op (a.close κ known) (b.close κ known)
  | .boolEq e a b => .boolEq e (a.close κ known) (b.close κ known)
  | .tagEq e a b => .tagEq e (a.close κ known) (b.close κ known)
  | .and a b => .and (a.close κ known) (b.close κ known)
  | .or a b => .or (a.close κ known) (b.close κ known)
  | .not a => .not (a.close κ known)
  | .ite c t e => .ite (c.close κ known) (t.close κ known) (e.close κ known)
  | .lam x t => .lam x (t.close κ known)
  | .app f a first => .app (f.close κ known) (a.close κ known) first
  | .case s arms => .case (s.close κ known) (Term.closeArms κ known arms)
  | .bind x s t => .bind x (s.close κ known) (t.close κ known)
def Term.closeArms (κ : Ctor → Ctor) (known : Def → Option Term) :
    List (Pat × Term) → List (Pat × Term)
  | [] => []
  | (p, t) :: rest => (p.ren κ, t.close κ known) :: Term.closeArms κ known rest
end

/-- The definitions, each closed with those behind it in the list. One without code is left
out. -/
def Program.closeDefs (P : Program) (κ : Ctor → Ctor) : List Def → List (Def × Term)
  | [] => []
  | d :: ds =>
    let known := P.closeDefs κ ds
    match P.code? d with
    | some t => (d, t.close κ fun d => known.lookup d) :: known
    | none => known

variable {P : Program} {C : Change} {known : Def → Option Term}

mutual
/-- A closed term that names nothing any more. -/
theorem Term.close_closes (hk : C.keep = false)
    (h : ∀ d u, known d = some u → u.refs = [] → ∃ t, P.code? d = some t ∧ Closes P C t u) :
    (t : Term) → (t.close C.ctor known).refs = [] → Closes P C t (t.close C.ctor known)
  | .ref d, hr => by
    cases hd : known d with
    | none => simp [Term.close, hd, Term.refs] at hr
    | some u =>
      simp only [Term.close, hd, Option.getD_some] at hr ⊢
      obtain ⟨t, ht, hc⟩ := h d u hd hr
      exact .unfold hk ht hc
  | .var _, _ => .var
  | .int _, _ => .int
  | .bool _, _ => .bool
  | .unit, _ => .unit
  | .con _, _ => .con
  | .neg a, hr => .neg (a.close_closes hk h hr)
  | .not a, hr => .not (a.close_closes hk h hr)
  | .lam _ a, hr => .lam (a.close_closes hk h hr)
  | .add a b, hr => have hr := List.append_eq_nil_iff.mp hr
    .add (a.close_closes hk h hr.1) (b.close_closes hk h hr.2)
  | .sub a b, hr => have hr := List.append_eq_nil_iff.mp hr
    .sub (a.close_closes hk h hr.1) (b.close_closes hk h hr.2)
  | .cmp _ a b, hr => have hr := List.append_eq_nil_iff.mp hr
    .cmp (a.close_closes hk h hr.1) (b.close_closes hk h hr.2)
  | .boolEq _ a b, hr => have hr := List.append_eq_nil_iff.mp hr
    .boolEq (a.close_closes hk h hr.1) (b.close_closes hk h hr.2)
  | .tagEq _ a b, hr => have hr := List.append_eq_nil_iff.mp hr
    .tagEq (a.close_closes hk h hr.1) (b.close_closes hk h hr.2)
  | .and a b, hr => have hr := List.append_eq_nil_iff.mp hr
    .and (a.close_closes hk h hr.1) (b.close_closes hk h hr.2)
  | .or a b, hr => have hr := List.append_eq_nil_iff.mp hr
    .or (a.close_closes hk h hr.1) (b.close_closes hk h hr.2)
  | .app a b _, hr => have hr := List.append_eq_nil_iff.mp hr
    .app (a.close_closes hk h hr.1) (b.close_closes hk h hr.2)
  | .bind _ a b, hr => have hr := List.append_eq_nil_iff.mp hr
    .bind (a.close_closes hk h hr.1) (b.close_closes hk h hr.2)
  | .case a arms, hr => have hr := List.append_eq_nil_iff.mp hr
    .case (a.close_closes hk h hr.1) (Term.closeArms_closes hk h arms hr.2)
  | .ite c a b, hr =>
    have hr := List.append_eq_nil_iff.mp hr
    have hl := List.append_eq_nil_iff.mp hr.1
    .ite (c.close_closes hk h hl.1) (a.close_closes hk h hl.2) (b.close_closes hk h hr.2)
theorem Term.closeArms_closes (hk : C.keep = false)
    (h : ∀ d u, known d = some u → u.refs = [] → ∃ t, P.code? d = some t ∧ Closes P C t u) :
    (arms : List (Pat × Term)) → Term.refsArms (Term.closeArms C.ctor known arms) = [] →
    ClosesArms P C arms (Term.closeArms C.ctor known arms)
  | [], _ => .nil
  | (_, t) :: rest, hr => have hr := List.append_eq_nil_iff.mp hr
    .cons (t.close_closes hk h hr.1) (Term.closeArms_closes hk h rest hr.2)
end

theorem Program.closeDefs_closes (hk : C.keep = false) : (ds : List Def) → ∀ d u,
    (P.closeDefs C.ctor ds).lookup d = some u → u.refs = [] →
    ∃ t, P.code? d = some t ∧ Closes P C t u
  | [], _, _, h, _ => by simp [Program.closeDefs] at h
  | e :: ds, d, u, h, hr => by
    have ih := Program.closeDefs_closes hk ds
    simp only [Program.closeDefs] at h
    split at h
    · next t ht =>
      rw [List.lookup_cons] at h
      split at h
      · next hde =>
        obtain rfl := beq_iff_eq.mp hde
        obtain rfl := Option.some.inj h
        exact ⟨t, ht, t.close_closes hk ih hr⟩
      · exact ih d u h hr
    · exact ih d u h hr

/-! ## Data types -/

/-- A constructor of the type with another name. -/
def Ctor.ren (r : Name → Name) : Ctor → Ctor
  | .tuple n => .tuple n
  | .data d k n => .data (r d) k n

mutual
def Ty.ren (r : Name → Name) : Ty → Ty
  | .tuple ts => .tuple (Ty.rens r ts)
  | .data d ts => .data (r d) (Ty.rens r ts)
  | .fn a b => .fn (a.ren r) (b.ren r)
  | t => t
def Ty.rens (r : Name → Name) : List Ty → List Ty
  | [] => []
  | t :: ts => t.ren r :: Ty.rens r ts
end

def Decl.ren (r : Name → Name) (d : Decl) : Decl :=
  { d with ctors := d.ctors.map fun c => (c.1, Ty.rens r c.2) }

/-- The declarations with the names of the statement. -/
def renamed (r : Name → Name) (data : List (Name × Decl)) : List (Name × Decl) :=
  data.map fun d => (r d.1, d.2.ren r)

theorem Ctor.ren_inj {r : Name → Name} (hr : ∀ d e, r d = r e → d = e) (c d : Ctor)
    (h : c.ren r = d.ren r) : c = d := by
  cases c <;> cases d <;> simp_all [Ctor.ren]
  exact hr _ _ h.1

theorem Ctor.ren_arity (r : Name → Name) (c : Ctor) : (c.ren r).arity = c.arity := by
  cases c <;> rfl

mutual
theorem Ty.ren_same {r : Name → Name} : (t : Ty) → (∀ d ∈ t.datas, r d = d) → t.ren r = t
  | .int, _ | .bool, _ | .unit, _ | .refused, _ | .rigid _, _ => rfl
  | .tuple ts, h => by rw [Ty.ren, Ty.rens_same ts h]
  | .data d ts, h => by
    simp only [Ty.datas, List.mem_cons] at h
    rw [Ty.ren, h d (.inl rfl), Ty.rens_same ts fun e he => h e (.inr he)]
  | .fn a b, h => by
    simp only [Ty.datas, List.mem_append] at h
    rw [Ty.ren, a.ren_same fun e he => h e (.inl he), b.ren_same fun e he => h e (.inr he)]
theorem Ty.rens_same {r : Name → Name} : (ts : List Ty) → (∀ d ∈ Ty.datasAll ts, r d = d) →
    Ty.rens r ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.datasAll, List.mem_append] at h
    rw [Ty.rens, t.ren_same fun e he => h e (.inl he), Ty.rens_same ts fun e he => h e (.inr he)]
end

theorem lookup_renamed {r : Name → Name} (hr : ∀ d e, r d = r e → d = e) (d : Name) :
    (data : List (Name × Decl)) → (renamed r data).lookup (r d) = (data.lookup d).map (·.ren r)
  | [] => rfl
  | (e, decl) :: data => by
    have ih := lookup_renamed hr d data
    simp only [renamed, List.map_cons, List.lookup_cons] at ih ⊢
    by_cases h : d = e
    · subst h; simp
    · rw [show (r d == r e) = false by simpa using fun h' => h (hr d e h'),
        show (d == e) = false by simpa using h]
      exact ih

theorem of_lookup_renamed {r : Name → Name} (hr : ∀ d e, r d = r e → d = e) {e : Name}
    {decl : Decl} : (data : List (Name × Decl)) → (renamed r data).lookup e = some decl →
    ∃ d old, e = r d ∧ data.lookup d = some old ∧ decl = old.ren r
  | [], h => by simp [renamed] at h
  | (d, old) :: data, h => by
    by_cases hd : e = r d
    · subst hd
      rw [lookup_renamed hr] at h
      obtain ⟨old, h, h'⟩ := Option.map_eq_some_iff.mp h
      exact ⟨d, old, rfl, h, h'.symm⟩
    · simp only [renamed, List.map_cons, List.lookup_cons,
        show (e == r d) = false by simpa using hd] at h
      obtain ⟨d', old', rfl, h, h'⟩ := of_lookup_renamed hr data h
      have : (d' == d) = false := by simpa using fun h : d' = d => hd (h ▸ rfl)
      exact ⟨d', old', rfl, by simpa only [List.lookup_cons, this] using h, h'⟩

/-- The data types that values of the types are made of. -/
inductive Reached (P : Program) (ts : List Ty) : Name → Prop
  | named : d ∈ Ty.datasAll ts → Reached P ts d
  | field {decl : Decl} {c : Name × List Ty} : Reached P ts d → P.decl? d = some decl →
      c ∈ decl.ctors → e ∈ Ty.datasAll c.2 → Reached P ts e

theorem Reached.mono {ts us : List Ty} (h : ∀ d ∈ Ty.datasAll ts, d ∈ Ty.datasAll us) {d : Name}
    (hd : Reached P ts d) : Reached P us d := by
  induction hd with
  | named hd => exact .named (h _ hd)
  | field _ hdecl hc he ih => exact .field ih hdecl hc he

/-- The program of a statement: the declarations of the old revision with the names that its body
has, those with the names that its clauses have, and those of the new revision. -/
def merged (P Q : Program) (r c r' : Name → Name) : Program where
  data := renamed r P.data ++ (renamed c P.data ++ renamed r' Q.data)

variable {Q : Program} {r c r' : Name → Name} {ts : List Ty}

theorem merged_decl {d : Name} : (merged P Q r c r').decl? d = ((renamed r P.data).lookup d).or
    (((renamed c P.data).lookup d).or ((renamed r' Q.data).lookup d)) := by
  simp only [Program.decl?, merged, List.lookup_append]

/-- The types that keep their names are declared as in the old revision. -/
theorem merged_shares (hr : ∀ d e, r d = r e → d = e) (hT : ∀ d, Reached P ts d → r d = d) :
    Shares P (merged P Q r c r') (Reached P ts) where
  fields _ _ h hdecl _ hc _ he := .field h hdecl hc he
  decl d decl hd h := by
    have := lookup_renamed hr d P.data
    rw [hT d hd, show P.data.lookup d = some decl from h, Option.map_some] at this
    rw [merged_decl, this, Option.some_or]
    refine congrArg some ?_
    have hctors : (decl.ctors.map fun c => (c.1, Ty.rens r c.2)) = decl.ctors := by
      refine (List.map_congr_left fun c hc => ?_).trans (List.map_id _)
      rw [Ty.rens_same c.2 fun e he => hT e (.field hd h hc he)]; rfl
    simp only [Decl.ren, hctors]

theorem merged_distinct (hr : ∀ d e, r d = r e → d = e) (hc : ∀ d e, c d = c e → d = e)
    (hr' : ∀ d e, r' d = r' e → d = e) (hP : P.Distinct) (hQ : Q.Distinct) :
    (merged P Q r c r').Distinct := by
  have key : ∀ {R : Program} {r : Name → Name} {d decl}, (∀ d e, r d = r e → d = e) →
      R.Distinct → (renamed r R.data).lookup d = some decl → ∀ k ts us, (k, ts) ∈ decl.ctors →
      (k, us) ∈ decl.ctors → ts = us := by
    intro R r d decl hr hR h k ts us hts hus
    obtain ⟨d, old, -, hold, rfl⟩ := of_lookup_renamed hr _ h
    simp only [Decl.ren, List.mem_map, Prod.mk.injEq] at hts hus
    obtain ⟨⟨k₁, ts⟩, hts, rfl, rfl⟩ := hts
    obtain ⟨⟨k₂, us⟩, hus, rfl, rfl⟩ := hus
    rw [hR d old hold _ _ _ hts hus]
  intro d decl h
  rw [merged_decl, Option.or_eq_some_iff, Option.or_eq_some_iff] at h
  exact h.elim (key hr hP) fun h => h.2.elim (key hc hP) fun h => key hr' hQ h.2

end Flick.Contract
