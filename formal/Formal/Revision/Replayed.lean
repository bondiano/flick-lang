import Formal.Revision.Decide
import Formal.Revision.Replay

/-!
# What the compiler asked of a pair

The comparison asks seven questions of a pair with clauses in both revisions: four are whether
clauses are admitted, and three are the statements of **domain**, **guarantee** and **body**.
`Pair.questions` has them as the model makes them.

- `Pair.asks` decides that these are the questions the compiler asked (`SameQuestion`), up to the
  names that a clause or a body binds itself. All others are the same names: those of parameters,
  of constructors and of data types.
- `Pair.accepts` runs the checker on the certificates that the compiler found.
- `Pair.compared`: then all that `compared` says holds of the pair, and nothing is assumed.
-/

namespace Flick.Contract

/-! ## Questions -/

/-- One thing for each question, in the order in which the compiler asks them. -/
structure Questions (α : Type) where
  /-- Are the old `require` clauses admitted? -/
  required : α
  /-- Are the new ones, where the old ones are true? -/
  needs : α
  domain : α
  /-- Are the new `ensure` clauses admitted for any result? -/
  gives : α
  /-- Are the old ones, where the new ones are true? -/
  gave : α
  guarantee : α
  body : α

def Questions.all (one : α → β → Bool) (a : Questions α) (b : Questions β) : Bool :=
  one a.required b.required && one a.needs b.needs && one a.domain b.domain &&
  one a.gives b.gives && one a.gave b.gave && one a.guarantee b.guarantee && one a.body b.body

/-- The questions of the model. -/
def Pair.questions (p : Pair) (fuel : Nat) : Questions (Option (Program × Fn)) :=
  let (old, new, r) := (p.old.revised, p.new.revised, p.result)
  { required := some (old.program.assuming [], premised old.fn.params [] old.fn.requires)
    needs := some (new.program.assuming old.needs, new.needsUnder old)
    domain := domainStatement old new
    gives := some (new.program.assuming old.needs, new.givesUnder r old.needs)
    gave := some (old.program.assuming (old.needs ++ new.gives r),
      old.givesUnder r (old.needs ++ new.gives r))
    guarantee := guaranteeStatement r old new
    body := statement fuel old new }

/-! ## The same question -/

/-- The same term but for the names that it binds itself. -/
def Term.same (t u : Term) : Bool := (t.canon []).beq (u.canon [])

def Decl.beq (d e : Decl) : Bool :=
  d.params == e.params && d.recursive == e.recursive &&
    beqAll (fun a b => a.1 == b.1 && Ty.beqs a.2 b.2) d.ctors e.ctors

def Program.sameData (P Q : Program) : Bool :=
  (P.data ++ Q.data).all fun d =>
    match P.decl? d.1, Q.decl? d.1 with
    | some a, some b => a.beq b
    | _, _ => false

/-- Where two questions differ. -/
inductive Part where
  | data
  | params
  | result
  | requires
  | ensures
  | body
  deriving DecidableEq, Repr

/-- The first part in which they do. -/
def difference (a b : Program × Fn) : Option Part :=
  if !a.1.sameData b.1 then some .data
  else if !sameParams a.2.params b.2.params then some .params
  else if !a.2.result.beq b.2.result then some .result
  else if !beqAll Term.same a.2.requires b.2.requires then some .requires
  else if !beqAll Term.same a.2.ensures b.2.ensures then some .ensures
  else if !a.2.body.same b.2.body then some .body
  else none

/-- One question, up to the names that its terms bind: every data type is declared the same way,
with the constructors in one order, and no parameter has another name or type. -/
structure SameQuestion (a b : Program × Fn) : Prop where
  data : ∀ d, a.1.decl? d = b.1.decl? d
  params : a.2.params = b.2.params
  result : a.2.result = b.2.result
  requires : a.2.requires.map (·.canon []) = b.2.requires.map (·.canon [])
  ensures : a.2.ensures.map (·.canon []) = b.2.ensures.map (·.canon [])
  body : a.2.body.canon [] = b.2.body.canon []

/-- Whether the questions of the model are those that the compiler asked. -/
def Pair.asks (p : Pair) (fuel : Nat) (asked : Questions (Program × Fn)) : Bool :=
  (p.questions fuel).all (fun m e => m.any fun m => difference m e == none) asked

/-! ## Certificates -/

/-- The answer of the checker to a question, once the contracts `verified` are known. -/
def answer (maxIndex fuel : Nat) (verified : List Name) (s : Program × Fn) (cert : Cert) :
    Except Failure Coverage :=
  checkFn (s.1.known maxIndex verified) fuel s.2 cert

/-- Whether there is a question and the checker accepts the certificate of it. -/
def accepted (maxIndex fuel : Nat) (verified : List Name) (s : Option (Program × Fn))
    (cert : Cert) : Bool :=
  s.any fun s => (answer maxIndex fuel verified s cert).isOk

/-- The certificates of the contracts in both revisions, one after another, and of the
questions. -/
structure Certs where
  old : List (Name × Cert)
  new : List (Name × Cert)
  questions : Questions Cert

/-- Whether each contract is accepted, and the function has one of them. -/
def Source.accepts (s : Source) (maxIndex fuel : Nat) (certs : List (Name × Cert)) : Bool :=
  (certs.map (·.1)).contains s.name &&
    (certs.map (·.1)).all fun f =>
      (session s.program maxIndex fuel [] certs).any fun a => a.1 == f && a.2.isOk

/-- Whether all certificates are accepted. -/
def Pair.accepts (p : Pair) (maxIndex fuel : Nat) (certs : Certs) : Bool :=
  let (old, new) := (certs.old.map (·.1), certs.new.map (·.1))
  let (q, c) := (p.questions fuel, certs.questions)
  (p.old.accepts maxIndex fuel certs.old && p.new.accepts maxIndex fuel certs.new) &&
  accepted maxIndex fuel old q.required c.required &&
  accepted maxIndex fuel new q.needs c.needs &&
  accepted maxIndex fuel [] q.domain c.domain &&
  accepted maxIndex fuel new q.gives c.gives &&
  accepted maxIndex fuel old q.gave c.gave &&
  accepted maxIndex fuel [] q.guarantee c.guarantee &&
  accepted maxIndex fuel [] q.body c.body

/-! ## What follows -/

/-- What `compared` says of the pair. Its **guarantee** is an accepted statement, so that is shown
of all values, also where they have functions in them. -/
def Pair.Compared (p : Pair) : Prop :=
  let (old, new) := (p.old.revised, p.new.revised)
  ∀ {vals : List Val}, Allows .exact old.program old.fn.toSpec vals →
    Allows .exact new.program new.fn.toSpec vals ∧
    (∃ v, Yields old.program old.fn vals v ∧ Yields new.program new.fn vals v ∧
      HasTy old.program v old.fn.result ∧ Promises .exact old.program old.fn.toSpec vals v ∧
      Promises .exact new.program new.fn.toSpec vals v) ∧
    ∀ v, HasTy old.program v old.fn.result → Promises .exact new.program new.fn.toSpec vals v →
      Promises .exact old.program old.fn.toSpec vals v

theorem Decl.beq_sound {d e : Decl} (h : d.beq e = true) : d = e := by
  cases d; cases e
  simp only [Decl.beq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  rw [beqAll_sound (fun a b h => ?_) _ h]
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact Prod.ext h.1 (Ty.beqs_sound _ h.2)

theorem Program.sameData_sound {P Q : Program} (h : P.sameData Q = true) (d : Name) :
    P.decl? d = Q.decl? d := by
  have hall : ∀ e ∈ P.data ++ Q.data, P.decl? e.1 = Q.decl? e.1 := fun e he => by
    have := List.all_eq_true.mp h e he
    split at this
    · next ha hb => rw [ha, hb, Decl.beq_sound this]
    · simp at this
  cases hp : P.decl? d with
  | some a => exact hp ▸ hall _ (List.mem_append_left _ (P.mem_of_decl hp))
  | none =>
    cases hq : Q.decl? d with
    | none => rfl
    | some b => rw [← hp, ← hq]; exact hall _ (List.mem_append_right _ (Q.mem_of_decl hq))

theorem Term.same_sound {ts us : List Term} (h : beqAll Term.same ts us = true) :
    ts.map (·.canon []) = us.map (·.canon []) := by
  induction ts generalizing us with
  | nil => cases us <;> simp_all [beqAll]
  | cons t ts ih =>
    cases us <;> simp only [beqAll, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [List.map_cons, List.map_cons, Term.beq_sound _ h.1, ih h.2]

theorem sameParams_sound {ps qs : List (Name × Ty)} (h : sameParams ps qs = true) : ps = qs := by
  simp only [sameParams, Bool.and_eq_true, beq_iff_eq] at h
  have := Ty.beqs_sound _ h.2
  rw [← List.zip_unzip ps, ← List.zip_unzip qs, List.unzip_eq_map, List.unzip_eq_map, h.1, this]

/-- **Without a difference it is one question.** -/
theorem difference_none {a b : Program × Fn} (h : difference a b = none) : SameQuestion a b := by
  unfold difference at h
  repeat' split at h
  all_goals try simp only [reduceCtorEq] at h
  simp only [Bool.not_eq_true', Bool.not_eq_false] at *
  next h₁ h₂ h₃ h₄ h₅ h₆ =>
  exact ⟨Program.sameData_sound h₁, sameParams_sound h₂, Ty.beq_sound _ h₃, Term.same_sound h₄,
    Term.same_sound h₅, Term.beq_sound _ h₆⟩

variable {p : Pair} {maxIndex fuel : Nat}

theorem accepted_sound {verified : List Name} {s : Option (Program × Fn)} {cert : Cert}
    (h : accepted maxIndex fuel verified s cert = true) :
    ∃ S g c, s = some (S, g) ∧ checkFn (S.known maxIndex verified) fuel g cert = .ok c := by
  obtain ⟨⟨S, g⟩, rfl, h⟩ := (Option.any_eq_true _ _).mp h
  obtain ⟨c, h⟩ := ok_of_isOk h
  exact ⟨S, g, c, rfl, h⟩

theorem Source.accepts_sound {s : Source} {certs : List (Name × Cert)}
    (h : s.accepts maxIndex fuel certs = true) : s.revised.Kept ∧
      ∀ f ∈ certs.map (·.1), ∃ c, (f, .ok c) ∈ session s.program maxIndex fuel [] certs := by
  simp only [accepts, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq] at h
  have hall : ∀ f ∈ certs.map (·.1), ∃ c, (f, .ok c) ∈ session s.program maxIndex fuel [] certs :=
    fun f hf => by
      obtain ⟨⟨f', a⟩, hmem, ha⟩ := List.any_eq_true.mp (h.2 f hf)
      simp only [Bool.and_eq_true, beq_iff_eq] at ha
      obtain ⟨rfl, hok⟩ := ha
      obtain ⟨c, rfl⟩ := ok_of_isOk hok
      exact ⟨c, hmem⟩
  obtain ⟨c, hc⟩ := hall _ h.1
  exact ⟨Revised.kept_of_session hc (by simp [Source.revised, Source.program, Program.fn?]), hall⟩

/-- **What the compiler found of the pair holds of it.** -/
theorem Pair.compared {certs : Certs} (hcheck : p.check = true)
    (h : p.accepts maxIndex fuel certs = true) : p.Compared := by
  simp only [accepts, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hold, hnew⟩, -⟩, -⟩, hdomain⟩, hgives⟩, hgave⟩, hguarantee⟩, hbody⟩ := h
  obtain ⟨hold, hv⟩ := Source.accepts_sound hold
  obtain ⟨hnew, hv'⟩ := Source.accepts_sound hnew
  obtain ⟨_, _, c, h₁, hdomain⟩ := accepted_sound hdomain
  obtain ⟨_, _, c₂, h₂, hgives⟩ := accepted_sound hgives
  obtain ⟨_, _, c₃, h₃, hgave⟩ := accepted_sound hgave
  obtain ⟨_, _, c₄, h₄, hguarantee⟩ := accepted_sound hguarantee
  obtain ⟨_, _, c₅, h₅, hbody⟩ := accepted_sound hbody
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₂)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₃)
  have hT := p.comparable hcheck
  have hsep := p.separate hcheck
  have ⟨hr, hr'⟩ := p.free hcheck
  have hgives : AcceptsIn _ _ _ := ⟨_, _, _, _, _, _, hv', hgives⟩
  have hgave : AcceptsIn _ _ _ := ⟨_, _, _, _, _, _, hv, hgave⟩
  have hguarantee : Accepts _ _ := ⟨_, _, _, _, hguarantee⟩
  intro vals hallows
  obtain ⟨hallows', hvalue, -⟩ := Contract.compared hT hsep hold hnew
    (.accepted h₁ ⟨_, _, _, _, hdomain⟩) (.accepted hr hr' hgives hgave h₄ hguarantee)
    ⟨_, _, _, h₅, _, _, _, _, hbody⟩ hallows
  exact ⟨hallows', hvalue, fun v => guarantee_of_statement hT hsep hr hr' hold.admitted
    (hgives.admitted (hsep.apart_new hT)) (hgave.admitted (hsep.apart_old hT)) h₄
    hguarantee.meets vals v hallows⟩

/-- **The questions of the model are those of the compiler.** -/
theorem Pair.asks_sound {asked : Questions (Program × Fn)} (h : p.asks fuel asked = true) :
    let q := p.questions fuel
    ∀ part ∈ [(q.required, asked.required), (q.needs, asked.needs), (q.domain, asked.domain),
      (q.gives, asked.gives), (q.gave, asked.gave), (q.guarantee, asked.guarantee),
      (q.body, asked.body)], ∃ s, part.1 = some s ∧ SameQuestion s part.2 := by
  have hone : ∀ {m : Option (Program × Fn)} {e : Program × Fn},
      (m.any fun m => difference m e == none) = true → ∃ s, m = some s ∧ SameQuestion s e := by
    intro m e h
    obtain ⟨s, rfl, h⟩ := (Option.any_eq_true _ _).mp h
    exact ⟨s, rfl, difference_none (beq_iff_eq.mp h)⟩
  simp only [asks, Questions.all, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hone h₁, hone h₂, hone h₃, hone h₄, hone h₅, hone h₆, hone h₇⟩

end Flick.Contract
