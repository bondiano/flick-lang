import Formal.TypeIndex.Kinding

/-!
# Terms with no variable past a bound

`Term.scoped n t` holds when every free de Bruijn index of `t` is below `n`. A
substitution of such a term depends only on the first `n` variables
(`Term.subst_ext`), and the body of a well-kinded equation has no variable but
those its parameters bind (`HasKind.scoped`).
-/

namespace Flick.TypeIndex

mutual
  /-- Whether every free variable of a term is below `n`. -/
  def Term.scoped (n : Nat) : Term → Bool
    | .var i => decide (i < n)
    | .ctor _ args | .call _ args | .prim _ args => scopedList n args
    | .lam _ _ body => body.scoped (n + 1)
    | .app f a => f.scoped n && a.scoped n
    | .letIn _ val body => val.scoped n && body.scoped (n + 1)
    | .if_ c y e => c.scoped n && y.scoped n && e.scoped n
    | .match_ s arms => s.scoped n && scopedArms n arms
    | .sym _ | .chr _ | .int _ => true
    | .recClosed fs => scopedFields n fs

  def scopedList (n : Nat) : List Term → Bool
    | [] => true
    | t :: ts => t.scoped n && scopedList n ts

  def scopedArms (n : Nat) : List (Pat × Term) → Bool
    | [] => true
    | (p, b) :: rest => b.scoped (n + p.binds) && scopedArms n rest

  def scopedFields (n : Nat) : List (String × Term) → Bool
    | [] => true
    | (_, t) :: rest => t.scoped n && scopedFields n rest
end

private theorem liftSubst_ext {n k : Nat} {σ τ : Nat → Term} (h : ∀ i, i < n → σ i = τ i) :
    ∀ i, i < n + k → liftSubst k σ i = liftSubst k τ i := by
  intro i hi
  simp only [liftSubst]
  split
  · rfl
  · rw [h (i - k) (by omega)]

mutual
  /-- Two substitutions that agree below `n` do the same to a term scoped by `n`. -/
  theorem Term.subst_ext {n : Nat} {σ τ : Nat → Term} (h : ∀ i, i < n → σ i = τ i)
      (t : Term) (ht : t.scoped n = true) : t.subst σ = t.subst τ := by
    cases t with
    | var i => exact h i (by simpa [Term.scoped] using ht)
    | sym _ | chr _ | int _ => rfl
    | ctor c args => simp only [Term.scoped] at ht; simp [Term.subst, substList_ext h args ht]
    | call n args => simp only [Term.scoped] at ht; simp [Term.subst, substList_ext h args ht]
    | prim op args => simp only [Term.scoped] at ht; simp [Term.subst, substList_ext h args ht]
    | lam hint d b =>
      simp only [Term.scoped] at ht
      simp [Term.subst, Term.subst_ext (liftSubst_ext h) b ht]
    | app f a =>
      simp only [Term.scoped, Bool.and_eq_true] at ht
      simp [Term.subst, Term.subst_ext h f ht.1, Term.subst_ext h a ht.2]
    | letIn hint v b =>
      simp only [Term.scoped, Bool.and_eq_true] at ht
      simp [Term.subst, Term.subst_ext h v ht.1, Term.subst_ext (liftSubst_ext h) b ht.2]
    | if_ c y e =>
      simp only [Term.scoped, Bool.and_eq_true] at ht
      simp [Term.subst, Term.subst_ext h c ht.1.1, Term.subst_ext h y ht.1.2,
        Term.subst_ext h e ht.2]
    | match_ s arms =>
      simp only [Term.scoped, Bool.and_eq_true] at ht
      simp [Term.subst, Term.subst_ext h s ht.1, substArms_ext h arms ht.2]
    | recClosed fs => simp only [Term.scoped] at ht; simp [Term.subst, substFields_ext h fs ht]

  theorem substList_ext {n : Nat} {σ τ : Nat → Term} (h : ∀ i, i < n → σ i = τ i)
      (ts : List Term) (ht : scopedList n ts = true) : substList σ ts = substList τ ts := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [scopedList, Bool.and_eq_true] at ht
      simp [substList, Term.subst_ext h t ht.1, substList_ext h ts ht.2]

  theorem substArms_ext {n : Nat} {σ τ : Nat → Term} (h : ∀ i, i < n → σ i = τ i)
      (arms : List (Pat × Term)) (ht : scopedArms n arms = true) :
      substArms σ arms = substArms τ arms := by
    cases arms with
    | nil => rfl
    | cons a rest =>
      obtain ⟨p, b⟩ := a
      simp only [scopedArms, Bool.and_eq_true] at ht
      simp [substArms, Term.subst_ext (liftSubst_ext h) b ht.1, substArms_ext h rest ht.2]

  theorem substFields_ext {n : Nat} {σ τ : Nat → Term} (h : ∀ i, i < n → σ i = τ i)
      (fs : List (String × Term)) (ht : scopedFields n fs = true) :
      substFields σ fs = substFields τ fs := by
    cases fs with
    | nil => rfl
    | cons f rest =>
      obtain ⟨l, t⟩ := f
      simp only [scopedFields, Bool.and_eq_true] at ht
      simp [substFields, Term.subst_ext h t ht.1, substFields_ext h rest ht.2]
end

/-- A well-kinded term is scoped by its kinding context. -/
theorem HasKind.scoped {E : Env} {Γ : List IndexKind} {t : Term} {k : IndexKind}
    (h : HasKind E Γ t k) : t.scoped Γ.length = true := by
  refine @HasKind.rec E
    (fun Γ t _ _ => t.scoped Γ.length = true)
    (fun Γ ts _ _ => scopedList Γ.length ts = true)
    (fun Γ _ _ arms _ => scopedArms Γ.length arms = true)
    (fun Γ fs _ => scopedFields Γ.length fs = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ Γ t k h
  case refine_18 =>
    intro Γ sk rk p b rest bks hp _ _ hb hrest
    simp only [List.length_append, List.length_reverse, PatHasKind.binds_length hp] at hb
    simp [scopedArms, hrest, Nat.add_comm Γ.length, hb]
  all_goals intros
  case refine_1 hi =>
    simpa [Term.scoped] using (List.getElem?_eq_some_iff.mp hi).1
  all_goals simp_all [Term.scoped, scopedList, scopedArms, scopedFields]

/-- Whether the body of every equation uses only what its parameters bind. -/
def Env.Closed (E : Env) : Prop :=
  ∀ name eq, E.lookupEq name = some eq → eq.body.scoped (patListBinds eq.params) = true

theorem Env.Valid.closed {E : Env} (h : E.Valid) : E.Closed := by
  intro name eq heq
  obtain ⟨bks, hpats, hbody⟩ := (h.eqs_ok name eq heq).body_typed
  simpa [PatListHasKind.binds_length hpats] using hbody.scoped

/-- `Env.Closed`, decided. -/
def Env.closed (E : Env) : Bool :=
  E.equations.all fun eq => eq.body.scoped (patListBinds eq.params)

theorem Env.closed_sound {E : Env} (h : E.closed = true) : E.Closed := by
  intro name eq heq
  exact List.all_eq_true.mp h eq (List.mem_of_find?_eq_some heq)

end Flick.TypeIndex
