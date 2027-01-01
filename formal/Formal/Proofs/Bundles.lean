import Formal.Proofs.CheckSound

namespace Flick.PT

/-! ## Records and projection -/

/-- The first component of a pair. -/
def Tm.fst (e : Tm) : Tm := .split e (.var 1)

/-- The second component of a pair. -/
def Tm.snd (e : Tm) : Tm := .split e (.var 0)

/-- Field `j` of a record, a chain of pairs: the first component after `j`
second ones. -/
def Tm.field : Tm → Nat → Tm
  | e, 0 => e.fst
  | e, j + 1 => e.snd.field j

/-- The field a path of fields leads to, outermost first: a superclass's
dictionary is a field of its subclass's. -/
def Tm.path : Tm → List Nat → Tm
  | e, [] => e
  | e, j :: p => (e.field j).path p

/-! ## Steps under a context -/

theorem Steps.trans {G : List Tm} {a b c : Tm} (h : Steps G a b) (k : Steps G b c) :
    Steps G a c := by
  induction h with
  | refl => exact k
  | step s _ ih => exact .step s (ih k)

theorem Steps.appL {G : List Tm} {f f' x : Tm} (h : Steps G f f') :
    Steps G (.app f x) (.app f' x) := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .step (.appL s) ih

theorem Steps.splitE {G : List Tm} {e e' c : Tm} (h : Steps G e e') :
    Steps G (.split e c) (.split e' c) := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .step (.splitE s) ih

theorem Steps.field {G : List Tm} {e e' : Tm} (h : Steps G e e') :
    ∀ j, Steps G (e.field j) (e'.field j)
  | 0 => h.splitE
  | j + 1 => (Steps.splitE (c := .var 0) h).field j

theorem Steps.path {G : List Tm} {e e' : Tm} (h : Steps G e e') :
    ∀ p, Steps G (e.path p) (e'.path p)
  | [] => h
  | j :: p => (h.field j).path p

/-! ## Reading a dictionary -/

/-- `e` reduced at its head to a value: a global unfolded, an application
of a function, a `let` and a projection of a pair done, as the checker
follows a dictionary to what builds it (`ir/lower/proofs/named.rs`), with
at most `k` steps. -/
def head (G : List Tm) : Nat → Tm → Option Tm
  | 0, _ => none
  | k + 1, e =>
    match e with
    | .glob g _ => (G[g]?).bind (head G k)
    | .app f x =>
      match head G k f with
      | some (.lam _ b) => head G k (b.inst x)
      | _ => none
    | .let_ e c => head G k (c.inst e)
    | .split e c =>
      match head G k e with
      | some (.pair x y) => head G k (c.inst2 x y)
      | _ => none
    | .pair x y => some (.pair x y)
    | .lam a b => some (.lam a b)
    | _ => none

theorem head_steps {G : List Tm} : ∀ (k : Nat) (e v : Tm), head G k e = some v → Steps G e v
  | 0, _, _, h => by simp [head] at h
  | k + 1, e, v, h => by
    cases e with
    | glob g l =>
      simp only [head, Option.bind_eq_some_iff] at h
      obtain ⟨t, ht, hv⟩ := h
      exact .step (.glob ht) (head_steps k t v hv)
    | app f x =>
      simp only [head] at h
      split at h
      · rename_i a b hf
        exact (Steps.appL (head_steps k f _ hf)).trans (.step .beta (head_steps k _ v h))
      · simp at h
    | let_ e c => simp only [head] at h; exact .step .let_ (head_steps k _ v h)
    | split e c =>
      simp only [head] at h
      split at h
      · rename_i x y he
        exact (Steps.splitE (head_steps k e _ he)).trans (.step .split (head_steps k _ v h))
      · simp at h
    | pair x y => simp only [head, Option.some.injEq] at h; subst h; exact .refl
    | lam a b => simp only [head, Option.some.injEq] at h; subst h; exact .refl
    | var | unit | inl | inr | case | nil | cons | rec_ => simp [head] at h

/-- Field `j` of the record `e` builds, read at its literal. -/
def readField (G : List Tm) (k : Nat) : Nat → Tm → Option Tm
  | 0, e =>
    match head G k e with
    | some (.pair x _) => some x
    | _ => none
  | j + 1, e =>
    match head G k e with
    | some (.pair _ y) => readField G k j y
    | _ => none

/-- The field a path leads to, read at each record's literal. -/
def readPath (G : List Tm) (k : Nat) : Tm → List Nat → Option Tm
  | e, [] => some e
  | e, j :: p => (readField G k j e).bind fun f => readPath G k f p

theorem readField_steps {G : List Tm} {k : Nat} :
    ∀ (j : Nat) (e t : Tm), readField G k j e = some t → Steps G (e.field j) t
  | 0, e, t, h => by
    simp only [readField] at h
    split at h
    · rename_i x y he
      simp only [Option.some.injEq] at h; subst h
      exact (Steps.splitE (head_steps k e _ he)).trans (.step .split .refl)
    · simp at h
  | j + 1, e, t, h => by
    simp only [readField] at h
    split at h
    · rename_i x y he
      have hs : Steps G e.snd y :=
        (Steps.splitE (head_steps k e _ he)).trans (.step .split .refl)
      exact (hs.field j).trans (readField_steps j y t h)
    · simp at h

theorem readPath_steps {G : List Tm} {k : Nat} :
    ∀ (p : List Nat) (e t : Tm), readPath G k e p = some t → Steps G (e.path p) t
  | [], e, t, h => by simp only [readPath, Option.some.injEq] at h; subst h; exact .refl
  | j :: p, e, t, h => by
    simp only [readPath, Option.bind_eq_some_iff] at h
    obtain ⟨f, hf, ht⟩ := h
    exact ((readField_steps j e f hf).path p).trans (readPath_steps p f t ht)

end Flick.PT

namespace Flick.PT

/-! ## Laws read at a dictionary -/

/-- A law of a class at a bundle's types: `stmt` is over the law's
parameters, its first `params` variables, and a variable for each method
the law names after them, which the path of fields in `paths` holds. -/
structure Law where
  stmt : Stmt
  params : Nat
  paths : List (List Nat)

/-- A parameter of the law kept, and its method `j` replaced by `m j`. -/
def Law.inst (law : Law) (m : Nat → Tm) (n : Nat) : Tm :=
  if n < law.params then .var n else m (n - law.params)

/-- The law with `m` for its methods: a statement over its parameters. -/
def Law.at (law : Law) (m : Nat → Tm) : Stmt :=
  law.stmt.substBy (law.inst m) (law.stmt.ctx.take law.params)

/-- The law at the dictionary `d`: each method is the field of `d` that
holds it, projected as a call of the method reads it. -/
def Law.atDict (law : Law) (d : Tm) : Stmt :=
  law.at fun j => d.path (law.paths.getD j [])

/-- Two ways to give a law its methods, equal method by method, make
statements that hold together. -/
theorem Law.holds_of_equiv {P : Prog} (hP : P.WF) {law : Law} (ht : law.stmt.Typed P.schemes)
    {m₁ m₂ : Nat → Tm}
    (hm : ∀ j t, law.stmt.ctx[law.params + j]? = some t → Equiv P.bodies [] (m₁ j) (m₂ j) t)
    (h : (law.at m₂).Holds P.bodies) : (law.at m₁).Holds P.bodies := by
  have hG := hP.globOK
  obtain ⟨hl, hr, hf⟩ := ht
  intro θ γ hV hF
  let γ₁ : Nat → Tm := fun n => (law.inst m₁ n).subst γ
  let γ₂ : Nat → Tm := fun n => (law.inst m₂ n).subst γ
  have hrel : RS P.bodies θ law.stmt.ctx γ₁ γ₂ := by
    intro n t hn
    by_cases hlt : n < law.params
    · have ht' : (law.stmt.ctx.take law.params)[n]? = some t := by
        rw [List.getElem?_take]; simp [hlt, hn]
      simp only [γ₁, γ₂, Law.inst, ite_eq_left hlt, Tm.subst]
      exact (hV n t ht').E
    · have hn' : law.stmt.ctx[law.params + (n - law.params)]? = some t := by
        rwa [Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)]
      simp only [γ₁, γ₂, Law.inst, ite_eq_right hlt]
      exact hm _ t hn' θ γ γ (fun _ _ h => by simp at h)
  have hFacts : (law.at m₂).FactsHold P.bodies θ γ := by
    intro f hfm
    simp only [Law.at, Stmt.substBy, List.mem_map] at hfm
    obtain ⟨f₀, hf₀, rfl⟩ := hfm
    have h₁ := hF (f₀.1.subst (law.inst m₁), f₀.2.1.subst (law.inst m₁), f₀.2.2)
      (by simp only [Law.at, Stmt.substBy, List.mem_map]; exact ⟨f₀, hf₀, rfl⟩)
    simp only [Tm.subst_subst] at h₁ ⊢
    obtain ⟨tl, tr⟩ := hf f₀ hf₀
    exact ((fundamental hG tl θ _ _ hrel).symm.trans h₁).trans (fundamental hG tr θ _ _ hrel)
  have hc := h θ γ hV hFacts
  simp only [Law.at, Stmt.substBy, Tm.subst_subst] at hc ⊢
  exact ((fundamental hG hl θ _ _ hrel).trans hc).trans (fundamental hG hr θ _ _ hrel).symm

/-- The fields the paths lead to in `d`, read. -/
def readAll (G : List Tm) (k : Nat) (d : Tm) : List (List Nat) → Option (List Tm)
  | [] => some []
  | p :: ps => (readPath G k d p).bind fun f => (readAll G k d ps).map (f :: ·)

theorem readAll_spec {G : List Tm} {k : Nat} {d : Tm} :
    ∀ (ps : List (List Nat)) (fs : List Tm), readAll G k d ps = some fs →
      ∀ j, j < ps.length → readPath G k d (ps.getD j []) = some (fs.getD j .unit)
  | [], _, _, j, hj => by simp at hj
  | p :: ps, fs, h, j, hj => by
    simp only [readAll, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨f, hf, fs', hfs', rfl⟩ := h
    cases j with
    | zero => simpa using hf
    | succ j =>
      simp only [List.length_cons] at hj
      simpa using readAll_spec ps fs' hfs' j (by omega)

/-- A law of a bundle at the dictionary `d`, read at the fields of `d` and
proved there by the certificate `c`. The law, and each field of `d` it
names, are typed. -/
def checkLaw (P : Prog) (k : Nat) (L : List Stmt) (d : Tm) (law : Law) (c : Cert) : Bool :=
  match readAll P.bodies k d law.paths with
  | some fs =>
    law.stmt.typed? P.schemes && law.params + law.paths.length == law.stmt.ctx.length &&
      ((List.range law.paths.length).all fun j =>
        infer P.schemes [] (d.path (law.paths.getD j [])) ==
          some (law.stmt.ctx.getD (law.params + j) .unit)) &&
      check P k L (law.at fun j => fs.getD j .unit) c
  | none => false

/-- **A law read at the fields of a dictionary holds at the dictionary.** -/
theorem checkLaw_sound {P : Prog} (hP : P.WF) {k : Nat} {L : List Stmt}
    (hL : ∀ l ∈ L, l.Holds P.bodies ∧ l.Typed P.schemes) {d : Tm} {law : Law} {c : Cert}
    (h : checkLaw P k L d law c = true) : (law.atDict d).Holds P.bodies := by
  unfold checkLaw at h
  split at h
  · rename_i fs hfs
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨ht, hlen⟩, hty⟩, hc⟩ := h
    refine Law.holds_of_equiv hP (Stmt.typed?_sound ht) (fun j t hj => ?_)
      (check_sound hP hL c _ hc)
    have hjl : j < law.paths.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1; omega
    have hT := infer_sound (hty j hjl)
    have hgd : law.stmt.ctx.getD (law.params + j) .unit = t := by simp [List.getD, hj]
    rw [hgd] at hT
    exact ((readPath_steps _ _ _ (readAll_spec _ fs hfs j hjl)).sound hP hT).2
  · simp at h

/-- A bundle at the dictionary `d`: each law with its certificate. -/
def checkBundle (P : Prog) (k : Nat) (L : List Stmt) (d : Tm) (laws : List (Law × Cert)) : Bool :=
  laws.all fun lc => checkLaw P k L d lc.1 lc.2

/-- **What a bundle certifies of a dictionary holds of it**: each law, at
each method call of the dictionary's fields. -/
theorem bundle_sound {P : Prog} (hP : P.WF) {k : Nat} {L : List Stmt}
    (hL : ∀ l ∈ L, l.Holds P.bodies ∧ l.Typed P.schemes) {d : Tm} {laws : List (Law × Cert)}
    (h : checkBundle P k L d laws = true) : ∀ lc ∈ laws, (lc.1.atDict d).Holds P.bodies := by
  intro lc hlc
  simp only [checkBundle, List.all_eq_true] at h
  exact checkLaw_sound hP hL (h lc hlc)

end Flick.PT
