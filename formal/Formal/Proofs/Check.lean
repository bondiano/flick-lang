import Formal.Proofs.Normal

/-!
# The certificate checker of λPT and its soundness

A statement is an equation of two terms of one type over typed
variables, with premises; it holds when every instance of its type
variables and every values of its variables that satisfy the premises
make the two sides evaluate to equal values. `check` decides a
certificate of a statement, with lemmas checked before it, and
`check_sound` proves that what it accepts holds.

The rules are those of the compiler's kernel (`docs/formal/proofs.md` §4):
`refl` compares normal forms without their annotations, `symm`, `trans`, `cong` of a context,
`funext`, a split of a variable of a unit, product, sum or list type, a
premise, and a lemma at an instance of its type variables. A lemma
with premises takes a fact of the statement for each (`lemmaF`), compared
by normal forms, as a bundle applies a lemma to a law's own premises.

A statement about a list is proved by induction on it (`induct`): inside,
the statement itself is a lemma (`ih`) at any values of its variables whose
list is the tail a split of that list gave, or the tail of such a tail.
-/

namespace Flick.PT

/-- `∀ ctx. facts → lhs = rhs : ty`. Variable `0` is the head of `ctx`. -/
structure Stmt where
  ctx : List Ty
  facts : List (Tm × Tm × Ty)
  lhs : Tm
  rhs : Tm
  ty : Ty
  deriving DecidableEq, Repr

variable {G : List Tm}

/-- Values for the variables of `Γ` at `θ`, each a value of its type. -/
def Vals (G : List Tm) (θ : Nat → Ty) (Γ : List Ty) (γ : Nat → Tm) : Prop :=
  ∀ n t, Γ[n]? = some t → R G (t.subst θ) (γ n) (γ n)

theorem Vals.rs {θ : Nat → Ty} {Γ : List Ty} {γ : Nat → Tm} (h : Vals G θ Γ γ) :
    RS G θ Γ γ γ :=
  fun n t hn => (h n t hn).E

theorem Vals.cons {θ : Nat → Ty} {Γ : List Ty} {γ : Nat → Tm} {a : Ty} {v : Tm}
    (hv : R G (a.subst θ) v v) (h : Vals G θ Γ γ) : Vals G θ (a :: Γ) (scons v γ) := by
  intro n t hn
  cases n with
  | zero => simp at hn; subst hn; exact hv
  | succ n => exact h n t (by simpa using hn)

/-- The premises of `s` hold at `θ` and `γ`. -/
def Stmt.FactsHold (G : List Tm) (s : Stmt) (θ : Nat → Ty) (γ : Nat → Tm) : Prop :=
  ∀ f ∈ s.facts, E G (f.2.2.subst θ) (f.1.subst γ) (f.2.1.subst γ)

/-- **What a statement means.** -/
def Stmt.Holds (G : List Tm) (s : Stmt) : Prop :=
  ∀ θ γ, Vals G θ s.ctx γ → s.FactsHold G θ γ →
    E G (s.ty.subst θ) (s.lhs.subst γ) (s.rhs.subst γ)

/-- Both sides and every premise are typed. -/
def Stmt.Typed (GT : List Ty) (s : Stmt) : Prop :=
  Flick.PT.Typed GT s.ctx s.lhs s.ty ∧ Flick.PT.Typed GT s.ctx s.rhs s.ty ∧
    ∀ f ∈ s.facts, Flick.PT.Typed GT s.ctx f.1 f.2.2 ∧ Flick.PT.Typed GT s.ctx f.2.1 f.2.2

def Stmt.typed? (GT : List Ty) (s : Stmt) : Bool :=
  infer GT s.ctx s.lhs == some s.ty && infer GT s.ctx s.rhs == some s.ty &&
    s.facts.all fun f => infer GT s.ctx f.1 == some f.2.2 && infer GT s.ctx f.2.1 == some f.2.2

theorem Stmt.typed?_sound {GT : List Ty} {s : Stmt} (h : s.typed? GT = true) : s.Typed GT := by
  simp only [Stmt.typed?, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hl, hr⟩, hf⟩ := h
  exact ⟨infer_sound hl, infer_sound hr, fun f hf' =>
    ⟨infer_sound (hf f hf').1, infer_sound (hf f hf').2⟩⟩

/-! ## Substituting a statement -/

/-- `x` replaced by `t`, and every other variable `i` by `i + k`: the
substitution of a split, which binds `k` new variables. -/
def at? (x : Nat) (t : Tm) (k : Nat) (i : Nat) : Tm :=
  if i = x then t else .var (i + k)

def Stmt.substBy (s : Stmt) (σ : Nat → Tm) (ctx' : List Ty) : Stmt where
  ctx := ctx'
  facts := s.facts.map fun f => (f.1.subst σ, f.2.1.subst σ, f.2.2)
  lhs := s.lhs.subst σ
  rhs := s.rhs.subst σ
  ty := s.ty

/-! ## Induction on a list -/

/-- The cells of a list value. -/
def Tm.len : Tm → Nat
  | .cons _ y => y.len + 1
  | _ => 0

/-- An induction in progress: the statement `of`, by the length of its
variable `at_`. The variables `upto` are no longer than the list the
induction began at, and those of `below` are shorter. -/
structure Ind where
  of : Stmt
  at_ : Nat
  upto : List Nat
  below : List Nat
  deriving Repr

/-- The state in a context `k` variables longer. -/
def Ind.shift (k : Nat) (I : Ind) : Ind :=
  { I with upto := I.upto.map (· + k), below := I.below.map (· + k) }

/-- The state in the case `cons` of a split of `x`, whose tail is the new
variable `0`: shorter than `x`, so shorter than the list at the start. -/
def Ind.tail (x : Nat) (I : Ind) : Ind :=
  let I' := I.shift 2
  if x ∈ I.upto ∨ x ∈ I.below then { I' with below := 0 :: I'.below } else I'

/-- What the state claims at the values `γ`: some length bounds the
variables it lists, and its statement holds at every shorter list. -/
def Ind.Ok (P : Prog) (I : Ind) (γ : Nat → Tm) : Prop :=
  I.of.Typed P.schemes ∧ ∃ n : Nat, (∀ i ∈ I.upto, (γ i).len ≤ n) ∧ (∀ i ∈ I.below, (γ i).len < n) ∧
    ∀ θ δ, Vals P.bodies θ I.of.ctx δ → I.of.FactsHold P.bodies θ δ → (δ I.at_).len < n →
      E P.bodies (I.of.ty.subst θ) (I.of.lhs.subst δ) (I.of.rhs.subst δ)

/-- No induction claims nothing. -/
def IndOk (P : Prog) (I : Option Ind) (γ : Nat → Tm) : Prop :=
  ∀ i, I = some i → i.Ok P γ

theorem Ind.Ok.shift {P : Prog} {I : Ind} {γ γ' : Nat → Tm} {k : Nat} (h : I.Ok P γ)
    (hγ : ∀ i, γ' (i + k) = γ i) : (I.shift k).Ok P γ' := by
  obtain ⟨ht, n, hu, hb, hs⟩ := h
  refine ⟨ht, n, ?_, ?_, hs⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact hγ j ▸ hu j hj
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact hγ j ▸ hb j hj

theorem Ind.Ok.tail {P : Prog} {I : Ind} {γ : Nat → Tm} {x : Nat} {v w : Tm} (h : I.Ok P γ)
    (hx : γ x = .cons v w) : (I.tail x).Ok P (scons w (scons v γ)) := by
  have hs := h.shift (k := 2) (γ' := scons w (scons v γ)) fun _ => rfl
  simp only [Ind.tail]
  split
  · rename_i hm
    obtain ⟨_, n₀, hu₀, hb₀, hs₀⟩ := h
    have hlen : w.len < n₀ := by
      have : (γ x).len ≤ n₀ := by
        rcases hm with hm | hm
        · exact hu₀ x hm
        · exact Nat.le_of_lt (hb₀ x hm)
      rw [hx] at this
      simp only [Tm.len] at this
      omega
    refine ⟨hs.1, n₀, ?_, ?_, hs₀⟩
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      exact hu₀ j hj
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hlen
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
        exact hb₀ j hj
  · exact hs

theorem IndOk.shift {P : Prog} {I : Option Ind} {γ γ' : Nat → Tm} {k : Nat} (h : IndOk P I γ)
    (hγ : ∀ i, γ' (i + k) = γ i) : IndOk P (I.map (·.shift k)) γ' := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hi
  exact (h j hj).shift hγ

theorem IndOk.tail {P : Prog} {I : Option Ind} {γ : Nat → Tm} {x : Nat} {v w : Tm}
    (h : IndOk P I γ) (hx : γ x = .cons v w) :
    IndOk P (I.map (·.tail x)) (scons w (scons v γ)) := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hi
  exact (h j hj).tail hx

/-- A statement holds wherever the induction in progress does. -/
def Stmt.HoldsIn (P : Prog) (I : Option Ind) (s : Stmt) : Prop :=
  ∀ θ γ, Vals P.bodies θ s.ctx γ → s.FactsHold P.bodies θ γ → IndOk P I γ →
    E P.bodies (s.ty.subst θ) (s.lhs.subst γ) (s.rhs.subst γ)

/-- A statement holds when each way its variables can be is a case it
holds in: a substitution of the cases is related to every values. -/
theorem Stmt.holds_of_cases {P : Prog} (hP : P.WF) {s : Stmt} (hs : s.Typed P.schemes)
    {σ₁ σ₂ : Nat → Tm} {c₁ c₂ : List Ty} {I I₁ I₂ : Option Ind}
    (hcover : ∀ θ γ, Vals P.bodies θ s.ctx γ → IndOk P I γ →
      (∃ γ', Vals P.bodies θ c₁ γ' ∧ IndOk P I₁ γ' ∧
        RS P.bodies θ s.ctx γ (fun i => (σ₁ i).subst γ')) ∨
      (∃ γ', Vals P.bodies θ c₂ γ' ∧ IndOk P I₂ γ' ∧
        RS P.bodies θ s.ctx γ (fun i => (σ₂ i).subst γ')))
    (h₁ : (s.substBy σ₁ c₁).HoldsIn P I₁) (h₂ : (s.substBy σ₂ c₂).HoldsIn P I₂) :
    s.HoldsIn P I := by
  have hG := hP.globOK
  obtain ⟨hl, hr, hf⟩ := hs
  -- one case: its substitution relates each side and premise to itself
  have one : ∀ {σ : Nat → Tm} {c : List Ty} {J : Option Ind}, (s.substBy σ c).HoldsIn P J →
      ∀ θ γ γ', Vals P.bodies θ s.ctx γ → s.FactsHold P.bodies θ γ →
      Vals P.bodies θ c γ' → IndOk P J γ' → RS P.bodies θ s.ctx γ (fun i => (σ i).subst γ') →
      E P.bodies (s.ty.subst θ) (s.lhs.subst γ) (s.rhs.subst γ) := by
    intro σ c J h θ γ γ' _ hF hV' hI' hrel
    have facts : (s.substBy σ c).FactsHold P.bodies θ γ' := by
      intro f hfm
      simp only [Stmt.substBy, List.mem_map] at hfm
      obtain ⟨f₀, hf₀, rfl⟩ := hfm
      simp only [Tm.subst_subst]
      obtain ⟨tl, tr⟩ := hf f₀ hf₀
      exact ((fundamental hG tl θ _ _ hrel).symm.trans (hF f₀ hf₀)).trans
        (fundamental hG tr θ _ _ hrel)
    have hc := h θ γ' hV' facts hI'
    simp only [Stmt.substBy, Tm.subst_subst] at hc
    exact ((fundamental hG hl θ _ _ hrel).trans hc).trans (fundamental hG hr θ _ _ hrel).symm
  intro θ γ hV hF hI
  rcases hcover θ γ hV hI with ⟨γ', hV', hI', hrel⟩ | ⟨γ', hV', hI', hrel⟩
  · exact one h₁ θ γ γ' hV hF hV' hI' hrel
  · exact one h₂ θ γ γ' hV hF hV' hI' hrel

/-- A value of `unit` is `unit`. -/
theorem R.unit_eq {v w : Tm} (h : R G .unit v w) : v = .unit := by
  cases v <;> cases w <;> simp only [R] at h ⊢

theorem R.prod_eq {a b : Ty} {v w : Tm} (h : R G (.prod a b) v w) :
    ∃ v₁ v₂ w₁ w₂, v = .pair v₁ v₂ ∧ w = .pair w₁ w₂ ∧ R G a v₁ w₁ ∧ R G b v₂ w₂ := by
  cases v <;> cases w <;> simp only [R] at h
  exact ⟨_, _, _, _, rfl, rfl, h.1, h.2⟩

theorem R.sum_eq {a b : Ty} {v w : Tm} (h : R G (.sum a b) v w) :
    (∃ v₁ w₁ d₁ d₂, v = .inl v₁ d₁ ∧ w = .inl w₁ d₂ ∧ R G a v₁ w₁) ∨
    (∃ v₁ w₁ d₁ d₂, v = .inr d₁ v₁ ∧ w = .inr d₂ w₁ ∧ R G b v₁ w₁) := by
  cases v <;> cases w <;> simp only [R] at h
  · exact .inl ⟨_, _, _, _, rfl, rfl, h⟩
  · exact .inr ⟨_, _, _, _, rfl, rfl, h⟩

/-- A value of a list is empty, or a cell of values. -/
theorem R.list_eq {a : Ty} {v : Tm} (h : R G (.list a) v v) :
    (∃ d, v = .nil d) ∨ (∃ x y, v = .cons x y ∧ R G a x x ∧ R G (.list a) y y) := by
  simp only [R] at h ⊢
  cases h with
  | nil => exact .inl ⟨_, rfl⟩
  | cons hx hy => exact .inr ⟨_, _, rfl, hx, hy⟩

/-! ## Certificates -/

inductive Cert where
  | refl
  | symm (p : Cert)
  | trans (m : Tm) (p q : Cert)
  /-- `cong c p`: `c` has a hole, variable `0`, of type `t`; `p` proves `a = b`. -/
  | cong (c : Tm) (t : Ty) (a b : Tm) (p : Cert)
  /-- `funext p`: `p` proves `f x = g x` for a new variable `x`. -/
  | funext (p : Cert)
  /-- A split of variable `x`: `p` for a unit or a pair, `p` and `q` for the
  two injections of a sum, or for the empty list and a cell. -/
  | split (x : Nat) (p q : Cert)
  | fact (h : Nat)
  /-- Lemma `i` at the types `ts` and the values `args` of its variables. -/
  | lemma (i : Nat) (ts : List Ty) (args : List Tm)
  /-- Lemma `i` with premises, each a fact `hs` names of the statement:
  the premise at `ts` and `args` has the fact's normal forms. -/
  | lemmaF (i : Nat) (ts : List Ty) (args : List Tm) (hs : List Nat)
  /-- Induction on the list `x`: `p` proves the statement and may use it, by
  `ih`, at shorter lists. -/
  | induct (x : Nat) (p : Cert)
  /-- The statement under induction at the types `ts` and the values `args`
  of its variables, with the facts `hs` for its premises, as in `lemmaF`. -/
  | ih (ts : List Ty) (args : List Tm) (hs : List Nat)
  deriving Repr

/-- The values of a lemma's variables, by position. -/
def argSubst (args : List Tm) (n : Nat) : Tm := args.getD n (.var n)

/-- A premise of a lemma at the types `ts` and the values `args` of its variables. -/
def factAt (ts : List Ty) (args : List Tm) (f : Tm × Tm × Ty) : Tm × Tm × Ty :=
  (f.1.subst (argSubst args), f.2.1.subst (argSubst args), f.2.2.subst (tyInst ts))

/-- The fact `f` of a statement over `Γ` proves `g`: one type, both of
`g`'s sides typed, and the sides' normal forms equal. -/
def factProves (P : Prog) (k : Nat) (Γ : List Ty) (f g : Tm × Tm × Ty) : Bool :=
  f.2.2 == g.2.2 && infer P.schemes Γ g.1 == some g.2.2 && infer P.schemes Γ g.2.1 == some g.2.2 &&
    (norm P.bodies k f.1).erase == (norm P.bodies k g.1).erase &&
    (norm P.bodies k f.2.1).erase == (norm P.bodies k g.2.1).erase

/-- The premises of `s` in a context one variable longer. -/
def shiftFacts (fs : List (Tm × Tm × Ty)) : List (Tm × Tm × Ty) :=
  fs.map fun f => (f.1.ren .succ, f.2.1.ren .succ, f.2.2)

/-- The statement `l` at the types `ts` and the values `args` of its
variables is `s`, and each of its premises is the fact of `s` that `hs` names. -/
def instanceOf (P : Prog) (k : Nat) (s l : Stmt) (ts : List Ty) (args : List Tm)
    (hs : List Nat) : Bool :=
  s.typed? P.schemes && args.length == l.ctx.length && hs.length == l.facts.length &&
    s.lhs == l.lhs.subst (argSubst args) && s.rhs == l.rhs.subst (argSubst args) &&
    s.ty == l.ty.subst (tyInst ts) &&
    ((List.range args.length).all fun j =>
      infer P.schemes s.ctx (args.getD j .unit) == some ((l.ctx.getD j .unit).subst (tyInst ts))) &&
    (List.range hs.length).all fun j =>
      match s.facts[hs.getD j 0]?, l.facts[j]? with
      | some f, some g => factProves P k s.ctx f (factAt ts args g)
      | _, _ => false

/-- `check` under the induction `I`, if there is one. -/
def checkIn (P : Prog) (k : Nat) (L : List Stmt) : Option Ind → Stmt → Cert → Bool
  | _, s, .refl =>
    s.typed? P.schemes && (norm P.bodies k s.lhs).erase == (norm P.bodies k s.rhs).erase
  | I, s, .symm p => checkIn P k L I { s with lhs := s.rhs, rhs := s.lhs } p
  | I, s, .trans m p q =>
    checkIn P k L I { s with rhs := m } p && checkIn P k L I { s with lhs := m } q
  | I, s, .cong c t a b p =>
    s.lhs == c.inst a && s.rhs == c.inst b && infer P.schemes (t :: s.ctx) c == some s.ty &&
      checkIn P k L I { s with lhs := a, rhs := b, ty := t } p
  | I, s, .funext p =>
    match s.ty with
    | .arrow a b =>
      s.typed? P.schemes &&
        checkIn P k L (I.map (·.shift 1))
          { ctx := a :: s.ctx, facts := shiftFacts s.facts,
            lhs := .app (s.lhs.ren .succ) (.var 0), rhs := .app (s.rhs.ren .succ) (.var 0),
            ty := b } p
    | _ => false
  | I, s, .split x p q =>
    s.typed? P.schemes &&
      match s.ctx[x]? with
      | some .unit => checkIn P k L I (s.substBy (at? x .unit 0) s.ctx) p
      | some (.prod a b) =>
        checkIn P k L (I.map (·.shift 2))
          (s.substBy (at? x (.pair (.var 1) (.var 0)) 2) (b :: a :: s.ctx)) p
      | some (.sum a b) =>
        checkIn P k L (I.map (·.shift 1)) (s.substBy (at? x (.inl (.var 0) b) 1) (a :: s.ctx)) p &&
          checkIn P k L (I.map (·.shift 1))
            (s.substBy (at? x (.inr a (.var 0)) 1) (b :: s.ctx)) q
      | some (.list a) =>
        checkIn P k L I (s.substBy (at? x (.nil a) 0) s.ctx) p &&
          checkIn P k L (I.map (·.tail x))
            (s.substBy (at? x (.cons (.var 1) (.var 0)) 2) (.list a :: a :: s.ctx)) q
      | _ => false
  | _, s, .fact h => s.facts[h]? == some (s.lhs, s.rhs, s.ty)
  | _, s, .lemma i ts args =>
    match L[i]? with
    | some l =>
      l.facts.isEmpty && args.length == l.ctx.length &&
        s.lhs == l.lhs.subst (argSubst args) && s.rhs == l.rhs.subst (argSubst args) &&
        s.ty == l.ty.subst (tyInst ts) &&
        (List.range args.length).all fun j =>
          infer P.schemes s.ctx (args.getD j .unit) == some ((l.ctx.getD j .unit).subst (tyInst ts))
    | none => false
  | _, s, .lemmaF i ts args hs =>
    match L[i]? with
    | some l => instanceOf P k s l ts args hs
    | none => false
  | _, s, .induct x p =>
    match s.ctx[x]? with
    | some (.list _) =>
      s.typed? P.schemes && checkIn P k L (some { of := s, at_ := x, upto := [x], below := [] }) s p
    | _ => false
  | I, s, .ih ts args hs =>
    match I with
    | some I =>
      instanceOf P k s I.of ts args hs && I.at_ < I.of.ctx.length &&
        match args[I.at_]? with
        | some (.var i) => I.below.contains i
        | _ => false
    | none => false

/-- Whether `c` proves `s` with the lemmas `L`. -/
def check (P : Prog) (k : Nat) (L : List Stmt) (s : Stmt) (c : Cert) : Bool :=
  checkIn P k L none s c

end Flick.PT
