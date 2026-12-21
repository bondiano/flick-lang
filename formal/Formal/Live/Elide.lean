import Formal.Roots
import Formal.Live.Order

/-!
# Signature elision of the live discipline

The model (`flick-model/src/check/regions/live.rs`, `elide`) reads a signature of the live
discipline with `Live` of what the parameters of each stage, and of the stages before it,
reach, in the row of every runtime arrow and `Eff` after them. `Ty.elide H t` is that
reading in the core, `Live C` being the atoms `caps C` in the row (`Ty.useS`, what
`Stage.use` is on a stage term).

Elision changes no reach of a type without `bare` (`Ty.reach_elide`) and never shrinks one
(`Ty.reach_le_elide`), so it drops nothing a value holds. It also reads the hidden row of data
with hidden storage that a signature writes bare (regions.md §1.4): `bare` as an argument of the
outer spine of a result is `caps` of what the parameters before it reach, in a parameter a fresh
variable `Scheme.elide` quantifies, and anywhere else `∅`. Its
reading of a constant is a supertype of the constant's live type (`Const.ty_le_elide`), so
the core types a constant at its elided type as well (`Typ.const_elided`): a call the model
types through an elided signature of a constant is a call the core types by (Sub). The
instance types are asked to be fixed by elision, also under the binder of `scope`
(`CArg.Fixed`), which a type without runtime arrows and `Eff` is. `K` is what a reach counts:
the model counts regions and capture rows, and for each scheme of the Prelude its `elide` is
`Ty.elide` at the binders of those kinds (`Live/ElideSchemes.lean`, generated).
-/

namespace Flick

/-- `H` under `k` binders. -/
def Caps.under (k : Nat) (H : Caps) : Caps := fun a => ∃ b, H b ∧ a = b.up k

/-- `Stage.use` on a stage term: the row of a runtime stage also holds the atoms of `C`. -/
def Ty.useS (φ : Ty) (C : Caps) : Ty :=
  match φ with
  | .rt r e => .rt (.run r (.caps C)) e
  | .rtob r s e => .rtob (.run r (.caps C)) s e
  | φ => φ

theorem Ty.asStage_useS (φ : Ty) (C : Caps) : (φ.useS C).asStage = Stage.use φ.asStage C := by
  cases φ with
  | rt r e => rfl
  | rtob r s e =>
    simp only [Ty.useS, Ty.asStage, Stage.use, Stage.rt.injEq, and_true]
    funext x; apply propext
    cases x <;> simp [Row.union, Row.obs, Ty.asRow, Row.ofCaps, Ty.reach] <;> grind
  | _ => rfl

/-- `t` with `Live` of `H` and of the atoms of `K` that the parameters before each stage
reach. The model counts regions and capture rows (`shown`); under a `∀` `K` counts no binder of
it, and the Prelude schemes keep none of those kinds there; `K := ⊤` counts every atom. -/
def Ty.elide (K : Caps) : Ty → Caps → Ty
  | .arrow a φ b C, H =>
    .arrow (a.elide K Caps.none) (φ.useS fun x => H x ∨ K x ∧ (a.elide K Caps.none).reach x)
      (b.elide K fun x => H x ∨ K x ∧ (a.elide K Caps.none).reach x) C
  | .eff r e t C, H => .eff (.run r (.caps H)) e (t.elide K Caps.none) C
  | .all k t, H => .all k (t.elide (Caps.under k K) (Caps.under k H))
  | .ref t, _ => .ref (t.elide K Caps.none)
  | .funcRef t, _ => .funcRef (t.elide K Caps.none)
  | .rnm N args, _ => .rnm N (args.elide K Caps.none)
  | .run left right, _ => .run (left.elide K Caps.none) (right.elide K Caps.none)
  | .rless gone r, _ => .rless gone (r.elide K Caps.none)
  | .rt r e, _ => .rt (r.elide K Caps.none) (e.elide K Caps.none)
  | .tapp f .bare, H => .tapp (f.elide K H) (.caps H)
  | .tapp f a, H => .tapp (f.elide K H) (a.elide K Caps.none)
  | .rcons l t r, _ => .rcons l (t.elide K Caps.none) (r.elide K Caps.none)
  | .bare, _ => .caps Caps.none
  | t, _ => t

/-- A type that writes no `bare`. -/
def Ty.noBare : Ty → Bool
  | .arrow a _ b _ => a.noBare && b.noBare
  | .ref t | .funcRef t | .eff _ _ t _ | .hnd t | .owner t | .dict _ t | .all _ t
  | .rnm _ t | .rless _ t | .lazy _ _ t _ | .lazyCell _ _ t _ => t.noBare
  | .tapp f a | .rcons _ f a | .run f a | .rt f a => f.noBare && a.noBare
  | .bare => false
  | .tvar _ | .rg _ | .caps _ | .base _ | .adt _ | .rnil | .errors _ | .cnil | .pure | .rtob .. =>
    true

/-- Elision of a type application whose argument is not `bare`. -/
theorem Ty.elide_tapp {K H : Caps} {f a : Ty} (h : a ≠ .bare) :
    (Ty.tapp f a).elide K H = .tapp (f.elide K H) (a.elide K Caps.none) := by
  cases a <;> first | exact (h rfl).elim | rfl

/-- Elision never shrinks what a value of the type holds. -/
theorem Ty.reach_le_elide : ∀ (K : Caps) (t : Ty) (H : Caps), Caps.Sub t.reach (t.elide K H).reach
  | K, .arrow a φ b C, H => fun x hx => by
    simp only [Ty.elide, Ty.reach] at hx ⊢
    exact hx.imp (Ty.reach_le_elide K a _ x) (Or.imp (Ty.reach_le_elide K b _ x) id)
  | K, .eff r e t C, H => fun x hx => by
    simp only [Ty.elide, Ty.reach] at hx ⊢; exact hx.imp_left (Ty.reach_le_elide K t _ x)
  | K, .all k t, H => fun x hx => by
    simp only [Ty.elide, Ty.reach] at hx ⊢; exact Ty.reach_le_elide _ t _ _ hx
  | K, .ref t, _ => fun x hx => by
    simp only [Ty.elide, Ty.reach] at hx ⊢; exact hx.imp_right (Ty.reach_le_elide K t _ x)
  | K, .funcRef t, _ | K, .rnm _ t, _ | K, .rless _ t, _ => fun x hx => by
    simp only [Ty.elide, Ty.reach] at hx ⊢; exact Ty.reach_le_elide K t _ x hx
  | K, .tapp f a, H => fun x hx => by
    by_cases ha : a = .bare
    · subst ha
      simp only [Ty.elide, Ty.reach, Caps.none] at hx ⊢
      exact hx.elim (fun h => .inl (Ty.reach_le_elide K f _ x h)) False.elim
    · rw [Ty.elide_tapp ha]
      simp only [Ty.reach] at hx ⊢
      exact hx.imp (Ty.reach_le_elide K f _ x) (Ty.reach_le_elide K a _ x)
  | K, .rcons l t r, _ | K, .run t r, _ => fun x hx => by
    simp only [Ty.elide, Ty.reach] at hx ⊢
    exact hx.imp (Ty.reach_le_elide K t _ x) (Ty.reach_le_elide K r _ x)
  | _, .bare, _ => fun _ h => (h : False).elim
  | _, .tvar _, _ | _, .rg _, _ | _, .caps _, _ | _, .base _, _ | _, .adt _, _
  | _, .rnil, _ | _, .errors _, _ | _, .hnd _, _ | _, .owner _, _ | _, .dict _ _, _
  | _, .cnil, _ | _, .pure, _ | _, .rt .., _ | _, .rtob .., _ | _, .lazy .., _
  | _, .lazyCell .., _ => fun _ h => h

/-- Elision of a type without `bare` changes nothing a value of it holds. -/
theorem Ty.reach_elide : ∀ (K : Caps) (t : Ty) (H : Caps), t.noBare = true →
    (t.elide K H).reach = t.reach
  | K, .arrow a φ b C, H, h => by
    simp only [Ty.noBare, Bool.and_eq_true] at h
    funext x; simp only [Ty.elide, Ty.reach, Ty.reach_elide K a _ h.1, Ty.reach_elide K b _ h.2]
  | K, .eff r e t C, H, h => by
    funext x; simp only [Ty.elide, Ty.reach, Ty.reach_elide K t _ h]
  | K, .all k t, H, h => by funext x; simp only [Ty.elide, Ty.reach, Ty.reach_elide _ t _ h]
  | K, .ref t, _, h | K, .funcRef t, _, h | K, .rnm _ t, _, h | K, .rless _ t, _, h => by
    simp only [Ty.elide, Ty.reach, Ty.reach_elide K t _ h]
  | K, .tapp f a, H, h => by
    simp only [Ty.noBare, Bool.and_eq_true] at h
    have ha : a ≠ .bare := by rintro rfl; simp [Ty.noBare] at h
    funext x
    rw [Ty.elide_tapp ha]
    simp only [Ty.reach, Ty.reach_elide K f _ h.1, Ty.reach_elide K a _ h.2]
  | K, .rcons l t r, _, h | K, .run t r, _, h => by
    simp only [Ty.noBare, Bool.and_eq_true] at h
    funext x; simp only [Ty.elide, Ty.reach, Ty.reach_elide K t _ h.1, Ty.reach_elide K r _ h.2]
  | _, .bare, _, h => by simp [Ty.noBare] at h
  | _, .tvar _, _, _ | _, .rg _, _, _ | _, .caps _, _, _ | _, .base _, _, _
  | _, .adt _, _, _ | _, .rnil, _, _ | _, .errors _, _, _ | _, .hnd _, _, _ | _, .owner _, _, _
  | _, .dict _ _, _, _ | _, .cnil, _, _ | _, .pure, _, _ | _, .rt .., _, _ | _, .rtob .., _, _
  | _, .lazy .., _, _ | _, .lazyCell .., _, _ => rfl

theorem Row.union_ofCaps_none (r : Row) : Row.union r (Row.ofCaps Caps.none) = r := by
  funext n; cases n <;> simp [Row.union, Row.ofCaps, Caps.none]

theorem Caps.under_none (k : Nat) : Caps.under k Caps.none = Caps.none := by
  funext a; simp [Caps.under, Caps.none]

/-- The types whose elided reading is a live supertype: a chain of arrows and `Eff` whose
parameters elision only shrinks, ending in a type elision leaves alone. -/
inductive Ty.Kept (S : Sig) (K : Caps) : Ty → Prop
  | fix {t : Ty} : (∀ H, t.elide K H = t) → Ty.Kept S K t
  | arrow {a φ b C} : LeLive S (a.elide K Caps.none) a → Ty.Kept S K b →
      Ty.Kept S K (.arrow a φ b C)
  | eff {r e t C} : t.elide K Caps.none = t → Ty.Kept S K (.eff r e t C)

theorem Stage.use_live_mono {φ : Stage} {H C : Caps} :
    (Stage.use φ C).le (Stage.use (Stage.use φ H) C) := by
  cases φ with
  | pure => trivial
  | rt r e =>
    exact ⟨fun n h => h.elim (fun h => .inl (.inl h)) (fun h => .inr h), fun _ h => h⟩

/-- The elided reading of a kept type is a supertype of it. -/
theorem Ty.Kept.le_elide {K : Caps} {t : Ty} (h : t.Kept S K) : ∀ H, LeLive S t (t.elide K H) := by
  induction h with
  | fix hf => intro H; rw [hf H]; exact .refl
  | arrow ha _ ih =>
    intro H
    simp only [Ty.elide]
    refine .arrow ha (by rw [Ty.asStage_useS]; exact Stage.use_live_mono) (ih _)
      fun x hx => ?_
    simp only [Ty.reach] at hx ⊢
    exact hx.imp (Ty.reach_le_elide K _ _ x) (Or.imp (Ty.reach_le_elide K _ _ x) id)
  | eff ht =>
    intro H
    simp only [Ty.elide]
    refine .eff ⟨fun n h => h.elim (fun h => .inl (.inl h)) (fun h => .inr h), fun _ h => h⟩
      (by rw [ht]; exact .refl) fun x hx => ?_
    simp only [Ty.reach] at hx ⊢
    exact hx.imp_left (Ty.reach_le_elide K _ _ x)

/-- Instance types that elision leaves alone, also under the binder of `scope`. -/
def CArg.Fixed (ι : CArg) : Prop :=
  (∀ K H, ι.t.elide K H = ι.t) ∧ (∀ K H, (ι.t.up 1).elide K H = ι.t.up 1) ∧
    (∀ K H, ι.s.elide K H = ι.s) ∧ ∀ K H, (ι.s.up 1).elide K H = ι.s.up 1

/-- An argument that elision leaves alone is never `bare`, so elision goes on into the head. -/
theorem Ty.elide_tapp_fixed {f a : Ty} (ha : ∀ K H, a.elide K H = a) (K H : Caps) :
    (Ty.tapp f a).elide K H = .tapp (f.elide K H) a := by
  cases a with
  | bare => have := ha K H; simp [Ty.elide] at this
  | _ => exact congrArg (Ty.tapp _) (ha K Caps.none)

/-- Elision leaves a lease alone when it leaves its region and its value's type alone. -/
theorem Ty.elide_lease {s t : Ty} (hs : ∀ K H, s.elide K H = s) (ht : ∀ K H, t.elide K H = t)
    (K H : Caps) : (Ty.lease s t).elide K H = Ty.lease s t := by
  rw [Ty.lease, Ty.elide_tapp_fixed ht, Ty.elide_tapp_fixed hs]; rfl

/-- The live type of a constant that the core types is kept by elision. The value that
`useLease` lends reaches nothing `K` counts (`hl`), as the model's `a^{t}` of a plain type
variable `a` does: its callback's row then holds only the lease's region. -/
theorem Const.ty_kept {S : Sig} {Θ : Facts} {c : Const} {ι : CArg} {K : Caps}
    (hc : c.ok Θ ι) (hι : ι.Fixed) (hl : c = .useLease → ∀ x, K x → ¬ ι.s.reach x) :
    (c.ty ι).Kept S K := by
  obtain ⟨ht, hup, hs, hsup⟩ := hι
  have hk := ht K
  cases c with
  | refMake => exact .arrow (by rw [hk]; exact .refl) (.fix fun _ => by simp only [Ty.elide, hk])
  | refGet => exact .arrow (by simp only [Ty.elide, hk]; exact .refl) (.fix hk)
  | refSet =>
    exact .arrow (by simp only [Ty.elide, hk]; exact .refl)
      (.arrow (by rw [hk]; exact .refl) (.fix fun _ => rfl))
  | open_ => exact .arrow .refl (.fix fun _ => rfl)
  | op => exact .arrow .refl (.fix fun _ => rfl)
  | addFin =>
    refine .arrow .refl (.arrow ?_ (.fix fun _ => rfl))
    simp only [Ty.elide]
    exact .eff ⟨fun n h => (h.elim (fun h => h.elim .inl fun h => by
      cases n <;> simp [Ty.asRow, Row.ofCaps, Ty.reach, Caps.none] at h) .inr), fun _ h => h⟩
      .refl fun x hx => hx
  | spawn =>
    refine .arrow .refl (.arrow ?_ (.fix fun _ => rfl))
    simp only [Ty.elide, hk]
    exact .eff ⟨fun n h => (h.elim (fun h => h.elim .inl fun h => by
      cases n <;> simp [Ty.asRow, Row.ofCaps, Ty.reach, Caps.none] at h) .inr), fun _ h => h⟩
      .refl fun x hx => hx
  | intEq => exact .arrow .refl (.arrow .refl (.fix fun _ => rfl))
  | funcRefFun => exact .arrow (by simp only [Ty.elide, hk]; exact .refl) (.fix hk)
  | scopeRun =>
    refine .arrow ?_ (.fix hk)
    simp only [Ty.elide, Caps.under_none, hup, Ty.useS]
    refine .equiv (.all (.arrow .refl (.rtob ?_ .refl .refl) .refl))
    exact Ty.Equiv.run_caps_absorb _ _ _ fun x h => h.elim False.elim fun h => by
      simpa [Ty.reach] using h.2
  | leaseOf =>
    refine .arrow (by simp only [Ty.elide, hk]; exact .refl) (.fix (Ty.elide_lease hs ht K))
  | leaseGet => exact .arrow (by rw [Ty.elide_lease hs ht]; exact .refl) (.fix hk)
  | useLease =>
    refine .arrow (by rw [hs]; exact .refl) (.arrow ?_ (.fix hk))
    simp only [Ty.elide, Caps.under_none, hup, Ty.useS,
      Ty.elide_lease (s := .tvar 0) (fun _ _ => rfl) hsup]
    refine .equiv (.all (.arrow .refl (.rtob ?_ .refl .refl) .refl))
    refine Ty.Equiv.run_caps_absorb _ _ _ fun x h => h.elim False.elim fun ⟨⟨b, hb, hx⟩, h⟩ => ?_
    simp only [Ty.reach] at h ⊢
    rcases h with (h | h) | h
    · exact h.elim
    · exact h
    · subst hx; exact (hl rfl b hb ((Ty.reach_up_up 1 ι.s b).mp h)).elim
  | perform => exact (hc : False).elim

/-- The elided reading of a constant is a live supertype of its live type. -/
theorem Const.ty_le_elide {S : Sig} {Θ : Facts} {c : Const} {ι : CArg} {K : Caps}
    (hc : c.ok Θ ι) (hι : ι.Fixed) (hl : c = .useLease → ∀ x, K x → ¬ ι.s.reach x) (H : Caps) :
    LeLive S (c.ty ι) ((c.ty ι).elide K H) :=
  (Const.ty_kept hc hι hl).le_elide H

/-- The core types a constant at each supertype of its elided reading. -/
theorem Typ.const_elided {S : Sig} {Ψ : List Ty} {Θ : Facts} {Γ : List Scheme} {c : Const}
    {ι : CArg} {K : Caps} {T : Ty} {φ : Stage} (hc : c.ok Θ ι) (hι : ι.Fixed)
    (hl : c = .useLease → ∀ x, K x → ¬ ι.s.reach x) (H : Caps)
    (hT : LeLive S ((c.ty ι).elide K H) T) : Typ S Ψ Θ Γ (.const c) (.ex T φ) :=
  .const hc ((Const.ty_le_elide hc hι hl H).trans hT)

/-- Whether a type is `bare`. -/
def Ty.isBare : Ty → Bool
  | .bare => true
  | _ => false

/-- `t` with the first `bare` among the arguments of its outer spine replaced by `x`, if it
writes one there: the hidden row of data with hidden storage, one per data. -/
def Ty.fillBare : Ty → Ty → Option Ty
  | .tapp f a, x => if a.isBare then some (.tapp f x) else (f.fillBare x).map (.tapp · a)
  | _, _ => none

/-- The stages of `t` with the hidden row each parameter writes bare on its outer spine read as
the variables `j`, `j + 1`, … in order, the parameters of a parameter that is a function
included, as elision reads `Live` (regions.md §1.4), and the next index left. -/
def Ty.fresh (j : Nat) : Ty → Ty × Nat
  | .arrow a φ b C =>
    let p : Ty × Nat := match a with
      | .arrow .. => a.fresh j
      | _ => match a.fillBare (.tvar j) with
        | some a' => (a', j + 1)
        | none => (a, j)
    let q := b.fresh p.2
    (.arrow p.1 φ q.1 C, q.2)
  | t => (t, j)

/-- An atom of a scheme with `m` binders added after its `k`: the free variables move up. -/
def Atom.shiftFrom (k m : Nat) : Atom → Atom
  | .v i => if i < k then .v i else .v (i + m)
  | .r p => .r p
  | .o => .o

/-- What elision counts in a scheme with `m` fresh binders after its `k`: the atoms of `K`
moved up, and the fresh binders, of kind `CRow`. -/
def Caps.fresh (K : Caps) (k m : Nat) : Caps := fun a =>
  (∃ b, K b ∧ a = b.shiftFrom k m) ∨ ∃ i, k ≤ i ∧ i < k + m ∧ a = .v i

/-- A scheme read with `Ty.elide`; its facts, the value bounds, stay, as the model's
`live_scheme` keeps them. Each hidden row a parameter writes bare is a fresh binder of kind
`CRow` after those of the scheme (the free variables move up), the order the checker quantifies
them (`regions/hidden_rows.rs`); a scheme without one keeps its binders. -/
def Scheme.elide (K : Caps) (s : Scheme) : Scheme :=
  match (s.t.fresh 0).2 with
  | 0 => ⟨s.k, s.cs, s.t.elide K Caps.none⟩
  | m => ⟨s.k + m, (s.up m).cs, (((s.up m).t.fresh s.k).1).elide (K.fresh s.k m) Caps.none⟩

/-- Two types that read alike: the same type constructors, a row or stage term in each
compared by what it stands for (`Ty.asRow`, `Ty.asStage`). Elision writes the atoms it adds as
a union `ρ ∪ Live H` of the row (`Ty.useS`); the model keeps a row as a set, so its elided
reading (`Live/ElideSchemes.lean`) is compared with `Ty.elide` by this. -/
inductive Ty.Reads : Ty → Ty → Prop
  | refl (t : Ty) : Ty.Reads t t
  | row {r r' : Ty} : r.RowForm → r'.RowForm → r.asRow = r'.asRow → Ty.Reads r r'
  | arrow {a a' φ φ' b b' : Ty} {C C' : Caps} : Ty.Reads a a' → φ.asStage = φ'.asStage →
      Ty.Reads b b' → C = C' → Ty.Reads (.arrow a φ b C) (.arrow a' φ' b' C')
  | eff {r r' e e' t t' : Ty} {C C' : Caps} : r.asRow = r'.asRow → e.asRow = e'.asRow →
      Ty.Reads t t' → C = C' → Ty.Reads (.eff r e t C) (.eff r' e' t' C')
  | lazy {r r' e e' t t' : Ty} {C C' : Caps} : r.asRow = r'.asRow → e.asRow = e'.asRow →
      Ty.Reads t t' → C = C' → Ty.Reads (.lazy r e t C) (.lazy r' e' t' C')
  | lazyCell {r r' e e' t t' : Ty} {C C' : Caps} : r.asRow = r'.asRow → e.asRow = e'.asRow →
      Ty.Reads t t' → C = C' → Ty.Reads (.lazyCell r e t C) (.lazyCell r' e' t' C')
  | errors {e e' : Ty} : e.asRow = e'.asRow → Ty.Reads (.errors e) (.errors e')
  | ref {t t' : Ty} : Ty.Reads t t' → Ty.Reads (.ref t) (.ref t')
  | hnd {t t' : Ty} : Ty.Reads t t' → Ty.Reads (.hnd t) (.hnd t')
  | owner {t t' : Ty} : Ty.Reads t t' → Ty.Reads (.owner t) (.owner t')
  | dict {c : Nat} {t t' : Ty} : Ty.Reads t t' → Ty.Reads (.dict c t) (.dict c t')
  | all {k : Nat} {t t' : Ty} : Ty.Reads t t' → Ty.Reads (.all k t) (.all k t')
  | tapp {f f' a a' : Ty} : Ty.Reads f f' → Ty.Reads a a' → Ty.Reads (.tapp f a) (.tapp f' a')
  | rcons {l : Label} {t t' r r' : Ty} : Ty.Reads t t' → Ty.Reads r r' →
      Ty.Reads (.rcons l t r) (.rcons l t' r')

/-- Two schemes that read alike: the same binders and facts, types that read alike. -/
def Scheme.Reads (s s' : Scheme) : Prop := s.k = s'.k ∧ s.cs = s'.cs ∧ s.t.Reads s'.t

/-- `Ty.Reads (Ty.elide K t H) t'` for closed `t`, `t'` written with predicates of finitely many
atoms (`Live/ElideSchemes.lean`), and so `Scheme.Reads` of `Scheme.elide`: unfold elision, split
the constructors, and compare each set of atoms and each row point by point; an atom is `.v n`,
`.r p` or `o`, so what is left is arithmetic. -/
macro "elide_eq" : tactic => `(tactic| (
  simp only [Scheme.Reads, Scheme.elide, Ty.fresh, Ty.fillBare, Ty.isBare, Bool.false_eq_true,
    ↓reduceIte, Option.map, Scheme.up, Scheme.substT, Facts.none_substT, Ty.substT, liftT, shiftV,
    Nat.reduceAdd, Nat.reduceLT, Ty.elide, Ty.useS, Ty.isStage, true_and, and_true]
  repeat' (first
    | exact Ty.Reads.refl _
    | apply Ty.Reads.arrow | apply Ty.Reads.eff | apply Ty.Reads.lazy | apply Ty.Reads.lazyCell
    | apply Ty.Reads.errors | apply Ty.Reads.ref | apply Ty.Reads.hnd | apply Ty.Reads.owner
    | apply Ty.Reads.dict | apply Ty.Reads.all | apply Ty.Reads.tapp | apply Ty.Reads.rcons
    | apply Ty.Reads.row
    | rfl
    | constructor
    | (simp only [Ty.asStage, Stage.rt.injEq]; done)
    | (simp only [Ty.asStage, Stage.rt.injEq]; constructor)
    | (funext x
       rcases x with ⟨N, c⟩ | ⟨n | p | _⟩ | ⟨N, c, n | p | _⟩ | ⟨n | p | _, G⟩ | ⟨v, G, n | p | _⟩ <;>
         simp [Ty.asRow, Row.none, Row.union, Row.inst, Row.ofCaps, Row.less, Row.obs, Ty.reach,
           Caps.none, Caps.under, Atom.up, Caps.fresh, Atom.shiftFrom, Caps.substT, Atom.substTy,
           liftT, shiftV] <;>
         omega)
    | (funext x
       cases x <;> simp [Ty.reach, Caps.none, Caps.under, Atom.up, Caps.fresh, Atom.shiftFrom,
         Caps.substT, Atom.substTy, liftT, shiftV] <;> omega))))

end Flick
