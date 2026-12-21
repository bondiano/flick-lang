import Formal.Reach
import Formal.DictOps
import Formal.TypeEquivArgs

/-!
# Values, patterns, shapes and subtyping (core.md §1.3, §2.2, §2.4)
-/

namespace Flick

/-- Values `v` of core.md §1.3 and §3.1. A partially applied constructor is a
spine with a `ctor` head (`docs/formal/core.md#a-partial-constructor-application-is-a-value`). A constant of arity 2 applied once is a value. -/
inductive Value : Tm → Prop
  | lam : Value (.lam b)
  | fix : Value (.fix f)
  | lit : Value (.lit l)
  | loc : Value (.loc l)
  | const : Value (.const c)
  | ctor : Value (.ctor K)
  | rnil : Value .rnil
  | rcons : Value e → Value r → Value (.rcons l e r)
  | ctorApp : Value f → f.head = .ctor K → Value e → Value (.app f e)
  | constApp : c.arity = 2 → Value e → Value (.app (.const c) e)
  | task : Value (.task e)
  | cap : Value (.cap p)
  | own : Value (.own p)
  | drec : Value (.drec c r)
  | kont : Value (.kont p ℓ)

/-- A field of a value on a spine of fields is a value. -/
theorem Value.field_dspine {l : Label} {w x : Tm} (hv : Value w) (hs : w.DSpine)
    (hx : w.field l = some x) : Value x := by
  induction w generalizing x with
  | rcons l' e r _ ihr =>
    cases hv with
    | rcons he hr =>
      simp only [Tm.field] at hx
      split at hx
      · cases hx; exact he
      · exact ihr hr hs hx
  | _ => simp_all [Tm.DSpine, Tm.field]

/-- `match(p, v)` of core.md §3.3: the values bound by `p`, left to right. -/
def matchP : Pat → Tm → Option (List Tm)
  | .wild, _ => some []
  | .var, v => some [v]
  | .lit l, .lit l' => if l = l' then some [] else none
  | .ctor K, .ctor K' => if K = K' then some [] else none
  | .app p q, .app f e => do
    let a ← matchP p f
    let b ← matchP q e
    pure (a ++ b)
  | .rany, .rnil => some []
  | .rany, .rcons .. => some []
  | .rfield l p r, v => do
    let x ← v.field l
    let a ← matchP p x
    let b ← matchP r v
    pure (a ++ b)
  | .or p q, v => (matchP p v).or (matchP q v)
  | _, _ => none

/-- A polymorphic type: a value of it can have any form. -/
def Ty.isAll : Ty → Prop
  | .all .. => True
  | _ => False

/-- Types whose values patterns cannot inspect: all but base types, records,
nominal data, read at the head of an application, and the errors of a row. -/
def Ty.Opaque (t : Ty) : Prop :=
  match t.hd with
  -- a lease has no constructor, so patterns see no shape of it (`Sig.lease_free`)
  | .adt T => T = Ty.leaseName
  | .base _ | .rnil | .rcons .. | .errors _ => False
  | _ => True

theorem Ty.reach_tcon_arg {T : Name} {us : List Ty} {u : Ty} (hu : u ∈ us) :
    Caps.Sub u.reach (Ty.tcon T us).reach := by
  have key : ∀ (us : List Ty) (f : Ty), Caps.Sub f.reach (us.foldl .tapp f).reach ∧
      ∀ u ∈ us, Caps.Sub u.reach (us.foldl .tapp f).reach := by
    intro us
    induction us with
    | nil => intro f; exact ⟨Caps.Sub.refl _, by simp⟩
    | cons x xs ih =>
      intro f
      obtain ⟨h₁, h₂⟩ := ih (.tapp f x)
      refine ⟨fun a h => h₁ a (.inl h), fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact fun a h => h₁ a (.inr h)
      · exact h₂ u hu
  exact (key us _).2 u hu

/-- Fields none of which reaches storage only its owner may use itself. -/
def Sig.NoOwner (ts : List Ty) : Prop := ∀ f ∈ ts, ¬ f.reach .o

/-- A field of a constructor at an instance reaches no more than the instance, and `o` if
the field reaches it itself. -/
theorem Sig.field_reach (S : Sig) {K k ts T} (hK : S.ctor K = some (k, ts, T)) {us : List Ty}
    (hk : us.length = k) : ∀ f ∈ ts, Caps.Sub (f.substT (instT us)).reach
      fun a => (a = .o ∧ f.reach .o) ∨ (Ty.tcon T us).reach a := by
  intro f hf a ha
  obtain ⟨b, hb, h⟩ := (Ty.reach_substT _ _ _).mp ha
  rcases S.ctor_reach K k ts T hK f hf b hb with rfl | ⟨i, hi, rfl⟩
  · exact .inl ⟨by simpa [Atom.substTy] using h, hb⟩
  · have hi' : i < us.length := by omega
    simp only [Atom.substTy, instT, hi', dite_eq_left] at h
    exact .inr (Ty.reach_tcon_arg (List.getElem_mem hi') a h)

/-- The fields of a constructor that builds `T rs`, at the instance `us`, reach no
more than the value it builds: what a field holds whose type the result does not
mention is in a capture-row argument of the result, the value's hidden capture row. -/
def Sig.Holds (ts : List Ty) (T : Name) (rs us : List Ty) : Prop :=
  ∀ f ∈ ts, Caps.Sub (f.substT (instT us)).reach (Ty.tcon T (rs.map (Ty.substT (instT us)))).reach

/-- Each of the `k` variables of a constructor that builds `T rs` is an argument of
`rs`: the constructor hides no type, and the instance of what it builds fixes its
fields. -/
def Sig.Inj (k : Nat) (rs : List Ty) : Prop := ∀ i, i < k → ∃ j : Nat, rs[j]? = some (Ty.tvar i)

/-- An ordinary constructor whose fields reach no storage only its owner may use themselves
holds at every instance; one with such a field needs a capture-row argument for it. -/
theorem Sig.holds_plain (S : Sig) {K k ts T} (hK : S.ctor K = some (k, ts, T)) {us : List Ty}
    (hres : S.res K = idTs k) (hk : us.length = k)
    (ho : Sig.NoOwner ts := by simp [Sig.NoOwner, Ty.reach, Caps.none]) :
    Sig.Holds ts T (S.res K) us := by
  intro f hf
  rw [hres, idTs_inst hk]
  intro a ha
  rcases S.field_reach hK hk f hf a ha with ⟨-, h⟩ | h
  · exact (ho f hf h).elim
  · exact h

theorem Sig.inj_plain {k : Nat} : Sig.Inj k (idTs k) :=
  fun i hi => ⟨i, by simp [idTs, hi]⟩

/-- The instance of a constructor that hides no type is the instance of what it builds. -/
theorem Sig.inst_inj {k : Nat} {rs us us' : List Ty} (hj : Sig.Inj k rs) (hk : us.length = k)
    (hk' : us'.length = k)
    (h : rs.map (Ty.substT (instT us)) = rs.map (Ty.substT (instT us'))) : us = us' := by
  apply List.ext_getElem (by rw [hk, hk'])
  intro i h₁ h₂
  obtain ⟨j, hj⟩ := hj i (by omega)
  have := congrArg (·[j]?) h
  simp only [List.getElem?_map, hj, Option.map_some, Option.some.injEq, Ty.substT, instT] at this
  simpa [h₁, h₂] using this

variable (S : Sig)

/-- `⊢ p : τ ⇒ Δ` of core.md §2.4; the flag is `false` for an unsaturated
constructor spine. -/
inductive PatTy : Bool → Pat → Ty → List Ty → Prop
  /-- A completed pattern may inspect a congruent type while keeping its bindings. -/
  | conv : PatTy true p t Δ → Ty.Equiv t u → PatTy true p u Δ
  | wild : PatTy true .wild t []
  | var : PatTy true .var t [t]
  | lit : PatTy true (.lit l) (.base l.base) []
  | head {ts us : List Ty} : S.ctor K = some (k, ts, T) → Sig.Inj k (S.res K) → us.length = k →
      PatTy false (.ctor K) (Sig.ctorTyR ts T (S.res K) us) []
  | app : PatTy false p (.arrow a .pure t Caps.none) Δ₁ → PatTy true q a Δ₂ →
      PatTy false (.app p q) t (Δ₁ ++ Δ₂)
  | adt : PatTy false p U Δ → U.hd = .adt T → PatTy true p U Δ
  | rany : PatTy true .rany R []
  | rfield : R.field l = some t → PatTy true p t Δ₁ → PatTy true r R Δ₂ →
      PatTy true (.rfield l p r) R (Δ₁ ++ Δ₂)
  | or : PatTy true p t Δ → PatTy true q t Δ → PatTy true (.or p q) t Δ
  /-- (Match-Err): a pattern of an error `E` without parameters at `Errors ε`, for `E ∈ ε`. -/
  | err : PatTy false p (.adt T) Δ → ε.asRow (.nm₀ T) → PatTy true p (.errors ε) Δ

/-- A substitution that fits a term: it keeps the regions the term writes, and if the term has a run-time form, it brings
in no run-time region, sends each atom to an atom or to a type without one and brings no
name into a row. It is read at `o` as no substitution moves `o` (`Atom.substTy`). -/
def Fits (σ : Atom → Ty) (e : Tm) : Prop :=
  (∀ p, e.Has (.rgn p) → σ (.r p) = .rg p) ∧
    (e.Has .ins → ∀ (b : Atom) p, (b.substTy σ).reach (.r p) → b = .r p) ∧
    (e.Has .ins → ∀ b a : Atom, (b.substTy σ).reach a → b.substTy σ = a.ty) ∧
    (e.Has .ins → NoNames σ)

theorem Fits.rename_iff (σ : Atom → Ty) (ξ : Nat → Nat) (e : Tm) :
    Fits σ (e.rename ξ) ↔ Fits σ e := by
  simp only [Fits, Tm.has_rename]

/-- The patterns of a constructor's fields at the fields' types, and what they bind. -/
inductive PatsTy : List Pat → List Ty → List Ty → Prop
  | nil : PatsTy [] [] []
  | cons {q qs a us Δ₁ Δ₂} : PatTy S true q a Δ₁ → PatsTy qs us Δ₂ →
      PatsTy (q :: qs) (a :: us) (Δ₁ ++ Δ₂)

/-- The head of an ordinary constructor's pattern, at `T us`. -/
theorem PatTy.head_plain {K k ts T us} (hK : S.ctor K = some (k, ts, T)) (hres : S.res K = idTs k)
    (hk : us.length = k) : PatTy S false (.ctor K) (Sig.ctorTy ts T us) [] := by
  have h := PatTy.head (S := S) hK (by rw [hres]; exact Sig.inj_plain) hk
  rwa [Sig.ctorTyR_plain hres hk] at h

/-- `K` can build a value of `t = T us`: what it builds unifies with `t` under some
instance of its variables and of the ones around, regions included, modulo type
congruence. Exhaustiveness
needs no arm on a constructor that cannot. -/
def Sig.Builds (S : Sig) (K : Name) (t : Ty) : Prop :=
  ∀ k ts T us, S.ctor K = some (k, ts, T) → t = Ty.tcon T us → us.length = (S.res K).length →
    ∃ ρ : Atom → Ty, Ty.Equiv ((Ty.tcon T (S.res K)).substT ρ) ((t.up k).substT ρ)

/-- Constructor reachability is unchanged by row congruence in its target indices. -/
theorem Sig.Builds.equiv {S : Sig} {K : Name} {t t' : Ty} (h : S.Builds K t)
    (he : Ty.Equiv t t') : S.Builds K t' := by
  intro k ts T us hK ht hlen
  subst ht
  obtain ⟨vs, rfl, has⟩ := he.symm.tcon_left
  obtain ⟨ρ, hρ⟩ := h k ts T vs hK rfl (has.length.symm.trans hlen)
  exact ⟨ρ, hρ.trans ((he.up k).substT ρ)⟩

/-- Shapes of closed values of a type, as far as patterns see them. The fields of
a constructor have the types of its declaration: a field of a parameter type is
opaque. -/
inductive Shp : Bool → Ty → Tm → Prop
  | hidden : t.Opaque → Shp true t v
  | lit : Shp true (.base l.base) (.lit l)
  | rnil : Shp true .rnil .rnil
  | rcons : Shp true t e → Shp true R r → Shp true (.rcons l t R) (.rcons l e r)
  | head {ts : List Ty} : S.ctor K = some (k, ts, T) →
      Shp false (.arrows ts (.tcon T (S.res K))) (.ctor K)
  | app : Shp false (.arrow a .pure t Caps.none) f → Shp true a e → Shp false t (.app f e)
  | adt : Shp false U v → U.hd = .adt T → T'.hd = .adt T → (∀ K, v.head = .ctor K → S.Builds K T') →
      Shp true T' v
  /-- A value of `Errors ε` is an error whose name is in `ε`, at any argument: matching a
  constructor ignores the arguments. -/
  | err : Shp true U v → U.hd = .adt E → (∃ c, ε.asRow (.nm E c)) → Shp true (.errors ε) v
  /-- A row with a variable may stand for any error, so patterns see no shape of its values:
  only a catch-all covers them, as for an opaque type. -/
  | errOpen : (∃ a G, ε.asRow (.rv a G)) → Shp true (.errors ε) v

/-- `Exh(τ, Π)` of core.md §2.4. -/
def Exh (t : Ty) (ps : List Pat) : Prop :=
  ∀ v, Shp S true t v → ∃ p ∈ ps, (matchP p v).isSome

/-- The coverage premise of (Match), or of (Match-Val) (`docs/formal/core.md#the-residual-match-after-a-false-guard-fails-exh`). -/
def Covers (t : Ty) (ps : List Pat) (e : Tm) : Prop :=
  Exh S t ps ∨ (Value e ∧ ∃ p ∈ ps, (matchP p e).isSome)

/-- Patterns of a `try` arm (core.md §2.3 (Try)): `x` or `_` at `Errors ε_b`,
or a constructor pattern `E p̄` at the error type `E`. -/
inductive HPat (εb : Ty) : Pat → Ty → List Ty → Prop
  | wild : HPat εb .wild (.errors εb) []
  | var : HPat εb .var (.errors εb) [.errors εb]
  | ctor : PatTy S false p (.adt T) Δ → HPat εb p (.adt T) Δ

/-- The errors an arm without `when` removes: the set `H` of (Try). An `x` or `_` arm
removes all of `ε_b`, its row variables and atoms too; a constructor arm its error type
at every argument, as matching a constructor ignores them. -/
def Catches (εb : Ty) (p : Pat) (θ : Ty) : Elem → Prop
  | .nm n c => (θ = .errors εb ∧ εb.asRow (.nm n c)) ∨ (θ = .adt n ∧ Exh S (.adt n) [p])
  | x => θ = .errors εb ∧ εb.asRow x

/-- The raised error of the type `U = E ū` is removed by the arms or let through: the
value form of `ε_b ⊆ H + ε'`. An arm that removes `E` at some argument matches the value
whatever its argument. -/
def HCov (H ε' : Row) (E : Name) (U : Ty) : Prop :=
  H.nameClose (.nm E U.classOf) ∨ ε' (.nm E U.classOf)

end Flick
