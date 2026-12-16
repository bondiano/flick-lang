import Formal.Elab.Quant.DictSubst

/-!
# Alpha-renaming and α-equivalence of quantified superclass specifications

Two complementary layers:
1. **Named syntax & capture-avoiding α-renaming** (`NamedTy`, `NamedCn`, `NamedQSpec`,
   `NamedQSpec.alphaRename`, `NamedQSpec.toQSpec`): renaming bound variable names by any
   bijection that avoids free variables produces the exact same de Bruijn `QSpec`
   (`NamedQSpec.alphaRename_toQSpec`). Covers the `LeftTrans`/`RightTrans` diamond
   (`forall m. Monad m => Monad (t m)` vs `forall n. Monad n => Monad (t n)`).
2. **De Bruijn binder-permutation α-equivalence** (`QSpec.AlphaEquiv`): matches
   `canonical_quant` in `flick-core` and `flick-model` (which canonicalizes both binder
   names and binder order). Proves equivalence laws (`refl`, `symm`, `trans`), preservation
   under outer type substitution (`subst`), invariance of instantiated `(premises, head)`
   pairs (`inst_iff`), and invariance of query matching (`same_match`).
-/

namespace Flick.Elab

/-! ### 1. Named quantified specifications and capture-avoiding α-renaming -/

/-- Named first-order constraint type (variables identified by `Nat` names). -/
inductive NamedTy where
  | var (name : Nat)
  | con (c : Nat)
  | app (t u : NamedTy)
  deriving DecidableEq

/-- Named constraint `C τ̄`. -/
structure NamedCn where
  cls : Nat
  args : List NamedTy
  deriving DecidableEq

/-- Named quantified superclass specification `∀ binders. premises ⇒ head`. -/
structure NamedQSpec where
  binders : List Nat
  premises : List NamedCn
  head : NamedCn
  deriving DecidableEq

/-- Rename variable names inside a `NamedTy` by a total map `f : Nat → Nat`. -/
def NamedTy.rename (f : Nat → Nat) : NamedTy → NamedTy
  | .var x => .var (f x)
  | .con c => .con c
  | .app t u => .app (t.rename f) (u.rename f)

/-- Rename variable names inside a `NamedCn`. -/
def NamedCn.rename (f : Nat → Nat) (c : NamedCn) : NamedCn :=
  ⟨c.cls, c.args.map (NamedTy.rename f)⟩

/-- Variable `x` occurs in `NamedTy`. -/
def NamedTy.Occurs (x : Nat) : NamedTy → Prop
  | .var y => y = x
  | .con _ => False
  | .app t u => t.Occurs x ∨ u.Occurs x

/-- Variable `x` occurs in `NamedCn`. -/
def NamedCn.Occurs (x : Nat) (c : NamedCn) : Prop :=
  ∃ t ∈ c.args, t.Occurs x

/-- Variable `x` occurs free in `NamedQSpec`. -/
def NamedQSpec.Free (x : Nat) (qs : NamedQSpec) : Prop :=
  x ∉ qs.binders ∧ (qs.head.Occurs x ∨ ∃ p ∈ qs.premises, p.Occurs x)

/-- Look up the first index of `x` in `binders`. -/
def indexOf? (x : Nat) : List Nat → Option Nat
  | [] => none
  | y :: ys => if y == x then some 0 else (indexOf? x ys).map (· + 1)

/-- Erase names to de Bruijn `Ty` given the binder list `binders` (mapped to `0 … |binders|-1`)
and an outer free-variable environment `env : Nat → Nat` (shifted by `|binders|`). -/
def NamedTy.toTy (binders : List Nat) (env : Nat → Nat) : NamedTy → Ty
  | .var x =>
    match indexOf? x binders with
    | some idx => .var idx
    | none => .var (env x + binders.length)
  | .con c => .con c
  | .app t u => .app (t.toTy binders env) (u.toTy binders env)

/-- Erase names in a `NamedCn` to a de Bruijn `Cn`. -/
def NamedCn.toCn (binders : List Nat) (env : Nat → Nat) (c : NamedCn) : Cn :=
  ⟨c.cls, c.args.map (NamedTy.toTy binders env)⟩

/-- Erase names in a `NamedQSpec` to a de Bruijn `QSpec`. -/
def NamedQSpec.toQSpec (env : Nat → Nat) (qs : NamedQSpec) : QSpec :=
  ⟨qs.binders.length, qs.premises.map (NamedCn.toCn qs.binders env),
    qs.head.toCn qs.binders env⟩

/-- Capture-avoiding α-renaming of `qs` by renaming map `f`: renames both the binder list
and all occurrences in `premises` and `head`. When `f` is injective on `binders` and fixes
free variables (and maps no binder onto a free variable), `toQSpec` is strictly preserved. -/
def NamedQSpec.alphaRename (f : Nat → Nat) (qs : NamedQSpec) : NamedQSpec :=
  ⟨qs.binders.map f, qs.premises.map (NamedCn.rename f), qs.head.rename f⟩

theorem indexOf?_map_inj {f : Nat → Nat} {bs : List Nat} {x : Nat}
    (hinj : ∀ y ∈ bs, f y = f x → y = x) :
    indexOf? (f x) (bs.map f) = indexOf? x bs := by
  induction bs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, indexOf?]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hfy : f y ≠ f x := fun h => hyx (hinj y List.mem_cons_self h)
      have h1 : (f y == f x) = false := beq_false_of_ne hfy
      have h2 : (y == x) = false := beq_false_of_ne hyx
      rw [h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun z hz => hinj z (List.mem_cons_of_mem _ hz))]

theorem indexOf?_eq_none_not_mem {x : Nat} {bs : List Nat}
    (h : indexOf? x bs = none) : x ∉ bs := by
  induction bs with
  | nil => intro hm; cases hm
  | cons y ys ih =>
    intro hm
    simp only [indexOf?] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · simp at h
    · split at h
      · cases h
      · cases h' : indexOf? x ys with
        | none => exact ih h' hm
        | some _ => rw [h'] at h; cases h

theorem NamedTy.rename_toTy {bs : List Nat} {env : Nat → Nat} {f : Nat → Nat} {t : NamedTy}
    (hinj : ∀ x, t.Occurs x → ∀ y ∈ bs, f y = f x → y = x)
    (hfree : ∀ x, t.Occurs x → x ∉ bs → f x = x) :
    (t.rename f).toTy (bs.map f) env = t.toTy bs env := by
  induction t with
  | con c => rfl
  | app t u iht ihu =>
    simp only [NamedTy.rename, NamedTy.toTy]
    rw [iht (fun x hx => hinj x (.inl hx)) (fun x hx => hfree x (.inl hx)),
      ihu (fun x hx => hinj x (.inr hx)) (fun x hx => hfree x (.inr hx))]
  | var x =>
    simp only [NamedTy.rename, NamedTy.toTy, List.length_map]
    rw [indexOf?_map_inj (hinj x rfl)]
    cases hidx : indexOf? x bs with
    | some idx => rfl
    | none => rw [hfree x rfl (indexOf?_eq_none_not_mem hidx)]

theorem NamedCn.rename_toCn {bs : List Nat} {env : Nat → Nat} {f : Nat → Nat} {c : NamedCn}
    (hinj : ∀ x, c.Occurs x → ∀ y ∈ bs, f y = f x → y = x)
    (hfree : ∀ x, c.Occurs x → x ∉ bs → f x = x) :
    (c.rename f).toCn (bs.map f) env = c.toCn bs env := by
  cases c with
  | mk cls args =>
    simp only [NamedCn.rename, NamedCn.toCn, List.map_map, Cn.mk.injEq, true_and]
    refine List.map_congr_left fun t ht => ?_
    exact NamedTy.rename_toTy
      (fun x hx => hinj x ⟨t, ht, hx⟩)
      (fun x hx => hfree x ⟨t, ht, hx⟩)

/-- **Capture-avoiding α-renaming theorem**: renaming bound variables of a named quantified
superclass by any map `f` that is injective against `binders` (avoiding capture of free
variables) and fixes all free variables yields the exact same de Bruijn `QSpec`. -/
theorem NamedQSpec.alphaRename_toQSpec {qs : NamedQSpec} {env : Nat → Nat} {f : Nat → Nat}
    (hinj : ∀ x, (qs.head.Occurs x ∨ ∃ p ∈ qs.premises, p.Occurs x) →
      ∀ y ∈ qs.binders, f y = f x → y = x)
    (hfree : ∀ x, qs.Free x → f x = x) :
    (qs.alphaRename f).toQSpec env = qs.toQSpec env := by
  simp only [NamedQSpec.alphaRename, NamedQSpec.toQSpec, List.length_map, List.map_map,
    QSpec.mk.injEq, true_and]
  constructor
  · refine List.map_congr_left fun p hp => ?_
    exact NamedCn.rename_toCn
      (fun x hx => hinj x (.inr ⟨p, hp, hx⟩))
      (fun x hx hnb => hfree x ⟨hnb, .inr ⟨p, hp, hx⟩⟩)
  · exact NamedCn.rename_toCn
      (fun x hx => hinj x (.inl hx))
      (fun x hx hnb => hfree x ⟨hnb, .inl hx⟩)

/-! ### 2. Binder-permutation α-equivalence `QSpec.AlphaEquiv` -/

theorem QSpec.AlphaEquiv.refl (qs : QSpec) : qs.AlphaEquiv qs := by
  refine ⟨rfl, id, id, fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ => rfl, ?_, Cn.ren_id qs.head⟩
  conv => rhs; rw [← List.map_id qs.premises]
  exact List.map_congr_left fun c _ => Cn.ren_id c

theorem QSpec.AlphaEquiv.symm {qs₁ qs₂ : QSpec} (h : qs₁.AlphaEquiv qs₂) :
    qs₂.AlphaEquiv qs₁ := by
  obtain ⟨hk, π, πi, h1, h2, h3, h4, h5, h6, hps, hhd⟩ := h
  refine ⟨hk.symm, πi, π, hk ▸ h2, hk ▸ h1, hk ▸ h4, hk ▸ h3, h6, h5, ?_, ?_⟩
  · rw [← hps, List.map_map]
    conv => rhs; rw [← List.map_id qs₁.premises]
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_def, Cn.ren_ren]
    have : (fun n => πi (π n)) = id := funext h5
    rw [this, Cn.ren_id]; rfl
  · rw [← hhd, Cn.ren_ren]
    have : (fun n => πi (π n)) = id := funext h5
    rw [this, Cn.ren_id]

theorem QSpec.AlphaEquiv.trans {qs₁ qs₂ qs₃ : QSpec}
    (h₁ : qs₁.AlphaEquiv qs₂) (h₂ : qs₂.AlphaEquiv qs₃) : qs₁.AlphaEquiv qs₃ := by
  obtain ⟨hk₁, π₁, π₁i, a1, a2, a3, a4, a5, a6, hps₁, hhd₁⟩ := h₁
  obtain ⟨hk₂, π₂, π₂i, b1, b2, b3, b4, b5, b6, hps₂, hhd₂⟩ := h₂
  refine ⟨hk₁.trans hk₂, fun n => π₂ (π₁ n), fun n => π₁i (π₂i n),
    fun n hn => hk₁ ▸ b1 _ (hk₁ ▸ a1 n hn),
    fun n hn => a2 _ (hk₁ ▸ b2 _ (hk₁ ▸ hn)),
    fun n hn => by dsimp only; rw [a3 n hn, b3 n (hk₁ ▸ hn)],
    fun n hn => by dsimp only; rw [b4 n (hk₁ ▸ hn), a4 n hn],
    fun n => by dsimp only; rw [b5, a5],
    fun n => by dsimp only; rw [a6, b6], ?_, ?_⟩
  · rw [← hps₂, ← hps₁, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    exact (Cn.ren_ren c π₁ π₂).symm
  · rw [← hhd₂, ← hhd₁, Cn.ren_ren]

/-- `QSpec.AlphaEquiv` is preserved by outer capture-avoiding type substitution `QSpec.subst`. -/
theorem QSpec.AlphaEquiv.subst {qs₁ qs₂ : QSpec} (θ : Nat → Ty) (h : qs₁.AlphaEquiv qs₂) :
    (qs₁.subst θ).AlphaEquiv (qs₂.subst θ) := by
  obtain ⟨hk, π, πi, h1, h2, h3, h4, h5, h6, hps, hhd⟩ := h
  have hcomm : ∀ c : Cn, (c.subst (liftTy qs₁.k θ)).ren π = (c.ren π).subst (liftTy qs₁.k θ) := by
    intro c
    rw [Cn.ren_subst, Cn.subst_ren]
    congr 1
    funext n
    simp only [liftTy]
    by_cases hn : n < qs₁.k
    · rw [ite_eq_left hn, ite_eq_left (h1 n hn)]; rfl
    · rw [ite_eq_right hn, h3 n (Nat.le_of_not_lt hn), ite_eq_right hn, Ty.ren_ren]
      congr 1
      funext m
      exact h3 (m + qs₁.k) (by omega)
  refine ⟨hk, π, πi, h1, h2, h3, h4, h5, h6, ?_, ?_⟩
  · simp only [QSpec.subst, ← hk, List.map_map]
    rw [← hps, List.map_map]
    refine List.map_congr_left fun c _ => hcomm c
  · simp only [QSpec.subst, ← hk, ← hhd]
    exact hcomm qs₁.head

/-- **Instantiation invariance under α-equivalence**: if `qs₁` and `qs₂` are α-equivalent via `π`,
then instantiating `qs₁` at `ts ∘ π` yields the exact same premises and head as instantiating
`qs₂` at `ts`. -/
theorem QSpec.AlphaEquiv.inst_eq {qs₁ qs₂ : QSpec} (h : qs₁.AlphaEquiv qs₂) (ts : Nat → Ty) :
    ∃ ts', qs₁.instPremises ts' = qs₂.instPremises ts ∧ qs₁.instHead ts' = qs₂.instHead ts := by
  obtain ⟨hk, π, πi, h1, h2, h3, h4, h5, h6, hps, hhd⟩ := h
  refine ⟨fun j => ts (π j), ?_, ?_⟩
  · simp only [QSpec.instPremises, ← hps, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_def, Cn.subst_ren]
    congr 1
    funext n
    simp only [instQ, ← hk]
    by_cases hn : n < qs₁.k
    · rw [ite_eq_left hn, ite_eq_left (h1 n hn)]
    · rw [ite_eq_right hn, h3 n (Nat.le_of_not_lt hn), ite_eq_right hn]
  · simp only [QSpec.instHead, ← hhd, Cn.subst_ren]
    congr 1
    funext n
    simp only [instQ, ← hk]
    by_cases hn : n < qs₁.k
    · rw [ite_eq_left hn, ite_eq_left (h1 n hn)]
    · rw [ite_eq_right hn, h3 n (Nat.le_of_not_lt hn), ite_eq_right hn]

/-- Bidirectional instantiation equivalence: α-equivalent `QSpec`s generate the exact same set
of `(premises, head)` instances. -/
theorem QSpec.AlphaEquiv.inst_iff {qs₁ qs₂ : QSpec} (h : qs₁.AlphaEquiv qs₂)
    (ps : List Cn) (hd : Cn) :
    (∃ ts₁, qs₁.instPremises ts₁ = ps ∧ qs₁.instHead ts₁ = hd) ↔
    (∃ ts₂, qs₂.instPremises ts₂ = ps ∧ qs₂.instHead ts₂ = hd) := by
  constructor
  · rintro ⟨ts₁, rfl, rfl⟩
    obtain ⟨ts₂, h1, h2⟩ := h.symm.inst_eq ts₁
    exact ⟨ts₂, h1, h2⟩
  · rintro ⟨ts₂, rfl, rfl⟩
    obtain ⟨ts₁, h1, h2⟩ := h.inst_eq ts₂
    exact ⟨ts₁, h1, h2⟩

/-- α-equivalent `QSpec`s match the exact same queries `Q` under variance-directed `QServes`. -/
theorem QSpec.AlphaEquiv.same_match {P : QProg} {qs₁ qs₂ : QSpec} (h : qs₁.AlphaEquiv qs₂)
    {Q : Cn} :
    (∃ ts₁, QServes P Q (qs₁.instHead ts₁)) ↔ (∃ ts₂, QServes P Q (qs₂.instHead ts₂)) := by
  constructor
  · rintro ⟨ts₁, hs⟩
    obtain ⟨ts₂, -, heq⟩ := h.symm.inst_eq ts₁
    exact ⟨ts₂, heq.symm ▸ hs⟩
  · rintro ⟨ts₂, hs⟩
    obtain ⟨ts₁, -, heq⟩ := h.inst_eq ts₂
    exact ⟨ts₁, heq.symm ▸ hs⟩

end Flick.Elab
