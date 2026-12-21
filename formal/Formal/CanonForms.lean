import Formal.ValueTyping
import Formal.NominalResults

/-!
# Canonical forms (L1)
-/

namespace Flick

variable {S : Sig}

def Tm.args : Tm → Nat
  | .app f _ => f.args + 1
  | _ => 0

/-- The kinds a value's type can have, read from the value's head. -/
def VKind (e : Tm) (k : Nat) : Prop :=
  match e.head with
  | .ctor _ => k = 1 ∨ k = 3 ∨ k = 7
  -- `leaseOf` applied once is a lease, a value of a nominal type
  | .const c => k = 1 ∨ c = .leaseOf ∧ e.args = 1 ∧ (k = 3 ∨ k = 7)
  | .lam _ | .fix _ | .kont _ _ => k = 1
  | .lit _ => k = 0
  | .loc _ => k = 2 ∨ k = 15
  | .rnil | .rcons .. => k = 4
  | .task _ => k = 5
  | .cap _ => k = 10
  | .own _ => k = 11
  | .drec .. => k = 13
  | _ => True

/-- The kinds `VKind` allows a binary constant applied once. -/
theorem Const.vkind_res {c : Const} {k n : Nat} (hn : n = 1)
    (h : k = c.resKind ∨ c = .leaseOf ∧ k = 7) : k = 1 ∨ c = .leaseOf ∧ n = 1 ∧ (k = 3 ∨ k = 7) := by
  rcases h with h | ⟨rfl, h⟩
  · subst h; cases c <;> simp [Const.resKind, hn]
  · exact .inr ⟨rfl, hn, .inr h⟩

theorem Typ.vkind {Ψ Θ Γ e J} (h : Typ S Ψ Θ Γ e J) : Value e → ∀ {T φ}, J = .ex T φ →
    ¬ T.isAll → T.kind ≠ 17 → VKind e T.kind := by
  induction h with
  | conv _ he ih =>
    intro hv _ _ hJ hA hk; cases hJ
    rw [← he.kind]
    exact ih hv rfl (fun h => hA (he.isAll.mp h)) (by rw [he.kind]; exact hk)
  | allI => intro _ _ _ hJ h _; cases hJ; exact (h trivial).elim
  | funcRef => intro _ _ _ hJ _ hk; cases hJ; exact (hk rfl).elim
  | lam _ _ hT => intro _ _ _ hJ _ _; cases hJ; simp only [VKind, Tm.head]; rw [← hT.kind]; rfl
  | fix _ _ hT => intro _ _ _ hJ _ _; cases hJ; simp only [VKind, Tm.head]; rw [← hT.kind]; rfl
  | task _ _ _ hT => intro _ _ _ hJ _ _; cases hJ; simp only [VKind, Tm.head]; rw [← hT.kind]; rfl
  | cap => intro _ _ _ hJ _ _; cases hJ; rfl
  | own => intro _ _ _ hJ _ _; cases hJ; rfl
  | lit => intro _ _ _ hJ _ _; cases hJ; rfl
  | loc => intro _ _ _ hJ _ _; cases hJ; exact .inl rfl
  | lazyLoc => intro _ _ _ hJ _ _; cases hJ; exact .inr rfl
  | rnil => intro _ _ _ hJ _ _; cases hJ; rfl
  | rcons => intro _ _ _ hJ _ _; cases hJ; rfl
  | drec _ _ _ _ hT => intro _ _ _ hJ _ _; cases hJ; simp only [VKind, Tm.head]; rw [← hT.kind]; rfl
  | const _ hT =>
    intro _ _ _ hJ _ _; cases hJ
    simp only [VKind, Tm.head]; rw [← hT.kind, Const.ty_kind _ _]; exact .inl rfl
  | perform _ _ hT =>
    intro _ _ _ hJ _ _; cases hJ
    simp only [VKind, Tm.head]; rw [← hT.kind]; exact .inl rfl
  | kont _ _ hT => intro _ _ _ hJ _ _; cases hJ; simp only [VKind, Tm.head]; rw [← hT.kind]; rfl
  | ctor _ _ _ hT =>
    intro _ _ _ hJ _ _; cases hJ
    simp only [VKind, Tm.head]; rw [← hT.kind]; unfold Sig.ctorTyR
    rcases Ty.arrows_kind _ _ _ with h | h <;> rw [h] <;> simp
  | errVal _ hU _ ih =>
    intro hv _ _ hJ _ _; cases hJ
    have ih' := ih hv rfl (Ty.not_all_of_hd hU) (by rw [Ty.kind_of_hd hU]; decide)
    rw [Ty.kind_of_hd hU] at ih'
    revert ih'
    simp only [VKind, Ty.kind]
    split
    · intro; simp
    · intro h
      rcases h with h | ⟨hc, ha, -⟩
      · cases h
      · exact .inr ⟨hc, ha, by simp⟩
    all_goals simp
  | app hf ha hψ hT _ _ =>
    intro hv _ _ hJ hA hk; cases hJ
    have hs := (Typ.app hf ha hψ hT).shape hv rfl
    cases hv with
    | ctorApp _ hK _ =>
      rcases hs.2 _ hK hA hk with ⟨U, us, hU, hs'⟩ | ⟨_, _, _, h', -⟩
      · obtain ⟨K', _, _, T₀, ts', _, _, rfl⟩ := hs'.false_arrows
        have := Ty.arrows_kind (ts'.map (Ty.substT (instT us))) T₀
          ((S.res K').map (Ty.substT (instT us)))
        simp only [Ty.arrows_substT, Ty.tcon_substT] at hU
        simp only [VKind, Tm.head, hK]; rw [← hU.kind]; omega
      · rw [h']; simp [VKind, Tm.head, hK, Ty.kind]
    | constApp hc _ =>
      simp only [VKind, Tm.head]
      exact Const.vkind_res (by simp [Tm.args]) ((Typ.app hf ha hψ hT).constApp_kind hc hA hk)
  | _ => intro hv _ _ hJ _ _; cases hJ <;> cases hv

theorem Ty.tcon_not_eff (T : Name) (us : List Ty) : ∀ r e t C, Ty.tcon T us ≠ .eff r e t C := by
  intro r e t C h
  have := Ty.tcon_kind T us; rw [h] at this; cases this

/-- Subtyping keeps the final type of data, up to widening its hidden row. -/
theorem LeLive.res_tcon {a b : Ty} {T : Name} {us : List Ty}
    (h : LeLive S a b) (ha : a.res = Ty.tcon T us) :
    ∃ us', b.res = Ty.tcon T us' ∧ S.Vary T us us' := by
  induction h with
  | refl => exact ⟨us, ha, .refl⟩
  | equiv he =>
    obtain ⟨vs, hb, hv⟩ := he.res_tcon ha
    exact ⟨vs, hb, .of_equiv hv⟩
  | arrow _ _ _ _ _ ih => exact ih ha
  | eff => exact absurd ha.symm (Ty.tcon_not_eff _ _ _ _ _ _)
  | rcons => exact absurd ha Ty.rcons_ne_tcon
  | hide hi hl heq hsub ha' hb' =>
    subst ha'; subst hb'
    rw [Ty.tcon_res] at ha ⊢
    obtain ⟨rfl, rfl⟩ := Ty.tcon_eq ha
    exact ⟨_, rfl, .of_hide hi hl heq hsub⟩
  | data hl hr hp hn hi ha' hb' =>
    subst ha'; subst hb'
    rw [Ty.tcon_res] at ha ⊢
    obtain ⟨rfl, rfl⟩ := Ty.tcon_eq ha
    exact ⟨_, rfl, hl, hr, hp, hn, hi⟩
  | dict => exact absurd ha Ty.dict_ne_tcon

theorem LeLive.res_tcon' {a b : Ty} {T : Name} {us : List Ty}
    (h : LeLive S a b) (hb : b.res = Ty.tcon T us) :
    ∃ us₀, a.res = Ty.tcon T us₀ ∧ S.Vary T us₀ us := by
  induction h with
  | refl => exact ⟨us, hb, .refl⟩
  | equiv he =>
    obtain ⟨vs, ha, hv⟩ := he.symm.res_tcon hb
    exact ⟨vs, ha, .of_equiv hv.symm⟩
  | arrow _ _ _ _ _ ih => exact ih hb
  | eff => exact absurd hb.symm (Ty.tcon_not_eff _ _ _ _ _ _)
  | rcons => exact absurd hb Ty.rcons_ne_tcon
  | hide hi hl heq hsub ha' hb' =>
    subst ha'; subst hb'
    rw [Ty.tcon_res] at hb ⊢
    obtain ⟨rfl, rfl⟩ := Ty.tcon_eq hb
    exact ⟨_, rfl, .of_hide hi hl heq hsub⟩
  | data hl hr hp hn hi ha' hb' =>
    subst ha'; subst hb'
    rw [Ty.tcon_res] at hb ⊢
    obtain ⟨rfl, rfl⟩ := Ty.tcon_eq hb
    exact ⟨_, rfl, hl, hr, hp, hn, hi⟩
  | dict => exact absurd hb Ty.dict_ne_tcon

/-- No constructor builds a lease (`Sig.lease_free`), so a value with a constructor at its head
is never of a lease's type. -/
theorem Typ.ctor_not_lease {Ψ Θ Γ v U φ K} (hv : Value v) (hK : v.head = .ctor K)
    (h : Typ S Ψ Θ Γ v (.ex U φ)) (hU : U.hd = .adt Ty.leaseName) : False := by
  have hk : U.kind = 3 := Ty.kind_of_hd hU
  rcases (h.shape hv rfl).2 K hK (Ty.not_all_of_hd hU) (by rw [hk]; decide) with
    ⟨U', us, hl, hs⟩ | ⟨_, _, _, he, -⟩
  · obtain ⟨K', k, ts, T₀, ts', -, hS, rfl⟩ := hs.false_arrows
    simp only [Ty.arrows_substT, Ty.tcon_substT] at hl
    cases ts' with
    | nil =>
      simp only [List.map_nil, Ty.arrows] at hl
      obtain ⟨us', hres, -⟩ := hl.res_tcon (Ty.tcon_res _ _)
      have hU' : U.res = U := by
        cases U with
        | arrow => simp [Ty.hd] at hU
        | _ => rfl
      rw [hU'] at hres
      rw [hres, Ty.tcon_hd] at hU
      injection hU with hT
      exact S.lease_free K' k ts _ hS hT
    | cons => have := hl.kind; rw [hk] at this; simp [Ty.arrows, Ty.kind] at this
  · subst he; simp [Ty.hd] at hU

/-- L1 for functions. -/
theorem canonical_arrow {Ψ Θ Γ v a ψ t C φ} (hv : Value v)
    (h : Typ S Ψ Θ Γ v (.ex (.arrow a ψ t C) φ)) :
    (∃ b, v = .lam b) ∨ (∃ f, v = .fix f) ∨ (∃ K, v.head = .ctor K) ∨ (∃ c, v = .const c) ∨
      (∃ c w, v = .app (.const c) w ∧ c.arity = 2 ∧ c ≠ .leaseOf ∧ Value w) ∨
      ∃ p ℓ, v = .kont p ℓ := by
  have hk := h.vkind hv rfl (by simp [Ty.isAll]) (by simp [Ty.kind])
  cases hv with
  | lam => exact .inl ⟨_, rfl⟩
  | fix => exact .inr (.inl ⟨_, rfl⟩)
  | ctor => exact .inr (.inr (.inl ⟨_, rfl⟩))
  | ctorApp _ hf _ => exact .inr (.inr (.inl ⟨_, hf⟩))
  | const => exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
  | constApp hc hw =>
    -- a lease is no function
    exact .inr (.inr (.inr (.inr (.inl ⟨_, _, rfl, hc, h.constApp_ne_lease hc, hw⟩))))
  | kont => exact .inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩))))
  | _ => simp [VKind, Tm.head, Ty.kind] at hk

/-- L1 for references. -/
theorem canonical_ref {Ψ Θ Γ v t φ} (hv : Value v) (h : Typ S Ψ Θ Γ v (.ex (.ref t) φ)) :
    ∃ l u, v = .loc l ∧ Ψ[l]? = some u ∧ Ty.Equiv u t := by
  have hk := h.vkind hv rfl (by simp [Ty.isAll]) (by simp [Ty.kind])
  cases hv with
  | loc =>
    obtain ⟨u, hu, he⟩ := h.loc_ref _ _ _ rfl rfl
    exact ⟨_, u, rfl, hu, he⟩
  | ctorApp _ hf _ => simp [VKind, Tm.head, hf, Ty.kind] at hk
  | constApp =>
    simp [VKind, Tm.head, Ty.kind] at hk
  | _ => simp [VKind, Tm.head, Ty.kind] at hk

/-- L1 for functions without captures: a value of `FuncRef u` is a value of `u`, as
(FuncRef-In) typed it; no other rule gives a value that type. -/
theorem Typ.funcRef_val {Ψ Θ Γ e J} (h : Typ S Ψ Θ Γ e J) :
    Value e → ∀ {u φ}, J = .ex (.funcRef u) φ → Typ S Ψ Θ Γ e (.ex u φ) := by
  induction h with
  | conv _ he ih =>
    intro hv u φ hJ; cases hJ
    obtain ⟨u', rfl, hu⟩ := he.funcRef_right
    exact (ih hv rfl).conv hu
  | funcRef ht _ => intro _ u φ hJ; cases hJ; exact ht
  | lam _ _ hT | fix _ _ hT | task _ _ _ hT | perform _ _ hT | kont _ _ hT | drec _ _ _ _ hT =>
    intro _ u φ hJ; cases hJ; have := hT.kind; simp [Ty.kind] at this
  | const _ hT =>
    intro _ u φ hJ; cases hJ; have := hT.kind; rw [Const.ty_kind] at this; simp [Ty.kind] at this
  | ctor _ _ _ hT =>
    intro _ u φ hJ; cases hJ; have := hT.kind; unfold Sig.ctorTyR at this
    rcases Ty.arrows_kind _ _ _ with h | h <;> rw [h] at this <;> simp [Ty.kind] at this
  | app hf _ _ hT _ _ =>
    intro hv u φ hJ; cases hJ
    exfalso
    have hk : _ = 17 := hT.kind
    cases hv with
    | ctorApp hvf hK _ =>
      rcases (hf.shape hvf rfl).2 _ hK (by simp [Ty.isAll]) (by simp [Ty.kind]) with
        ⟨U, us, hU, hs⟩ | ⟨_, _, _, h, _⟩
      · obtain ⟨_, _, _, T₀, ts', _, _, rfl⟩ := hs.false_arrows
        cases ts' with
        | nil =>
          simp only [Ty.arrows, Ty.tcon_substT] at hU
          have := hU.kind
          rw [Ty.tcon_kind] at this; cases this
        | cons g ts'' =>
          simp only [Ty.arrows, Ty.substT, Caps.none_substT] at hU
          obtain ⟨_, _, _, _, he, _, _, lt, -⟩ := hU.arrow_left
          cases he
          have := lt.kind
          rw [hk, Ty.arrows_substT, Ty.tcon_substT] at this
          rcases Ty.arrows_kind _ _ _ with h | h <;> rw [h] at this <;> cases this
      · cases h
    | constApp hc _ =>
      rcases hf.constArrow_kind13 hc with h | h <;> omega
  | _ => intro hv u φ hJ; cases hJ <;> cases hv

/-- L1 for lazies. -/
theorem canonical_lazy {Ψ Θ Γ v r ε t C φ} (hv : Value v)
    (h : Typ S Ψ Θ Γ v (.ex (.lazy r ε t C) φ)) :
    ∃ l r' ε' u, v = .loc l ∧ Ψ[l]? = some (.lazyCell r' ε' u C) ∧ Ty.Equiv r' r ∧
      Ty.Equiv ε' ε ∧ Ty.Equiv u t := by
  have hk := h.vkind hv rfl (by simp [Ty.isAll]) (by simp [Ty.kind])
  cases hv with
  | loc =>
    obtain ⟨r', ε', u, hu, hr, hε, he⟩ := h.loc_lazy _ _ _ _ _ _ rfl rfl
    exact ⟨_, r', ε', u, rfl, hu, hr, hε, he⟩
  | ctorApp _ hf _ => simp [VKind, Tm.head, hf, Ty.kind] at hk
  | constApp => simp [VKind, Tm.head, Ty.kind] at hk
  | _ => simp [VKind, Tm.head, Ty.kind] at hk

/-- No value has the type the store gives a lazy cell. -/
theorem Typ.value_not_cell {Ψ Θ Γ v r ε t C φ} (hv : Value v)
    (h : Typ S Ψ Θ Γ v (.ex (.lazyCell r ε t C) φ)) : False := by
  have hk := h.vkind hv rfl (by simp [Ty.isAll]) (by simp [Ty.kind])
  cases hv with
  | ctorApp _ hf _ => simp [VKind, Tm.head, hf, Ty.kind] at hk
  | _ => simp [VKind, Tm.head, Ty.kind] at hk

/-- L1 for computations. -/
theorem canonical_eff {Ψ Θ Γ v r ε t C φ} (hv : Value v)
    (h : Typ S Ψ Θ Γ v (.ex (.eff r ε t C) φ)) :
    ∃ e t₀ ψ, v = .task e ∧ Typ S Ψ Θ Γ e (.ex t₀ ψ) ∧ ψ.le (Stage.use (.rt r.asRow ε.asRow) C) ∧
      LeLive S t₀ t := by
  have hk := h.vkind hv rfl (by simp [Ty.isAll]) (by simp [Ty.kind])
  cases hv with
  | task =>
    obtain ⟨t₀, ψ, he, hψ, hT⟩ := h.task_eff _ _ _ _ _ _ rfl rfl
    exact ⟨_, t₀, ψ, rfl, he, hψ, hT⟩
  | ctorApp _ hf _ => simp [VKind, Tm.head, hf, Ty.kind] at hk
  | constApp =>
    simp [VKind, Tm.head, Ty.kind] at hk
  | _ => simp [VKind, Tm.head, Ty.kind] at hk

theorem canonical_unit {Ψ Θ Γ v φ} (hv : Value v) (h : Typ S Ψ Θ Γ v (.ex (.base .unit) φ)) :
    v = .lit .unit := by
  have hs := (h.shape hv rfl).1
  generalize hT : Ty.base Base.unit = T at hs
  cases hs with
  | hidden h => subst hT; cases h
  | @lit l => cases l <;> simp [Lit.base] at hT; rfl
  | adt _ _ h => subst hT; simp [Ty.hd] at h
  | _ => cases hT

theorem canonical_int {Ψ Θ Γ v φ} (hv : Value v) (h : Typ S Ψ Θ Γ v (.ex (.base .int) φ)) :
    ∃ n, v = .lit (.int n) := by
  have hs := (h.shape hv rfl).1
  generalize hT : Ty.base Base.int = T at hs
  cases hs with
  | hidden h => subst hT; cases h
  | @lit l => cases l <;> simp [Lit.base] at hT; exact ⟨_, rfl⟩
  | adt _ _ h => subst hT; simp [Ty.hd] at h
  | _ => cases hT

/-- L1 for owners. -/
theorem canonical_owner {Ψ Θ Γ v s φ} (hv : Value v) (h : Typ S Ψ Θ Γ v (.ex (.owner s) φ)) :
    ∃ p, v = .own p ∧ s = .rg p := by
  have hk := h.vkind hv rfl (by simp [Ty.isAll]) (by simp [Ty.kind])
  cases hv with
  | own => exact ⟨_, rfl, h.own_owner _ _ _ rfl rfl⟩
  | ctorApp _ hf _ => simp [VKind, Tm.head, hf, Ty.kind] at hk
  | constApp =>
    simp [VKind, Tm.head, Ty.kind] at hk
  | _ => simp [VKind, Tm.head, Ty.kind] at hk

/-- L1 for capabilities. -/
theorem canonical_hnd {Ψ Θ Γ v s φ} (hv : Value v) (h : Typ S Ψ Θ Γ v (.ex (.hnd s) φ)) :
    ∃ p, v = .cap p ∧ s = .rg p := by
  have hk := h.vkind hv rfl (by simp [Ty.isAll]) (by simp [Ty.kind])
  cases hv with
  | cap => exact ⟨_, rfl, h.cap_hnd _ _ _ rfl rfl⟩
  | ctorApp _ hf _ => simp [VKind, Tm.head, hf, Ty.kind] at hk
  | constApp =>
    simp [VKind, Tm.head, Ty.kind] at hk
  | _ => simp [VKind, Tm.head, Ty.kind] at hk

/-- L1 for records: field lookup and update succeed. -/
theorem Shp.field {fl R v l t} (h : Shp S fl R v) (hf : fl = true) (hR : R.field l = some t) :
    (∃ w, v.field l = some w) ∧ ∀ w, ∃ v', v.setField l w = some v' := by
  induction h with
  | rcons _ _ _ ih₂ =>
    simp only [Ty.field] at hR
    split at hR
    · next he => subst he; simp [Tm.field, Tm.setField]
    · next he =>
      obtain ⟨⟨w, hw⟩, hs⟩ := ih₂ rfl hR
      refine ⟨⟨w, by simp [Tm.field, he, hw]⟩, fun w' => ?_⟩
      obtain ⟨v', hv'⟩ := hs w'
      exact ⟨_, by simp only [Tm.setField, he, ite_false, hv', Option.map_some]; rfl⟩
  | head => cases hf
  | app => cases hf
  | hidden ho =>
    cases ‹Ty› <;> first | (simp [Ty.Opaque, Ty.hd] at ho; done) | (simp [Ty.field] at hR; done)
  | lit => simp [Ty.field] at hR
  | rnil => simp [Ty.field] at hR
  | adt _ _ h => cases ‹Ty› <;> first | (simp [Ty.hd] at h; done) | (simp [Ty.field] at hR; done)
  | err | errOpen => simp [Ty.field] at hR

/-- A binary constant applied once is at `Errors ε` only by (Errors-In): a lease is the value of
an error `Lease`. -/
private theorem Typ.constErrCore {Ψ Θ Γ e J} (h : Typ S Ψ Θ Γ e J) :
    ∀ c w ε φ, e = .app (.const c) w → c.arity = 2 → J = .ex (.errors ε) φ →
      ∃ E U, U.hd = .adt E ∧ Typ S Ψ Θ Γ e (.ex U φ) ∧ Row.Sub (Row.err E U) ε.asRow := by
  induction h with
  | conv _ he ih =>
    intro c w ε φ hc hA hJ; cases hJ
    obtain ⟨ε', rfl, hε⟩ := he.errors_right
    obtain ⟨E, U, hU, ht, hr⟩ := ih c w ε' _ hc hA rfl
    exact ⟨E, U, hU, ht, by rw [← hε.asRow]; exact hr⟩
  | errVal h₀ hU hE _ => intro c w ε φ _ _ hJ; cases hJ; exact ⟨_, _, hU, h₀, hE⟩
  | app hf _ _ hT =>
    intro c w ε φ hc hA hJ; cases hc; cases hJ
    have := hT.kind
    rcases hf.constArrow_kind13 hA with h | h <;> rw [h] at this <;> cases this
  | allI => intro c w ε φ _ _ hJ; cases hJ
  | funcRef => intro c w ε φ _ _ hJ; cases hJ
  | _ => intro c w ε φ hc _ _; cases hc

/-- L1 for errors: a value of `Errors ε` is a value of an error in `ε`, a constructor or a lease
(`Ty.lease`, which (Errors-In) may type as an error too), at a type whose `⌈·⌉` is within the
atoms of `ε`. -/
theorem canonical_errors {Ψ Θ Γ v ε φ} (hv : Value v) (h : Typ S Ψ Θ Γ v (.ex (.errors ε) φ)) :
    ∃ T U, ((∃ K k ts, v.head = .ctor K ∧ S.ctor K = some (k, ts, T)) ∨
        v.head = .const .leaseOf) ∧ ε.asRow (.nm T U.classOf) ∧
      U.hd = .adt T ∧ Typ S Ψ Θ Γ v (.ex U .pure) ∧ Row.Sub (Row.err T U) ε.asRow := by
  have hk := h.vkind hv rfl (by simp [Ty.isAll]) (by simp [Ty.kind])
  have hs := fun K hK hA => (h.shape hv rfl).2 K hK hA (by simp [Ty.kind])
  obtain ⟨K, hK⟩ | hl : (∃ K, v.head = .ctor K) ∨ v.head = .const .leaseOf := by
    cases hv with
    | ctor => exact .inl ⟨_, rfl⟩
    | ctorApp _ hf _ => exact .inl ⟨_, hf⟩
    | constApp =>
      simp only [VKind, Tm.head, Ty.kind] at hk
      rcases hk with hk | ⟨hc, -⟩
      · cases hk
      · exact .inr (by simp [Tm.head, hc])
    | _ => simp [VKind, Tm.head, Ty.kind, Tm.args] at hk
  rotate_left
  · cases hv with
    | constApp hA _ =>
      obtain ⟨E, U, hU, ht, hr⟩ := h.constErrCore _ _ _ _ rfl hA rfl
      exact ⟨E, U, .inr hl, hr _ (.inl rfl), hU, ht.valueAny (.constApp hA ‹_›) _, hr⟩
    | _ => simp_all [Tm.head, VKind, Tm.args, Ty.kind]
  rcases hs K hK (by simp [Ty.isAll]) with ⟨U, us, hU, hs'⟩ | ⟨_, E, U, he, hUE, hs', hty, hsub⟩
  · obtain ⟨K', k, _, T₀, ts', _, _, rfl⟩ := hs'.false_arrows
    simp only [Ty.arrows_substT, Ty.tcon_substT] at hU
    have h₁ := Ty.arrows_kind (ts'.map (Ty.substT (instT us))) T₀ ((S.res K').map (Ty.substT (instT us)))
    rw [hU.kind] at h₁; simp [Ty.kind] at h₁
  · cases he
    cases hs' with
    | hidden ho =>
      simp only [Ty.Opaque, hUE] at ho; subst ho
      exact (hty.ctor_not_lease hv hK hUE).elim
    | adt hsp hU₁ hU₂ =>
      rw [hUE] at hU₂; cases hU₂
      obtain ⟨K', k, ts, T, ts', hK', hS, rfl⟩ := hsp.false_arrows
      rw [hK] at hK'; cases hK'
      cases ts' with
      | nil =>
        simp only [Ty.arrows, Ty.tcon_hd] at hU₁; cases hU₁
        exact ⟨_, U, .inl ⟨K, k, ts, hK, hS⟩, hsub _ (.inl rfl), hUE, hty.valueAny hv _, hsub⟩
      | cons => simp [Ty.arrows, Ty.hd] at hU₁
    | lit | rnil | rcons | err | errOpen => simp [Ty.hd] at hUE

end Flick
