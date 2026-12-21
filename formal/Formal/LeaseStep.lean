import Formal.ScopeRun
import Formal.LeaseCanon
import Formal.TySubst

/-!
# Preservation of the lease steps

`useLease v f` steps to a `scope` whose body gives `f` a lease of `v` for the scope's region:
it types as the body of `Scope.run` does (`scopeRun_body`), the owner of the region going into
the field `own` of the lease instead of being the argument (`useLease_body`). `leaseGet` of a
lease gives its field `val`, of a type below the lease's (`leaseGet_val`).
-/

namespace Flick

variable {S : Sig}

/-- Subtyping between leases keeps the value's type below: `Lease` is covariant or invariant in
its value (`Sig.lease_var`) and hides nothing of it (`Sig.lease_hidden`). -/
theorem LeLive.lease_val {s t s' t' : Ty} (h : LeLive S (Ty.lease s t) (Ty.lease s' t')) :
    LeLive S t t' := by
  obtain ⟨us, hres, hv⟩ := h.res_tcon (Ty.tcon_res Ty.leaseName [s, t])
  have h2 : (Ty.lease s' t').res = Ty.tcon Ty.leaseName [s', t'] := Ty.tcon_res Ty.leaseName [s', t']
  rw [h2] at hres
  obtain ⟨-, rfl⟩ := Ty.tcon_eq hres
  have hh : S.hidden Ty.leaseName ≠ some 1 := by rw [S.lease_hidden]; simp
  rcases S.lease_var with hp | hi
  · exact hv.2.2.1 1 t t' rfl rfl hh hp
  · exact .equiv (hv.2.2.2.2 1 t t' rfl rfl hh hi)

/-- A closed value, typed under one more type binder and one more term variable. -/
theorem Typ.shift_closed {Ψ Θ v s φ} (hv : Value v) (h : Typ S Ψ Θ [] v (.ex s φ)) (σ : Scheme) :
    Typ S (Ψ.map (Ty.up 1)) (Θ.substT (shiftV 1)) [σ] (v.rename (· + 1)) (.ex (s.up 1) .pure) := by
  have h' := (h.valueAny hv .pure).substT (shiftV 1) (Fits.noIns (h.noIns hv) fun _ => rfl)
  have hup : Ty.up 1 = Ty.substT (shiftV 1) := funext (Ty.up_def 1)
  simp only [List.map_nil, Flick.J.substT, Stage.substT] at h'
  rw [hup]
  exact h'.rename fun _ _ hj => by simp at hj

/-- The step of `useLease v f` keeps the type, for closed values `v` and `f`. -/
theorem useLease_body {Ψ Θ v f s t T φ φ₀ φ₁} {r ε : Ty} {C : Caps} (hv : Value v) (hf : Value f)
    (hs : Typ S Ψ Θ [] v (.ex s φ₁))
    (h : Typ S Ψ Θ [] f (.ex (.all 1 (.arrow (Ty.lease (.tvar 0) (s.up 1))
      (.rtob (.run (.caps (Ty.tvar 0).reach) (r.up 1)) (.tvar 0) (ε.up 1))
      (t.up 1) (C.substT (shiftV 1)))) φ₀))
    (hφ : (Stage.rt r.asRow ε.asRow).le φ) (hT : LeLive S t T)
    (hC : Row.Sub (Row.ofCaps C) r.asRow) :
    Typ S Ψ Θ [] (.scope (.app (f.rename (· + 1)) (Tm.lease (.var 0) (v.rename (· + 1)))))
      (.ex T φ) := by
  have hr := (Typ.allInv hf h).rename (Γ' := [.mono (.owner (.tvar 0))]) (ξ := (· + 1))
    fun _ _ hj => by simp at hj
  have hlease : ∀ φ', Typ S (Ψ.map (Ty.up 1)) (Θ.substT (shiftV 1)) [.mono (.owner (.tvar 0))]
      (Tm.lease (.var 0) (v.rename (· + 1))) (.ex (Ty.lease (.tvar 0) (s.up 1)) φ') := fun φ' =>
    Typ.app (.const (c := .leaseOf) (ι := ⟨s.up 1, .tvar 0, Caps.none, r, ε⟩) trivial .refl)
      (Typ.rcons (l := "own") (by simp [Ty.IsRec]) (by simp [Ty.labels])
        (.var (σ := .mono (.owner (.tvar 0))) (ts := []) rfl rfl (fun _ _ h => False.elim h)
          LeLiveI.refl)
        (Typ.rcons (l := "val") (by simp [Ty.IsRec]) (by simp [Ty.labels])
          ((hs.shift_closed hv _).valueAny hv.rename φ') .rnil))
      (by simp only [Ty.asStage, Stage.use_none]; exact Stage.pure_le _) .refl
  refine .scope (F := Facts.none) (φ' := (Ty.rtob (.run (.caps (Ty.tvar 0).reach) (r.up 1))
    (.tvar 0) (ε.up 1)).asStage) ?_ (fun _ _ h => h.elim) ?_ ?_ hφ hT
  · rintro (h' | (h' | h' | h' | h' | h'))
    · exact (h.noIns hf).rename _ h'
    all_goals first | exact h' | exact (hs.noIns hv).rename _ h'
  · refine (Typ.app (hr.sub ⟨LeLive.refl, Stage.pure_le _⟩) (hlease _) ?_ LeLive.refl).cut
      (Entails.union_left _ _)
    have hs := hC.substT (shiftV 1)
    rw [Row.ofCaps_substT] at hs
    rw [scopeRun_stage]
    exact ⟨fun x hx => hx.elim id fun h' => .inr (.inl (hs x h')), fun _ h' => h'⟩
  · rw [scopeRun_stage]; exact Stage.le_refl _

/-- `leaseGet` of a lease gives its field `val` at the type the lease is below. -/
theorem leaseGet_val {Ψ Θ Γ w x s t φ} (h : Typ S Ψ Θ Γ (.app (.const .leaseOf) w) (.ex (Ty.lease s t) φ))
    (hx : w.field "val" = some x) : Typ S Ψ Θ Γ x (.ex t φ) := by
  obtain ⟨a, ψ, u, C, hf, hw, -, hu⟩ := h.app_type _ _ _ _ rfl rfl (by simp [Ty.isAll])
    (by simp [Ty.kind])
  obtain ⟨ι, -, hT⟩ := hf.const_arrow (by intro E o cl h; cases h)
  obtain ⟨hdom, -, lt⟩ := LeLive.arrow_inv hT
  have hw' := hw.sub (J' := .ex _ φ) ⟨hdom, Stage.le_refl _⟩
  exact (field_typ hw' hx rfl).sub ⟨(lt.trans hu).lease_val, Stage.le_refl _⟩

/-- The region of a lease is the one whose owner its field `own` holds, or reaches it. -/
theorem Typ.lease_region {Ψ Θ Γ w s t φ p}
    (h : Typ S Ψ Θ Γ (.app (.const .leaseOf) w) (.ex (Ty.lease s t) φ))
    (ho : w.field "own" = some (.own p)) : s.reach (.r p) := by
  obtain ⟨a, ψ, u, C, hf, hw, -, hu⟩ := h.app_type _ _ _ _ rfl rfl (by simp [Ty.isAll])
    (by simp [Ty.kind])
  obtain ⟨ι, -, hT⟩ := hf.const_arrow (by intro E o cl h; cases h)
  obtain ⟨hdom, -, lt⟩ := LeLive.arrow_inv hT
  have hw' := hw.sub (J' := .ex _ φ) ⟨hdom, Stage.le_refl _⟩
  obtain ⟨q, hq, hs⟩ := canonical_owner .own (field_typ hw' ho rfl)
  cases hq
  obtain ⟨us, hres, hv⟩ := (lt.trans hu).res_tcon (Ty.tcon_res Ty.leaseName [ι.s, ι.t])
  have h2 : (Ty.lease s t).res = Ty.tcon Ty.leaseName [s, t] := Ty.tcon_res Ty.leaseName [s, t]
  rw [h2] at hres
  obtain ⟨-, rfl⟩ := Ty.tcon_eq hres
  exact hv.2.1 0 ι.s s rfl rfl (.r p) (by rw [hs]; rfl)

/-- Reading a lease needs its region in the stage of its redex. -/
theorem leaseGet_atm {Ψ Θ Γ w p T ψ} (ho : w.field "own" = some (.own p))
    (h : Typ S Ψ Θ Γ (.app (.const .leaseGet) (.app (.const .leaseOf) w)) (.ex T ψ)) :
    ψ.svc (.atm (.r p)) := by
  obtain ⟨_, _, _, _, hf, hl, hψ, _⟩ := h.app_nonvalue _ _ _ _ rfl rfl (by
    intro hv; cases hv <;> simp_all [Const.arity, Tm.head])
  obtain ⟨_, _, hT'⟩ := hf.const_arrow (by intro E o cl h; cases h)
  obtain ⟨_, _, _, _, h, la, lφ, _, -⟩ := hT'.arrow_left
  cases h
  have hr := (hl.sub (J' := .ex _ _) ⟨la, Stage.le_refl _⟩).lease_region ho
  exact Stage.le_svc (Stage.le_trans lφ hψ) _ (.inl ⟨hr, nofun⟩)

end Flick
