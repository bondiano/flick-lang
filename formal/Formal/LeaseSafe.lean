import Formal.Live.T4Live
import Formal.Live.Views
import Formal.PresRt

/-!
# Leases are safe

`useLease v f` opens a region and lends `f` a lease of it (`Ty.lease`): `leaseOf` applied to the
record of the region's owner and of `v`. Three facts make it a model of `ScopedRef.use` and its
kin that lets nothing escape:

- `useLease_preservation`: the step of `useLease v f` keeps the type of the program;
- `lease_no_use_after_close`: a thread of a typed program reads a lease (`leaseGet`) only while
  its region is live, which T4′ gives;
- `lease_result_free`: nothing that reaches the region of the lease fits what the callback
  returns, as its result is of a type outside the lease's binder; so the callback returns neither
  the lease (`lease_not_result`) nor data that holds it.
-/

namespace Flick

variable {S : Sig}

/-- **The step of `useLease`** keeps the type of the program: the region it opens is the
callback's, and the lease the callback gets is of it. -/
theorem useLease_preservation {Ψ : List Ty} {Θ : Facts} {Λ : List Rgn} {μ : List Tm}
    {v f : Tm} {t : Ty} {φ : Stage} (hv : Value v) (hf : Value f)
    (h : Typ S Ψ Θ [] (.app (.app (.const .useLease) v) f) (.ex t φ))
    (hμ : StoreTy S Ψ μ) (hc : RtCtx Ψ Θ Λ.length)
    (hbl : (Tm.app (.app (.const .useLease) v) f).Below Λ.length)
    (hμb : ∀ (l : Nat) (u : Tm), μ[l]? = some u → u.Below Λ.length) (ht : t.YF Λ.length)
    (hφ : φ.substT (kill Λ.length) = φ) :
    ∃ X, StoreTy S (Ψ ++ X) μ ∧
      Typ S (Ψ ++ X) Θ [] (.scope (.app (f.rename (· + 1)) (Tm.lease (.var 0) (v.rename (· + 1)))))
        (.ex t φ) ∧ ∀ u ∈ X, u.YF Λ.length :=
  rt_preservation h hμ hc hbl hμb ht hφ (.useLease hv hf)

/-- **No use of a lease after its region closes**: in a run of a typed program, a thread at a
read of a lease (`leaseGet`) finds the region of the lease live. -/
theorem lease_no_use_after_close {root : Roots} (hroot : RootTy S root) {e₀ t φ₀ c}
    (h₀ : Typ S [] Facts.none [] e₀ (.ex t φ₀)) (hb : e₀.Below 0) (ht : t.YF 0)
    (hφ : φ₀.substT (kill 0) = φ₀) (hs : CSteps root ⟨[], [], e₀⟩ c) {i E w p}
    (hi : c.at i = some (plug E (.app (.const .leaseGet) (.app (.const .leaseOf) w))))
    (hE : OkE E) (ho : w.field "own" = some (.own p)) : Live c.rgs p := by
  have hsafe := T4' hroot e₀ t φ₀ c h₀ hb ht hφ hs
  have hdu : ¬ DeadUse c.rgs (.app (.const .leaseGet) (.app (.const .leaseOf) w)) := by
    cases i with
    | none => simp only [Cfg.at] at hi; exact hsafe.1 E _ hE (Option.some.inj hi)
    | some q =>
      obtain ⟨q, j⟩ := q
      obtain ⟨g, hg, hl, hj⟩ := Cfg.at_some.mp hi
      exact hsafe.2.1 q g hg hl _ (List.mem_of_getElem? hj) E _ hE rfl
  have hnd : ¬ Dead c.rgs p := fun hd =>
    hdu ⟨p, hd, .inr (.inr (.inr (.inr (.inr (.inr ⟨w, rfl, ho⟩)))))⟩
  cases hg : c.rgs[p]? with
  | none => exact (hnd fun g h => by simp [hg] at h).elim
  | some g =>
    cases hl : g.live with
    | true => exact ⟨g, hg, hl⟩
    | false => exact (hnd fun g' h => by rw [hg] at h; cases h; exact hl).elim

/-- **What the callback of `useLease` returns holds nothing of its lease**: its result is of a
type `t` from outside the binder of the lease's region (`tvar 0`), and no type that reaches that
region is below `t`. -/
theorem lease_result_free (t : Ty) {u : Ty} (hu : u.reach (.v 0)) : ¬ LeLive S u (t.up 1) := by
  intro h
  obtain ⟨a, -, he⟩ := (Ty.reach_up t 1 _).1 (h.reach _ hu)
  cases a <;> simp [Atom.up] at he

/-- The callback of `useLease` cannot return its lease. -/
theorem lease_not_result (t a : Ty) : ¬ LeLive S (Ty.lease (.tvar 0) a) (t.up 1) :=
  lease_result_free t (by simp [Ty.reach])

end Flick
