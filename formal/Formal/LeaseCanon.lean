import Formal.SubAdm
import Formal.RecordTyping
import Formal.FunctionTyping

/-!
# Canonical forms of leases

A lease is `leaseOf` applied once to a record `{own; val}`: no constructor builds one
(`Sig.lease_free`), and (Const) types `leaseOf` alone at an arrow into `Ty.lease`. So a value
whose type has `Lease` at its head is that application, with the owner of a region in its field
`own` and a value in its field `val`, on a spine of fields (`canonical_lease`).
-/

namespace Flick

variable {S : Sig}

/-- A type below a lease has `Lease` at its head. -/
theorem LeLive.lease_hd {a s t : Ty} (h : LeLive S a (Ty.lease s t)) : a.hd = .adt Ty.leaseName := by
  obtain ⟨us, hres, -⟩ := h.res_tcon' (Ty.tcon_res Ty.leaseName [s, t])
  have hk := h.kind
  cases a with
  | arrow => simp [Ty.kind] at hk
  | _ => simp only [Ty.res] at hres; rw [hres, Ty.tcon_hd]

/-- A record type: fields on a spine that ends in `rnil`. -/
def Ty.RecSpine : Ty → Prop
  | .rnil => True
  | .rcons _ _ R => R.RecSpine
  | _ => False

/-- A value of a record type is a spine of fields. -/
theorem Shp.dspine {b : Bool} {R : Ty} {v : Tm} (h : Shp S b R v) (hb : b = true)
    (hR : R.RecSpine) : v.DSpine := by
  induction h with
  | rnil => trivial
  | rcons _ _ _ ih₂ => exact ih₂ rfl hR
  | @hidden t _ ho => cases t <;> simp_all [Ty.RecSpine, Ty.Opaque, Ty.hd]
  | @adt _ _ _ T' _ _ hT _ _ => cases T' <;> simp_all [Ty.RecSpine, Ty.hd]
  | _ => simp_all [Ty.RecSpine]

/-- L1 for leases. -/
theorem canonical_lease {Ψ Θ Γ v U φ} (hv : Value v) (h : Typ S Ψ Θ Γ v (.ex U φ))
    (hU : U.hd = .adt Ty.leaseName) :
    ∃ w p x, v = .app (.const .leaseOf) w ∧ Value w ∧ w.DSpine ∧
      w.field "own" = some (.own p) ∧ w.field "val" = some x := by
  have hk : U.kind = 3 := Ty.kind_of_hd hU
  have hA := Ty.not_all_of_hd hU
  have hvk := h.vkind hv rfl hA (by rw [hk]; decide)
  rw [hk] at hvk
  cases hv with
  | constApp _ hw =>
    simp only [VKind, Tm.head] at hvk
    rcases hvk with h' | ⟨rfl, -, -⟩
    · cases h'
    obtain ⟨a, ψ, t, C, hf, hx, -, -⟩ := h.app_type _ _ _ _ rfl rfl hA (by rw [hk]; decide)
    obtain ⟨ι, -, hT⟩ := hf.const_arrow (by intro E o cl h; cases h)
    obtain ⟨hdom, -⟩ := LeLive.arrow_inv hT
    have hw' := hx.sub (J' := .ex _ φ) ⟨hdom, Stage.le_refl _⟩
    have hs := (hw'.shape hw rfl).1
    obtain ⟨⟨o, ho⟩, -⟩ := hs.field rfl (l := "own") rfl
    obtain ⟨⟨x, hxf⟩, -⟩ := hs.field rfl (l := "val") rfl
    obtain ⟨p, rfl, -⟩ := canonical_owner (hw.field hw' ho rfl) (field_typ hw' ho rfl)
    exact ⟨_, p, x, rfl, hw, (hw'.shape hw rfl).1.dspine rfl trivial, ho, hxf⟩
  | ctor => exact (h.ctor_not_lease .ctor rfl hU).elim
  | ctorApp hf hK hx => exact (h.ctor_not_lease (.ctorApp hf hK hx) hK hU).elim
  | _ => simp [VKind, Tm.head, Tm.args] at hvk

end Flick
