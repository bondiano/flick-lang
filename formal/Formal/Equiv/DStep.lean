import Formal.Equiv.EtaMeth
import Formal.Equiv.All
import Formal.Elab.CoreEval

/-!
# Contextual equivalence: the steps of a dictionary

A dictionary a method is projected from is made by pure steps before the projection reaches its
field (`DStep`): a global unfolds to its body, a β-redex on a value reduces to a value, a record
gives its field, and a field of a projected record steps in place, inside an application or a
projection. Each step relates the term to the one it gives both ways, by the pairs of globals, β
and methods (`Sim.globA`, `Sim.betaA`, `Sim.projA` and their converses) under the congruences of
the simulation, and keeps its typing in any context; so replacing the projection of a dictionary
by the projection of the next one keeps what a program ends with (`Unproj`, `Ends.unproj`).

A field of a record is evaluated only when it is projected (`PHead.proj`): the superclass slot of
an instance is the dictionary of the superclass, a global applied to dictionaries, and no value.
Stepping it inside the projected record (`DStep.inField`) turns it into a record before the
projection takes it, so the pair of methods, which takes a value, applies.
-/

namespace Flick.Equiv

open Flick.Elab (lamsC appsC lamsC_subst Star Star.trans All2 All2.length TrD Tr apps Names Dict)

variable {S : Sig}

/-- `r` with the field `l` replaced by `w`, as `Tm.field` finds it. -/
def _root_.Flick.Tm.putField : Tm → Label → Tm → Tm
  | .rcons l' e r, l, w => if l' = l then .rcons l' w r else .rcons l' e (r.putField l w)
  | .drec c r, l, w => .drec c (r.putField l w)
  | r, _, _ => r

theorem _root_.Flick.Tm.field_putField {l : Label} {w w' : Tm} :
    ∀ {r : Tm}, r.field l = some w → (r.putField l w').field l = some w' := by
  intro r
  induction r with
  | rcons l' e r _ ih =>
    intro h
    simp only [Tm.field] at h
    simp only [Tm.putField]
    split
    · rename_i hl; simp [Tm.field, hl]
    · rename_i hl; simp only [Tm.field, ite_eq_right hl]; exact ih (by rwa [ite_eq_right hl] at h)
  | drec _ r ih => intro h; exact ih h
  | _ => intro h; simp [Tm.field] at h

theorem _root_.Flick.Tm.free_putField {l : Label} {w : Tm} {j : Nat} :
    ∀ {r : Tm}, (r.putField l w).Free j → r.Free j ∨ w.Free j := by
  intro r
  induction r with
  | rcons l' e r _ ih =>
    by_cases hl : l' = l
    · simp only [Tm.putField, ite_eq_left hl]
      intro h; rcases h with h | h
      · exact .inr h
      · exact .inl (.inr h)
    · simp only [Tm.putField, ite_eq_right hl]
      intro h; rcases h with h | h
      · exact .inl (.inl h)
      · exact (ih h).imp .inr id
  | drec _ r ih => exact ih
  | _ => intro h; exact .inl h

theorem _root_.Flick.Tm.Src.putField {l : Label} {w : Tm} (hw : w.Src) :
    ∀ {r : Tm}, r.Src → (r.putField l w).Src := by
  intro r
  induction r with
  | rcons l' e r _ ih =>
    intro h
    by_cases hl : l' = l
    · simp only [Tm.putField, ite_eq_left hl]; exact ⟨hw, h.2⟩
    · simp only [Tm.putField, ite_eq_right hl]; exact ⟨h.1, ih h.2⟩
  | drec _ r ih => exact ih
  | _ => intro h; exact h

/-- A record with a field replaced by a term related to it is related to the record, both ways. -/
theorem Sim.putField {W : World} {l : Label} {w w' : Tm} (hw' : w'.Src) :
    ∀ {r : Tm}, r.Src → r.field l = some w →
      (Sim W .top w w' → Sim W .top r (r.putField l w')) ∧
      (Sim W .top w' w → Sim W .top (r.putField l w') r) := by
  intro r
  induction r with
  | rcons l' e r _ ih =>
    intro hs h
    simp only [Tm.field] at h
    by_cases hl : l' = l
    · rw [ite_eq_left hl] at h; cases h
      simp only [Tm.putField, ite_eq_left hl]
      exact ⟨fun h₁ => .rcons (by decide) h₁ (Sim.refl hs.2 _ (by decide)),
        fun h₂ => .rcons (by decide) h₂ (Sim.refl hs.2 _ (by decide))⟩
    · rw [ite_eq_right hl] at h
      simp only [Tm.putField, ite_eq_right hl]
      have h₀ := ih hs.2 h
      exact ⟨fun h₁ => .rcons (by decide) (Sim.refl hs.1 _ (by decide)) (h₀.1 h₁),
        fun h₂ => .rcons (by decide) (Sim.refl hs.1 _ (by decide)) (h₀.2 h₂)⟩
  | drec _ r ih =>
    intro hs h
    have h₀ := ih hs h
    exact ⟨fun h₁ => .drec (h₀.1 h₁) (Tm.Src.putField hw' hs).noIns,
      fun h₂ => .drec (h₀.2 h₂) (show Tm.Src r from hs).noIns⟩
  | _ => intro _ h; simp [Tm.field] at h

/-- Dictionary fields with one field replaced by a term typed as it is, in any context, are typed
as they are. -/
theorem dfs_putField {l : Label} {w w' : Tm}
    (hw : ∀ {Ψ Θ Γ J}, Typ S Ψ Θ Γ w J → Typ S Ψ Θ Γ w' J) :
    ∀ {r : Tm}, r.field l = some w → ∀ {Ψ Θ Γ fs}, Typ S Ψ Θ Γ r (.dfs fs) →
      Typ S Ψ Θ Γ (r.putField l w') (.dfs fs) := by
  intro r
  induction r with
  | rcons l' e r _ ih =>
    intro h Ψ Θ Γ fs ht
    simp only [Tm.field] at h
    cases ht with
    | dcons he hr =>
      by_cases hl : l' = l
      · rw [ite_eq_left hl] at h; cases h
        simp only [Tm.putField, ite_eq_left hl]; exact .dcons (hw he) hr
      · rw [ite_eq_right hl] at h
        simp only [Tm.putField, ite_eq_right hl]; exact .dcons he (ih h hr)
  | drec _ r _ => intro _ _ _ _ _ ht; cases ht
  | _ => intro h; simp [Tm.field] at h

/-- A dictionary record whose fields are replaced by fields typed as they are is typed as it is. -/
theorem drec_typ_of {c : Nat} {r r' : Tm}
    (hr : ∀ {Ψ Θ Γ fs}, Typ S Ψ Θ Γ r (.dfs fs) → Typ S Ψ Θ Γ r' (.dfs fs)) (hn : r'.NoIns)
    (hc : (Tm.drec c r).Closed → (Tm.drec c r').Closed) {Ψ Θ Γ J}
    (h : Typ S Ψ Θ Γ (.drec c r) J) : Typ S Ψ Θ Γ (.drec c r') J := by
  generalize hx : Tm.drec c r = x at h
  induction h with
  | conv _ hq ih => exact (ih hx).conv hq
  | errVal _ hU hE ih => exact (ih hx).errVal hU hE
  | funcRef _ hc' ih => subst hx; exact .funcRef (ih rfl) (hc hc')
  | allI _ _ ih => subst hx; exact .allI .drec (ih rfl)
  | drec hc₀ hk h₁ _ hT => cases hx; exact .drec hc₀ hk (hr h₁) hn hT
  | _ => cases hx

/-- A step of a dictionary a method is projected from: a global unfolds to its body, a β-redex on
a value reduces to a value, a record gives its field, a value; in a function, an argument or a
projection, or in the field of a record about to be projected. -/
inductive DStep (root : Roots) : Tm → Tm → Prop
  | glob {g v} : root.glob g = some v → Value v → DStep root (.glob g) v
  | beta {b a} : Value a → Value (b.subst (inst [a])) →
      DStep root (.app (.lam b) a) (b.subst (inst [a]))
  | field {c r l w} : r.field l = some w → Value w → DStep root (.proj (.drec c r) l) w
  | appL {f f' a} : DStep root f f' → DStep root (.app f a) (.app f' a)
  | appR {f a a'} : DStep root a a' → DStep root (.app f a) (.app f a')
  | proj {e e' l} : DStep root e e' → DStep root (.proj e l) (.proj e' l)
  | inField {c r l w w'} : r.field l = some w → DStep root w w' →
      DStep root (.proj (.drec c r) l) (.proj (.drec c (r.putField l w')) l)

theorem _root_.Flick.RootTy.glob_closed {root : Roots} {g : Nat} {v : Tm} (hroot : RootTy S root)
    (hg : root.glob g = some v) : v.Closed := by
  obtain ⟨_, _, h⟩ := (hroot.glob _ _ hg).2
  exact closed_of_typ h

/-- The body of a global is typed at each instance of its scheme, closed (`glob_preservation`). -/
theorem glob_typ {root : Roots} {g : Nat} {v : Tm} (hroot : RootTy S root)
    (hg : root.glob g = some v) {Ψ Θ Γ J} (h : Typ S Ψ Θ Γ (.glob g) J) : Typ S Ψ Θ Γ v J := by
  have hvc := hroot.glob_closed hg
  generalize he : Tm.glob g = e at h
  induction h with
  | conv _ hq ih => exact (ih he).conv hq
  | errVal _ hU hE ih => exact (ih he).errVal hU hE
  | funcRef _ _ ih => exact .funcRef (ih he) hvc
  | allI hv => subst he; cases hv
  | glob hσ hts hH hT =>
    cases he
    rw [← hvc.rename (fun i => i)]
    exact (glob_preservation hroot (Typ.glob (Γ := []) hσ hts hH hT) hg).rename
      (fun _ _ h => by simp at h)
  | _ => cases he

/-- A β-redex on a value is typed as what it reduces to is, in any context. -/
theorem beta_typ {b a : Tm} (ha : Value a) {Ψ Θ Γ J} (h : Typ S Ψ Θ Γ (.app (.lam b) a) J) :
    Typ S Ψ Θ Γ (b.subst (inst [a])) J := by
  generalize he : Tm.app (.lam b) a = e at h
  induction h with
  | conv _ hq ih => exact (ih he).conv hq
  | errVal _ hU hE ih => exact (ih he).errVal hU hE
  | funcRef _ hc ih => subst he; exact .funcRef (ih rfl) (closed_beta hc)
  | allI hv => subst he; exact absurd hv not_value_beta
  | app hf ha' hψ hT =>
    cases he
    obtain ⟨_, _, _, _, hb, _, hT'⟩ := hf.lam_arrow
    obtain ⟨_, _, _, _, h, la, lψ, lt, -⟩ := LeLive.arrow_left hT'
    cases h
    exact (hb.inst (Δ := [_]) (.cons ha ((ha'.valueAny ha _).sub ⟨la, Stage.le_refl _⟩) .nil)).sub
      ⟨lt.trans hT, Stage.le_trans lψ hψ⟩
  | _ => cases he

/-- An application whose parts are replaced by terms typed as they are is typed as it is. -/
theorem app_typ {f f' a a' : Tm} (hf : ∀ {Ψ Θ Γ J}, Typ S Ψ Θ Γ f J → Typ S Ψ Θ Γ f' J)
    (ha : ∀ {Ψ Θ Γ J}, Typ S Ψ Θ Γ a J → Typ S Ψ Θ Γ a' J) (hv : ¬ Value (.app f a))
    (hc : (Tm.app f a).Closed → (Tm.app f' a').Closed) {Ψ Θ Γ J}
    (h : Typ S Ψ Θ Γ (.app f a) J) : Typ S Ψ Θ Γ (.app f' a') J := by
  generalize he : Tm.app f a = e at h
  induction h with
  | conv _ hq ih => exact (ih he).conv hq
  | errVal _ hU hE ih => exact (ih he).errVal hU hE
  | funcRef _ hc' ih => subst he; exact .funcRef (ih rfl) (hc hc')
  | allI hv' => subst he; exact absurd hv' hv
  | app h₁ h₂ hψ hT => cases he; exact .app (hf h₁) (ha h₂) hψ hT
  | _ => cases he

/-- A projection of a term replaced by one typed as it is is typed as it is. -/
theorem proj_typ_of {e e' : Tm} {l : Label} (he' : ∀ {Ψ Θ Γ J}, Typ S Ψ Θ Γ e J → Typ S Ψ Θ Γ e' J)
    (hc : (Tm.proj e l).Closed → (Tm.proj e' l).Closed) {Ψ Θ Γ J}
    (h : Typ S Ψ Θ Γ (.proj e l) J) : Typ S Ψ Θ Γ (.proj e' l) J := by
  generalize hx : Tm.proj e l = x at h
  induction h with
  | conv _ hq ih => exact (ih hx).conv hq
  | errVal _ hU hE ih => exact (ih hx).errVal hU hE
  | funcRef _ hc' ih => subst hx; exact .funcRef (ih rfl) (hc hc')
  | allI hv => subst hx; cases hv
  | proj h₁ hR hT => cases hx; exact .proj (he' h₁) hR hT
  | dproj h₁ hc₁ hk hl hts hH hT => cases hx; exact .dproj (he' h₁) hc₁ hk hl hts hH hT
  | _ => cases hx

section
variable {root : Roots}

theorem DStep.not_value {e e' : Tm} (h : DStep root e e') : ¬ Value e := by
  induction h with
  | glob | field | proj | inField => intro hv; cases hv
  | beta => exact not_value_beta
  | appL _ ih => exact fun hv => ih (app_value_parts hv).1
  | appR _ ih => exact fun hv => ih (app_value_parts hv).2

theorem DStep.closed (hroot : RootTy S root) {e e' : Tm} (h : DStep root e e') :
    e.Closed → e'.Closed := by
  induction h with
  | glob hg => exact fun _ => hroot.glob_closed hg
  | beta => exact closed_beta
  | field hw => exact fun hc j hj => hc j (by simp only [Tm.Free]; exact Tm.free_of_field hw hj)
  | appL _ ih =>
    intro hc j hj
    rcases hj with hj | hj
    · exact ih (fun k hk => hc k (.inl hk)) j hj
    · exact hc j (.inr hj)
  | appR _ ih =>
    intro hc j hj
    rcases hj with hj | hj
    · exact hc j (.inl hj)
    · exact ih (fun k hk => hc k (.inr hk)) j hj
  | proj _ ih => exact ih
  | inField hw _ ih =>
    intro hc j hj
    simp only [Tm.Free] at hj
    rcases Tm.free_putField hj with h | h
    · exact hc j (by simp only [Tm.Free]; exact h)
    · exact ih (fun k hk => hc k (by simp only [Tm.Free]; exact Tm.free_of_field hw hk)) j h

theorem DStep.src (hR : ∀ g v, root.glob g = some v → v.Src) {e e' : Tm} (h : DStep root e e') :
    e.Src → e'.Src := by
  induction h with
  | glob hg => exact fun _ => hR _ _ hg
  | @beta b a =>
    intro hs
    exact Tm.Src.subst (e := b) hs.1 fun i => by cases i <;> simp [inst, Tm.Src, hs.2]
  | @field c r _ _ hw => exact fun hs => Tm.Src.field (r := .drec c r) hs hw
  | appL _ ih => exact fun hs => ⟨ih hs.1, hs.2⟩
  | appR _ ih => exact fun hs => ⟨hs.1, ih hs.2⟩
  | proj _ ih => exact ih
  | @inField c r l w w' hw h ih =>
    intro hs
    exact Tm.Src.putField (ih (Tm.Src.field (r := r) hs hw)) (show Tm.Src r from hs)

/-- **A step of a dictionary keeps its typing**, in any context. -/
theorem DStep.typ (hroot : RootTy S root) (hR : ∀ g v, root.glob g = some v → v.Src) {e e' : Tm}
    (h : DStep root e e') : e.Src → e.Closed → ∀ {Ψ Θ Γ J}, Typ S Ψ Θ Γ e J → Typ S Ψ Θ Γ e' J := by
  induction h with
  | glob hg => exact fun _ _ => glob_typ hroot hg
  | beta ha => exact fun _ _ => beta_typ ha
  | @field c r l w hw hv =>
    exact fun _ hc => proj_typ hw ((DStep.field (root := root) (c := c) hw hv).closed hroot hc)
  | appL h ih =>
    exact fun hs hc => app_typ (ih hs.1 fun j hj => hc j (.inl hj)) id
      (fun hv => h.not_value (app_value_parts hv).1) (h.appL.closed hroot)
  | appR h ih =>
    exact fun hs hc => app_typ id (ih hs.2 fun j hj => hc j (.inr hj))
      (fun hv => h.not_value (app_value_parts hv).2) (h.appR.closed hroot)
  | proj h ih => exact fun hs hc => proj_typ_of (ih hs hc) (h.proj.closed hroot)
  | @inField c r l w w' hw h ih =>
    intro hs hc Ψ Θ Γ J ht
    have hws : w.Src := Tm.Src.field (r := r) hs hw
    have hwc : w.Closed := fun j hj => hc j (by simp only [Tm.Free]; exact Tm.free_of_field hw hj)
    have hc' := (DStep.inField (root := root) (c := c) hw h).closed hroot hc
    exact proj_typ_of (drec_typ_of (dfs_putField (fun h' => ih hws hwc h') hw)
      (Tm.Src.putField (h.src hR hws) (show Tm.Src r from hs)).noIns (fun _ => hc'))
      (fun _ => hc') ht

/-- **A step of a dictionary relates it to what it gives both ways**, wherever it stands: the
pairs of globals, β and methods reduce on one side only, the congruences relate the rest. -/
theorem DStep.sim (hroot : RootTy S root) (hR : ∀ g v, root.glob g = some v → v.Src) {e e' : Tm}
    (h : DStep root e e') : e.Src → ∀ {x : Pos}, x ≠ .park →
      Sim (World.empty root True True) x e e' ∧ Sim (World.empty root True True) x e' e := by
  induction h with
  | glob hg hv =>
    intro _ x _
    have hs := hR _ _ hg
    exact ⟨.globA trivial trivial hg (hroot.glob_closed hg) (.of_value hv) hv hs.noIns (Sim.refl hs _ (by decide)),
      .globC trivial trivial hg (hroot.glob_closed hg) hv (.of_value hv) hs.noIns (Sim.refl hs _ (by decide))⟩
  | beta ha hr =>
    intro hs x _
    have hs' := (DStep.beta (root := root) ha hr).src hR hs
    exact ⟨.betaA trivial trivial (.inr ha) hr (Sim.refl hs' _ (by decide)) hr,
      .betaC trivial trivial (.inr ha) hr (show Tm.Src _ from hs.1).noIns hs.2.noIns
        (Sim.refl hs' _ (by decide)) hr⟩
  | @field c r _ _ hw hv =>
    intro hs x _
    have hws := Tm.Src.field (r := .drec c r) hs hw
    exact ⟨.projA trivial trivial hw (.of_value hv) hv (Sim.refl hws _ (by decide)),
      .projC trivial trivial hw (.of_value hv) hv (show Tm.Src _ from hs).noIns (Sim.refl hws _ (by decide))⟩
  | appL _ ih =>
    intro hs x hx
    exact ⟨.app hx (ih hs.1 hx).1 (Sim.refl hs.2 _ hx), .app hx (ih hs.1 hx).2 (Sim.refl hs.2 _ hx)⟩
  | appR _ ih =>
    intro hs x hx
    exact ⟨.app hx (Sim.refl hs.1 _ hx) (ih hs.2 hx).1, .app hx (Sim.refl hs.1 _ hx) (ih hs.2 hx).2⟩
  | proj _ ih =>
    intro hs x hx
    have h₀ := ih hs (x := .any) (by decide)
    exact ⟨.proj ((Pos.fr_any hx).symm ▸ h₀.1), .proj ((Pos.fr_any hx).symm ▸ h₀.2)⟩
  | @inField c r l w w' hw h ih =>
    intro hs x _
    have hrs : r.Src := hs
    have hws : w.Src := Tm.Src.field hrs hw
    have hws' := h.src hR hws
    have hp := Sim.putField (W := World.empty root True True) hws' hrs hw
    have h₀ := ih hws (x := .top) (by decide)
    exact ⟨.proj (.drec (hp.1 h₀.1) (Tm.Src.putField hws' hrs).noIns),
      .proj (.drec (hp.2 h₀.2) hrs.noIns)⟩

/-- A projection of a dictionary and what it steps to: the projection of the next dictionary, or
the field of a record. -/
theorem DStep.unproj (hroot : RootTy S root) (hR : ∀ g v, root.glob g = some v → v.Src)
    {d w : Tm} {l : Label} (h : DStep root (.proj d l) w) (hs : d.Src) (hc : d.Closed) :
    Unproj S root d l w := by
  have hu : w.unguarded = [] ∧ ∀ o, w.armOf o = none := by
    cases h with
    | field _ hv => exact ⟨hv.unguarded, hv.armOf⟩
    | proj | inField => exact ⟨rfl, fun _ => rfl⟩
  exact ⟨h.typ hroot hR hs hc, hu.1, hu.2, hs, h.src hR hs, hc, h.closed hroot hc,
    fun hx => (h.sim hroot hR hs hx).1, fun hx => (h.sim hroot hR hs hx).2⟩

end

end Flick.Equiv
