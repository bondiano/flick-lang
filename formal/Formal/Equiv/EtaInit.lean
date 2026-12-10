import Formal.Equiv.Init
import Formal.WeakenFree

/-!
# Contextual equivalence: eta-reduction of a method whose field is computed

An instance may define a method by an expression, `let show = render_with defaults`: the field of
its dictionary record is no value. Building the dictionary at module load initializes its fields
once; in the core the record holds the expression and a projection runs it. When the field runs
purely to a value, a projection of the record and that value are related both ways
(`Sim.projA`, `Sim.projC`, `Gives`), so a program ends with the literals of its copy with the
projection replaced by the value (`Unproj.run`, `Ends.unproj`), and `eta` of the value relates the
copies (`eta_meth_init`).

The copy is typed where the projection is: a field is typed at the pure stage, a closed term is
typed in the empty context wherever it is typed (`Typ.strengthen`), and pure steps keep the typing
of a closed term (`Typ.psteps`).
-/

namespace Flick.Equiv

variable {S : Sig}

/-- A field of a record of dictionary fields typed in the empty context is typed there, at the pure
stage. -/
theorem dfs_field_nil {Θ fs l w} :
    ∀ {r : Tm}, Typ S [] Θ [] r (.dfs fs) → r.field l = some w →
      ∃ Θ' t, Typ S [] Θ' [] w (.ex t .pure) := by
  intro r
  induction r generalizing Θ fs with
  | rcons l' e r _ ih =>
    intro h hw
    cases h with
    | dcons he hr =>
      simp only [Tm.field] at hw
      split at hw
      · cases hw; exact ⟨_, _, by simpa using he⟩
      · exact ih hr hw
  | drec => intro h; cases h
  | _ => intro _ hw; simp [Tm.field] at hw

/-- A field of a dictionary record typed in the empty context is typed there, at the pure stage. -/
theorem drec_field_nil {Θ c r J l w} (h : Typ S [] Θ [] (.drec c r) J) (hw : r.field l = some w) :
    ∃ Θ' t, Typ S [] Θ' [] w (.ex t .pure) := by
  generalize hx : Tm.drec c r = x at h
  generalize hΨ : ([] : List Ty) = Ψ at h
  generalize hΓ : ([] : List Scheme) = Γ at h
  induction h with
  | conv _ _ ih => exact ih hx hΨ hΓ
  | errVal _ _ _ ih => exact ih hx hΨ hΓ
  | funcRef _ _ ih => exact ih hx hΨ hΓ
  | allI _ _ ih => subst hΨ hΓ; exact ih hx (by simp) (by simp)
  | drec _ _ hr _ _ => cases hx; subst hΨ hΓ; exact dfs_field_nil hr hw
  | _ => cases hx

/-- **A closed projection that runs purely to `u` is typed as `u` is**, wherever it is typed: in
the empty context, which a closed term is typed in, the run keeps its typing. -/
theorem proj_run_typ {root : Roots} (hroot : RootTy S root) {d u : Tm} {l : Label}
    (hc : (Tm.proj d l).Closed) (hps : PSteps root (.proj d l) u) (hcu : u.Closed) {Ψ Θ Γ J}
    (h : Typ S Ψ Θ Γ (.proj d l) J) : Typ S Ψ Θ Γ u J := by
  have base : ∀ {Ψ Θ Γ T φ}, Typ S Ψ Θ Γ (.proj d l) (.ex T φ) → Typ S Ψ Θ Γ u (.ex T φ) := by
    intro Ψ Θ Γ T φ h
    have := ((h.strengthen hc).psteps hroot hps).rename (Γ' := Γ) (ξ := id)
      (fun _ _ h => by simp at h)
    rwa [hcu.rename] at this
  generalize hx : Tm.proj d l = x at h
  induction h with
  | conv _ hq ih => exact (ih hx).conv hq
  | errVal _ hU hE ih => exact (ih hx).errVal hU hE
  | funcRef _ _ ih => subst hx; exact .funcRef (ih rfl) hcu
  | allI hv => subst hx; cases hv
  | proj h₁ hR hT => cases hx; exact base (.proj h₁ hR hT)
  | dproj h₁ hc₁ hk hl hts hH hT => cases hx; exact base (.dproj h₁ hc₁ hk hl hts hH hT)
  | _ => cases hx

/-- A projection of a dictionary record and the value its field runs purely to. -/
theorem Unproj.run {root : Roots} (hroot : RootTy S root) (hrs : root.Src) {c : Nat}
    {r w u : Tm} {l : Label} (hw : r.field l = some w) (hpe : PureEval root w)
    (hps : PSteps root w u) (hu : Value u) (hcu : u.Closed) (hds : (Tm.drec c r).Src)
    (hdc : (Tm.drec c r).Closed) : Unproj S root (.drec c r) l u := by
  have hcw : w.Closed := fun j hj => hdc j (Tm.free_of_field (r := .drec c r) hw hj)
  have hsu : u.Src := hps.src hrs (Tm.Src.field (r := .drec c r) hds hw)
  have hg : Gives root w u := .of_psteps hcw hcu hpe hps hu
  have hp : PSteps root (.proj (.drec c r) l) u :=
    .step (.head (E := []) OkE.nil (.proj (v := .drec c r) .drec hw)) hps
  exact ⟨proj_run_typ hroot (show (Tm.proj (.drec c r) l).Closed from hdc) hp hcu,
    hu.unguarded, hu.armOf, hds, hsu, hdc, hcu,
    fun _ => .projA trivial trivial hw hg hu (Sim.refl hsu _ (by decide)),
    fun _ => .projC trivial trivial hw hg hu (show Tm.Src r from hds).noIns
      (Sim.refl hsu _ (by decide))⟩

/-- **Eta holds of a method whose field runs purely to a value** in the programs of a root, the
method `l` of the dictionary of an instance without premises, a global `i` whose body is a record:
the programs end as their copies with the global inlined and the projection replaced by the
value, and `eta` of the value relates those. -/
theorem EtaHolds.meth_init {root : Roots} {i c : Nat} {r w u : Tm} {l : Label}
    (hgi : root.glob i = some (.drec c r)) (hw : r.field l = some w) (hps : PSteps root w u)
    (hu : Value u) : EtaHolds S root (.proj (.glob i) l) := by
  intro C₁ C₂ hc p₁ p₂ o
  have hroot := p₁.1
  have hrs := p₁.2.1
  have hds : (Tm.drec c r).Src := hrs.2 i _ hgi
  have hdc := p₁.glob_closed hgi
  obtain ⟨-, s, -, ht⟩ := hroot.glob _ _ hgi
  obtain ⟨Θ', t, hwt⟩ := drec_field_nil ht hw
  have hU : Unproj S root (.drec c r) l u :=
    .run hroot hrs hw (hwt.pure_eval hroot) hps hu (closed_of_typ (hwt.psteps hroot hps)) hds hdc
  have s₁ : C₁.Src := hc.symm.src
    (show Tm.Src (.lam (.app (.proj (.glob i) l) (.var 0))) from ⟨trivial, trivial⟩)
  have s₂ : C₂.Src := hc.src (show Tm.Src (.proj (.glob i) l) from trivial)
  rw [Ends.inl p₁ s₁ hgi .drec, Ends.inl p₂ s₂ hgi .drec]
  have q₁ := p₁.inl s₁ hgi .drec
  have q₂ := p₂.inl s₂ hgi .drec
  have t₁ := Tm.Src.inl (g := i) hds s₁
  have t₂ := Tm.Src.inl (g := i) hds s₂
  rw [Ends.unproj q₁ t₁ hU, Ends.unproj q₂ t₂ hU]
  have hc' := (hc.inl (g := i) hds).unproj (d := .drec c r) (l := l) hU.wSrc
    (by simp [Tm.inl, Tm.sz] <;> omega) (by simp [Tm.inl, Tm.sz] <;> omega)
  simp [Tm.inl, Tm.unproj] at hc'
  exact eta (f := u) (.inr hu) hU.wSrc root _ _ (by rw [hU.wClosed.rename]; exact hc')
    (q₁.unproj t₁ hU) (q₂.unproj t₂ hU) o

/-- **Eta-reduction of a method whose field is computed**: `fun x -> show x` and `show` are
contextually equivalent, `show` the method `l` of the dictionary of an instance without premises, a
global `i` that every typed root gives a record `drec c r` as its body, when the field `l` of `r`
runs purely to a value (`PSteps`, a total run): a method defined by an expression, such as
`let show = render_with defaults`, initialized once with the dictionary. A field that runs forever
is excluded: the expansion is made at once while projecting the method runs the field. -/
theorem eta_meth_init {S : Sig} {i : Nat} {l : Label}
    (hi : ∀ root, RootTy S root → ∃ c r w u, root.glob i = some (.drec c r) ∧ r.field l = some w ∧
      PSteps root w u ∧ Value u) :
    CtxEquiv S (.lam (.app (.proj (.glob i) l) (.var 0))) (.proj (.glob i) l) := by
  intro root C₁ C₂ hc p₁ p₂ o
  obtain ⟨c, r, w, u, hgi, hw, hps, hu⟩ := hi root p₁.1
  exact EtaHolds.meth_init hgi hw hps hu C₁ C₂ hc p₁ p₂ o

end Flick.Equiv
