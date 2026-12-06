import Formal.Equiv.EtaMeth
import Formal.Equiv.All
import Formal.Elab.CoreEval

/-!
# Contextual equivalence: eta-reduction of a method of an instance with premises

The dictionary of an instance with premises elaborates to the global of the instance applied to
the dictionaries of its context (`Tr.meth`, `TrD.inst`, `TrD.ap`; `tr_meth_inst`):
`proj (glob i d₁ … dₖ) l`, where every typed root gives the global the body
`λ δ₁ … λ δₖ. drec c r` (`RealRun.inst`). Before the projection reaches its field, the global
unfolds, the arguments become records and `k` β-steps run. Each such step of the dictionary
(`DStep`) relates the term to the one it gives both ways, by the pairs of globals, β and methods
under congruences, and keeps its typing; so replacing the projection of a dictionary by the
projection of the next one keeps what a program ends with (`Ends.unproj`). The last step projects
a record to its field, a value, where `eta` holds.
-/

namespace Flick.Equiv

open Flick.Elab (lamsC appsC lamsC_subst Star Star.trans All2 All2.length TrD Tr apps Names Dict)

variable {S : Sig}

/-- A step of a dictionary a method is projected from: a global unfolds to its body, a β-redex on
a value reduces to a value, a record gives its field; in a function, an argument or a projection. -/
inductive DStep (root : Roots) : Tm → Tm → Prop
  | glob {g v} : root.glob g = some v → Value v → DStep root (.glob g) v
  | beta {b a} : Value a → Value (b.subst (inst [a])) →
      DStep root (.app (.lam b) a) (b.subst (inst [a]))
  | field {c r l w} : r.field l = some w → Value w → DStep root (.proj (.drec c r) l) w
  | appL {f f' a} : DStep root f f' → DStep root (.app f a) (.app f' a)
  | appR {f a a'} : DStep root a a' → DStep root (.app f a) (.app f a')
  | proj {e e' l} : DStep root e e' → DStep root (.proj e l) (.proj e' l)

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
  | glob | field | proj => intro hv; cases hv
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

/-- **A step of a dictionary keeps its typing**, in any context. -/
theorem DStep.typ (hroot : RootTy S root) {e e' : Tm} (h : DStep root e e') :
    e.Closed → ∀ {Ψ Θ Γ J}, Typ S Ψ Θ Γ e J → Typ S Ψ Θ Γ e' J := by
  induction h with
  | glob hg => exact fun _ => glob_typ hroot hg
  | beta ha => exact fun _ => beta_typ ha
  | @field c r l w hw hv =>
    exact fun hc => proj_typ hw ((DStep.field (root := root) (c := c) hw hv).closed hroot hc)
  | appL h ih =>
    exact fun hc => app_typ (ih fun j hj => hc j (.inl hj)) id
      (fun hv => h.not_value (app_value_parts hv).1) (h.appL.closed hroot)
  | appR h ih =>
    exact fun hc => app_typ id (ih fun j hj => hc j (.inr hj))
      (fun hv => h.not_value (app_value_parts hv).2) (h.appR.closed hroot)
  | proj h ih => exact fun hc => proj_typ_of (ih hc) (h.proj.closed hroot)

/-- **A step of a dictionary relates it to what it gives both ways**, wherever it stands: the
pairs of globals, β and methods reduce on one side only, the congruences relate the rest. -/
theorem DStep.sim (hroot : RootTy S root) (hR : ∀ g v, root.glob g = some v → v.Src) {e e' : Tm}
    (h : DStep root e e') : e.Src → ∀ {x : Pos}, x ≠ .park →
      Sim (World.empty root True True) x e e' ∧ Sim (World.empty root True True) x e' e := by
  induction h with
  | glob hg hv =>
    intro _ x _
    have hs := hR _ _ hg
    exact ⟨.globA trivial trivial hg (hroot.glob_closed hg) hv hv hs.noIns (Sim.refl hs _ (by decide)),
      .globC trivial trivial hg (hroot.glob_closed hg) hv hv hs.noIns (Sim.refl hs _ (by decide))⟩
  | beta ha hr =>
    intro hs x _
    have hs' := (DStep.beta (root := root) ha hr).src hR hs
    exact ⟨.betaA trivial trivial (.inr ha) hr (Sim.refl hs' _ (by decide)) hr,
      .betaC trivial trivial (.inr ha) hr (show Tm.Src _ from hs.1).noIns hs.2.noIns
        (Sim.refl hs' _ (by decide)) hr⟩
  | @field c r _ _ hw hv =>
    intro hs x _
    have hws := Tm.Src.field (r := .drec c r) hs hw
    exact ⟨.projA trivial trivial hw hv hv (Sim.refl hws _ (by decide)),
      .projC trivial trivial hw hv hv (show Tm.Src _ from hs).noIns (Sim.refl hws _ (by decide))⟩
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

/-- A projection of a dictionary and what it steps to: the projection of the next dictionary, or
the field of a record. -/
theorem DStep.unproj (hroot : RootTy S root) (hR : ∀ g v, root.glob g = some v → v.Src)
    {d w : Tm} {l : Label} (h : DStep root (.proj d l) w) (hs : d.Src) (hc : d.Closed) :
    Unproj S root d l w := by
  have hu : w.unguarded = [] ∧ ∀ o, w.armOf o = none := by
    cases h with
    | field _ hv => exact ⟨hv.unguarded, hv.armOf⟩
    | proj => exact ⟨rfl, fun _ => rfl⟩
  exact ⟨h.typ hroot hc, hu.1, hu.2, hs, h.src hR hs, hc, h.closed hroot hc,
    fun hx => (h.sim hroot hR hs hx).1, fun hx => (h.sim hroot hR hs hx).2⟩

end

/-- Eta holds for the closed term `M` in the programs of one root. -/
def EtaHolds (S : Sig) (root : Roots) (M : Tm) : Prop :=
  ∀ C₁ C₂, Ctx (.lam (.app M (.var 0))) M C₁ C₂ → Prog S root C₁ → Prog S root C₂ →
    ∀ o, Ends root C₁ o ↔ Ends root C₂ o

theorem EtaHolds.value {root : Roots} {v : Tm} (hv : Value v) (hs : v.Src) (hc : v.Closed) :
    EtaHolds S root v := fun C₁ C₂ h p₁ p₂ o =>
  eta (f := v) (.inr hv) hs root C₁ C₂ (by rw [hc.rename]; exact h) p₁ p₂ o

/-- Eta of a projection holds when it holds of what replaces the projection. -/
theorem EtaHolds.unproj {root : Roots} {d w : Tm} {l : Label} (hU : Unproj S root d l w)
    (h : EtaHolds S root w) : EtaHolds S root (.proj d l) := by
  intro C₁ C₂ hc p₁ p₂ o
  have s₁ : C₁.Src :=
    hc.symm.src (show Tm.Src (.lam (.app (.proj d l) (.var 0))) from ⟨hU.dSrc, trivial⟩)
  have s₂ : C₂.Src := hc.src (show Tm.Src (.proj d l) from hU.dSrc)
  rw [Ends.unproj p₁ s₁ hU, Ends.unproj p₂ s₂ hU]
  have hc' := hc.unproj (d := d) (l := l) hU.wSrc (by simp [Tm.sz] <;> omega)
    (by simp [Tm.sz] <;> omega)
  simp [Tm.unproj] at hc'
  exact h _ _ hc' (p₁.unproj s₁ hU) (p₂.unproj s₂ hU) o

/-- **Eta holds of a projection whose dictionary steps to a record with a value at the field**:
each step replaces the projection by the projection of the next dictionary. -/
theorem EtaHolds.steps {root : Roots} (hroot : RootTy S root)
    (hR : ∀ g v, root.glob g = some v → v.Src) {M v : Tm} (h : Star (DStep root) M v)
    (hv : Value v) : M.Src → M.Closed → (Value M ∨ ∃ d l, M = .proj d l) → EtaHolds S root M := by
  induction h with
  | refl => intro hs hc _; exact .value hv hs hc
  | step hab _ ih =>
    intro hs hc hM
    rcases hM with hM | ⟨d, l, rfl⟩
    · exact (hab.not_value hM).elim
    · have hU := hab.unproj hroot hR hs hc
      refine .unproj hU (ih hv hU.wSrc hU.wClosed ?_)
      cases hab with
      | field _ hw => exact .inl hw
      | proj => exact .inr ⟨_, _, rfl⟩

section
variable {root : Roots}

theorem star_map {f : Tm → Tm} (hf : ∀ {a b}, DStep root a b → DStep root (f a) (f b)) {a b : Tm}
    (h : Star (DStep root) a b) : Star (DStep root) (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | step s _ ih => exact .step (hf s) ih

theorem DStep.apps {a b : Tm} (h : DStep root a b) : ∀ args, DStep root (appsC a args) (appsC b args) := by
  intro args
  induction args generalizing a b with
  | nil => exact h
  | cons _ _ ih => exact ih h.appL

theorem lamsC_value {b : Tm} (hb : Value b) : ∀ n, Value (lamsC n b)
  | 0 => hb
  | _ + 1 => .lam

/-- `λ^n. b` applied to `n` values steps to `b` under a substitution, when `b` is a value. -/
theorem lams_steps {b : Tm} (hb : Value b) {vs : List Tm} (hvs : ∀ v ∈ vs, Value v) :
    ∃ σ, Star (DStep root) (appsC (lamsC vs.length b) vs) (b.subst σ) := by
  induction vs generalizing b with
  | nil => exact ⟨.var, by rw [Tm.subst_fix b _ fun _ _ => rfl]; exact .refl⟩
  | cons v vs ih =>
    obtain ⟨σ, hσ⟩ := ih (b := b.subst (liftS vs.length (inst [v]))) hb.subst
      (fun u hu => hvs u (.tail _ hu))
    have s : DStep root (.app (.lam (lamsC vs.length b)) v)
        (lamsC vs.length (b.subst (liftS vs.length (inst [v])))) := by
      rw [← lamsC_subst]
      exact .beta (hvs v (.head _)) (by rw [lamsC_subst]; exact lamsC_value hb.subst _)
    exact ⟨_, .step (s.apps vs) (by rw [Tm.subst_subst] at hσ; exact hσ)⟩

/-- Arguments that step to their values, in place. -/
theorem args_steps {f : Tm} {ds vs : List Tm}
    (h : All2 (fun d v => Star (DStep root) d v ∧ Value v) ds vs) :
    Star (DStep root) (appsC f ds) (appsC f vs) := by
  induction h generalizing f with
  | nil => exact .refl
  | @cons d v _ _ hd _ ih =>
    exact (star_map (f := fun a => appsC (.app f a) _) (fun s => s.appR.apps _) hd.1).trans ih

theorem exists_all2 {R : Tm → Tm → Prop} : ∀ {ds : List Tm}, (∀ d ∈ ds, ∃ v, R d v) →
    ∃ vs, All2 R ds vs
  | [], _ => ⟨[], .nil⟩
  | d :: ds, h =>
    let ⟨v, hv⟩ := h d (.head _)
    let ⟨vs, hvs⟩ := exists_all2 (ds := ds) fun d' hd' => h d' (.tail _ hd')
    ⟨v :: vs, .cons hv hvs⟩

theorem all2_right {R : Tm → Tm → Prop} {P : Tm → Prop} {ds vs : List Tm} (h : All2 R ds vs)
    (hp : ∀ {d v}, R d v → P v) : ∀ v ∈ vs, P v := by
  induction h with
  | nil => intro _ h; cases h
  | cons r _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hp r
    · exact ih v hv

/-- **The dictionary of an instance applied to dictionaries that step to records steps to the
record of its body** under a substitution of the records. -/
theorem inst_steps {j c : Nat} {r : Tm} {ds : List Tm}
    (hg : root.glob j = some (lamsC ds.length (.drec c r)))
    (hds : ∀ d ∈ ds, ∃ c r, Star (DStep root) d (.drec c r)) :
    ∃ σ, Star (DStep root) (appsC (.glob j) ds) ((Tm.drec c r).subst σ) := by
  obtain ⟨vs, hvs⟩ := exists_all2 (R := fun d v => Star (DStep root) d v ∧ Value v)
    fun d hd => let ⟨c, r, h⟩ := hds d hd; ⟨_, h, .drec⟩
  have hl : ds.length = vs.length := hvs.length
  obtain ⟨σ, hσ⟩ := lams_steps (root := root) (b := .drec c r) .drec (all2_right hvs fun h => h.2)
  refine ⟨σ, (args_steps (f := .glob j) hvs).trans
    (.step ((DStep.glob hg (lamsC_value .drec _)).apps vs) ?_)⟩
  rw [hl]
  exact hσ

end

/-- The dictionary of an instance applied to the dictionaries of its premises (`TrD.inst`,
`TrD.ap`): a global whose body takes as many parameters and ends in a record (`RealRun.inst`). A
nested context, as in `Show (List (Option Int))`, puts such a dictionary among the arguments. -/
inductive InstDict (root : Roots) : Tm → Prop
  | mk {j c r} {ds : List Tm} : root.glob j = some (lamsC ds.length (.drec c r)) →
      (∀ d ∈ ds, InstDict root d) → InstDict root (appsC (.glob j) ds)

theorem appsC_src {f : Tm} {ds : List Tm} (hf : f.Src) (hds : ∀ d ∈ ds, d.Src) :
    (appsC f ds).Src := by
  induction ds generalizing f with
  | nil => exact hf
  | cons d ds ih => exact ih ⟨hf, hds d (.head _)⟩ fun d' hd' => hds d' (.tail _ hd')

theorem appsC_closed {f : Tm} {ds : List Tm} (hf : f.Closed) (hds : ∀ d ∈ ds, d.Closed) :
    (appsC f ds).Closed := by
  induction ds generalizing f with
  | nil => exact hf
  | cons d ds ih =>
    exact ih (fun j hj => hj.elim (hf j) (hds d (.head _) j)) fun d' hd' => hds d' (.tail _ hd')

/-- An instance dictionary is a closed source term that steps to a record. -/
theorem InstDict.steps {root : Roots} {d : Tm} (h : InstDict root d) :
    d.Src ∧ d.Closed ∧ ∃ c r, Star (DStep root) d (.drec c r) := by
  induction h with
  | mk hg _ ih =>
    refine ⟨appsC_src trivial fun d hd => (ih d hd).1,
      appsC_closed (fun _ h => h) fun d hd => (ih d hd).2.1, ?_⟩
    obtain ⟨σ, hσ⟩ := inst_steps hg fun d hd => (ih d hd).2.2
    exact ⟨_, _, hσ⟩

/-- **The core form of a method of an instance with premises**: the elaborated method
`meth (apps (inst I) ds) m` is `proj (glob (N.inst I) d₁ … dₖ) (N.meth m)`, the dictionaries of
its premises translated. -/
theorem tr_meth_inst {N : Names} {γ δ : Nat → Nat} {I m} {ds : List Dict}
    {ds' : List Tm} (h : All2 (TrD N δ) ds ds') :
    Tr N γ δ (.meth (.dict (apps (.inst I) ds)) m)
      (.proj (appsC (.glob (N.inst I)) ds') (N.meth m)) := by
  have : ∀ {f f'}, TrD N δ f f' → TrD N δ (apps f ds) (appsC f' ds') := by
    induction h with
    | nil => exact id
    | cons hd _ ih => exact fun hf => ih (.ap hf hd)
  exact .meth (.dict (this .inst))

/-- **Eta-reduction of a method of an instance with premises**: `fun x -> show x` and `show` are
contextually equivalent, `show` the method `l` of the dictionary `M = proj (glob i d₁ … dₖ) l` of an
instance with premises (`tr_meth_inst`), when
- every typed root gives the global `i` a function of `k` parameters, its context, whose body is a
  record `drec c r` (`RealRun.inst`): the dictionary is made by β-steps, without effects;
- each argument `dⱼ` is the dictionary of an instance (`InstDict`), so it steps to a record, a
  value the β-steps take;
- the method is a value in `r`: a method that is no value runs when it is projected, while
  `fun x -> show x` is made at once. Substituting the records keeps it a value. -/
theorem eta_meth_inst {S : Sig} {i : Nat} {l : Label} {ds : List Tm}
    (hi : ∀ root, RootTy S root → ∃ c r w, root.glob i = some (lamsC ds.length (.drec c r)) ∧
      r.field l = some w ∧ Value w)
    (hds : ∀ root, RootTy S root → ∀ d ∈ ds, InstDict root d) :
    CtxEquiv S (.lam (.app ((Tm.proj (appsC (.glob i) ds) l).rename (· + 1)) (.var 0)))
      (.proj (appsC (.glob i) ds) l) := by
  intro root C₁ C₂ hc p₁ p₂ o
  obtain ⟨c, r, w, hg, hw, hv⟩ := hi root p₁.1
  have hR : ∀ g v, root.glob g = some v → v.Src := p₁.2.1.2
  have hd := fun d hd => (hds root p₁.1 d hd).steps
  have hs : (appsC (.glob i) ds).Src := appsC_src trivial fun d h => (hd d h).1
  have hcl : (appsC (.glob i) ds).Closed := appsC_closed (fun _ h => h) fun d h => (hd d h).2.1
  obtain ⟨σ, hσ⟩ := inst_steps hg fun d h => (hd d h).2.2
  have hM : Star (DStep root) (.proj (appsC (.glob i) ds) l) (w.subst σ) :=
    (star_map (fun s => s.proj) hσ).trans
      (.step (.field (Tm.field_map (Homo.subst σ) hw) hv.subst) .refl)
  rw [(show Tm.Closed (.proj (appsC (.glob i) ds) l) from hcl).rename] at hc
  exact EtaHolds.steps p₁.1 hR hM hv.subst hs hcl (.inr ⟨_, _, rfl⟩) C₁ C₂ hc p₁ p₂ o

end Flick.Equiv
