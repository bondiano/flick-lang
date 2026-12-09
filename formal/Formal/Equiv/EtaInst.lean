import Formal.Equiv.DStep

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
      | proj | inField => exact .inr ⟨_, _, rfl⟩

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
