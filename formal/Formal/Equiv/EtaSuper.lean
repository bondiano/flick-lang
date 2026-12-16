import Formal.Equiv.EtaInst

/-!
# Contextual equivalence: eta-reduction of a method reached through a superclass slot

A method of a superclass, taken from the dictionary of a subclass, elaborates to two projections
(`Tr.meth`, `TrD.slot`; `tr_meth_super`): `proj (proj d (N.slot k)) l`. A slot of a dictionary
comes from a given (`Clo.super`), so `d` is a parameter of the declaration, or a slot of one; it
becomes the dictionary of an instance once a call binds the parameter to a closed derivation.

The slot of an instance's record is the dictionary of the superclass over the instance's premises
(`RealRun.inst`), a global applied to dictionaries, or a slot of a premise: no value, as a record
evaluates a field only when it is projected. A dictionary built from such globals (`DictTm`) is
ready (`Ready`): its steps (`DStep`, with a slot stepping inside its record, `DStep.inField`) reach
a record whose slots are ready again and whose method `l` is a value (`DictTm.ready`). So the
projections reach the method by dictionary steps, where `EtaHolds.steps` applies.

A parameter itself is not covered: a context may bind it to any record of its type, whose slot may
run forever when projected (a field is typed at the pure stage, which allows a recursive call),
while `fun x -> M x` is made at once. Eta holds of the dictionaries a call binds.
-/

namespace Flick.Equiv

open Flick.Elab (lamsC appsC lamsC_subst Star Star.trans inst_snoc TrD Tr Names Dict trDt)

variable {S : Sig}

section
variable {root : Roots} {slots : Nat → Label → Option Nat} {l : Label} {lc : Nat}

/-- `e` steps to a dictionary record of class `c` whose method `l` is a value when `c` is `lc`,
and whose superclass slots are there and ready: `slots c s = some c'` names the class `c'` of the
dictionary that the records of class `c` hold at `s`. -/
inductive Ready (root : Roots) (slots : Nat → Label → Option Nat) (l : Label) (lc : Nat) :
    Nat → Tm → Prop
  | mk {c r} : (c = lc → ∃ w, r.field l = some w ∧ Value w) →
      (∀ s c', slots c s = some c' → ∃ w, r.field s = some w) →
      (∀ s c' w, slots c s = some c' → r.field s = some w → Ready root slots l lc c' w) →
      Ready root slots l lc c (.drec c r)
  | step {c e e'} : DStep root e e' → Ready root slots l lc c e' → Ready root slots l lc c e

/-- The dictionary terms of class `c` over parameters of the classes `cs`, the parameter `i` of
class `cs[i]`: a parameter; a global whose body takes `ps.length` parameters to a record of class
`c` (an instance, a structural dictionary; `RealRun`), applied to dictionaries of the classes
`ps`, its slots dictionary terms over its parameters and its method `l` a value when `c` is `lc`;
or the slot of a dictionary. -/
inductive DictTm (root : Roots) (slots : Nat → Label → Option Nat) (l : Label) (lc : Nat) :
    List Nat → Nat → Tm → Prop
  | var {cs i c} : cs[i]? = some c → DictTm root slots l lc cs c (.var i)
  | glob {cs j c r} {ps : List Nat} {ds : List Tm} :
      root.glob j = some (lamsC ps.length (.drec c r)) →
      (c = lc → ∃ w, r.field l = some w ∧ Value w) →
      (∀ s c', slots c s = some c' → ∃ w, r.field s = some w) →
      (∀ s c' w, slots c s = some c' → r.field s = some w →
        DictTm root slots l lc ps.reverse c' w) →
      ds.length = ps.length →
      (∀ (i : Nat) d p, ds[i]? = some d → ps[i]? = some p → DictTm root slots l lc cs p d) →
      DictTm root slots l lc cs c (appsC (.glob j) ds)
  | slot {cs c c' d s} : slots c s = some c' → DictTm root slots l lc cs c d →
      DictTm root slots l lc cs c' (.proj d s)

theorem Ready.of_star {c : Nat} {e e' : Tm} (h : Star (DStep root) e e')
    (hr : Ready root slots l lc c e') : Ready root slots l lc c e := by
  induction h with
  | refl => exact hr
  | step s _ ih => exact .step s (ih hr)

theorem Ready.value {c : Nat} {e : Tm} (h : Ready root slots l lc c e) :
    ∃ v, Star (DStep root) e v ∧ Value v ∧ Ready root slots l lc c v := by
  induction h with
  | mk h₁ h₂ h₃ => exact ⟨_, .refl, .drec, .mk h₁ h₂ h₃⟩
  | step s _ ih =>
    obtain ⟨v, hs, hv, hr⟩ := ih
    exact ⟨v, .step s hs, hv, hr⟩

/-- The field of a record that is ready: the projection steps the field to its record, in
place, then takes it. -/
theorem Ready.field {c cr : Nat} {r w : Tm} {s : Label} (hw : r.field s = some w)
    (h : Ready root slots l lc c w) : Ready root slots l lc c (.proj (.drec cr r) s) := by
  induction h generalizing r with
  | mk h₁ h₂ h₃ => exact .step (.field hw .drec) (.mk h₁ h₂ h₃)
  | step s _ ih => exact .step (.inField hw s) (ih (Tm.field_putField hw))

/-- The slot of a ready dictionary is ready. -/
theorem Ready.proj {c c' : Nat} {s : Label} {e : Tm} (h : Ready root slots l lc c e) :
    slots c s = some c' → Ready root slots l lc c' (.proj e s) := by
  induction h with
  | mk _ h₂ h₃ =>
    intro hs
    obtain ⟨w, hw⟩ := h₂ _ _ hs
    exact Ready.field hw (h₃ _ _ _ hs hw)
  | step st _ ih => exact fun hs => .step st.proj (ih hs)

theorem appsC_subst (σ : Nat → Tm) : ∀ (f : Tm) (ds : List Tm),
    (appsC f ds).subst σ = appsC (f.subst σ) (ds.map (·.subst σ))
  | _, [] => rfl
  | f, d :: ds => appsC_subst σ (.app f d) ds

theorem appsC_free {j : Nat} : ∀ {f : Tm} {ds : List Tm}, (appsC f ds).Free j →
    f.Free j ∨ ∃ d ∈ ds, d.Free j
  | _, [], h => .inl h
  | f, d :: ds, h => by
    rcases appsC_free (f := .app f d) (ds := ds) h with (h | h) | ⟨d', hd', h⟩
    · exact .inl h
    · exact .inr ⟨d, .head _, h⟩
    · exact .inr ⟨d', .tail _ hd', h⟩

theorem mem_pair {α β : Type} {ds : List α} {ps : List β} {d : α} (hl : ds.length = ps.length)
    (hd : d ∈ ds) : ∃ (i : Nat) (p : β), ds[i]? = some d ∧ ps[i]? = some p := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
  have : i < ps.length := hl ▸ (List.getElem?_eq_some_iff.mp hi).1
  exact ⟨i, ps[i], hi, List.getElem?_eq_getElem this⟩

theorem DictTm.src {cs : List Nat} {c : Nat} {d : Tm} (h : DictTm root slots l lc cs c d) :
    d.Src := by
  induction h with
  | var => trivial
  | glob _ _ _ _ hl _ _ ih =>
    exact appsC_src trivial fun d hd =>
      let ⟨i, p, h₁, h₂⟩ := mem_pair hl hd
      ih i d p h₁ h₂
  | slot _ _ ih => exact ih

theorem DictTm.free {cs : List Nat} {c : Nat} {d : Tm} (h : DictTm root slots l lc cs c d)
    {j : Nat} : d.Free j → ∃ c', cs[j]? = some c' := by
  induction h with
  | var hi => intro hj; cases hj; exact ⟨_, hi⟩
  | glob _ _ _ _ hl _ _ ih =>
    intro hj
    rcases appsC_free hj with hj | ⟨d, hd, hj⟩
    · exact hj.elim
    · obtain ⟨i, p, h₁, h₂⟩ := mem_pair hl hd
      exact ih i d p h₁ h₂ hj
  | slot _ _ ih => exact ih

/-- Arguments that are ready step to records, in place. -/
theorem ready_args : ∀ {ds : List Tm} {ps : List Nat}, ds.length = ps.length →
    (∀ (i : Nat) d p, ds[i]? = some d → ps[i]? = some p → Ready root slots l lc p d) →
    ∃ vs : List Tm, vs.length = ps.length ∧ (∀ v ∈ vs, Value v) ∧
      (∀ (i : Nat) p v, ps[i]? = some p → vs[i]? = some v → Ready root slots l lc p v) ∧
      ∀ f, Star (DStep root) (appsC f ds) (appsC f vs)
  | [], [], _, _ => ⟨[], rfl, by simp, by simp, fun _ => .refl⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | d :: ds, p :: ps, hl, h => by
    obtain ⟨v, hs, hv, hr⟩ := (h 0 d p rfl rfl).value
    obtain ⟨vs, hl', hvs, hr', hst⟩ := ready_args (ds := ds) (ps := ps) (by simpa using hl)
      (fun i d p h₁ h₂ => h (i + 1) d p (by simpa using h₁) (by simpa using h₂))
    refine ⟨v :: vs, by simp [hl'], ?_, ?_, fun f => ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hv
      · exact hvs u hu
    · intro i q u h₁ h₂
      cases i with
      | zero => simp at h₁ h₂; subst h₁ h₂; exact hr
      | succ i => exact hr' i q u (by simpa using h₁) (by simpa using h₂)
    · exact (star_map (f := fun a => appsC (.app f a) ds) (fun s => s.appR.apps _) hs).trans
        (hst (.app f v))

/-- `λ^n. b` applied to `n` values steps to `b` with the values, the last one innermost. -/
theorem lams_inst {b : Tm} (hb : Value b) {vs : List Tm} (hvs : ∀ v ∈ vs, Value v) :
    Star (DStep root) (appsC (lamsC vs.length b) vs) (b.subst (inst vs.reverse)) := by
  induction vs generalizing b with
  | nil => rw [Tm.subst_fix b _ fun i _ => by simp [inst]]; exact .refl
  | cons v vs ih =>
    have s : DStep root (.app (.lam (lamsC vs.length b)) v)
        (lamsC vs.length (b.subst (liftS vs.length (inst [v])))) := by
      rw [← lamsC_subst]
      exact .beta (hvs v (.head _)) (by rw [lamsC_subst]; exact lamsC_value hb.subst _)
    have e : (b.subst (liftS vs.length (inst [v]))).subst (inst vs.reverse) =
        b.subst (inst (v :: vs).reverse) := by
      rw [Tm.subst_subst, List.reverse_cons]; congr 1; funext i
      rw [← List.length_reverse]; exact inst_snoc vs.reverse v i
    rw [← e]
    exact .step (s.apps vs) (ih hb.subst fun u hu => hvs u (.tail _ hu))

/-- The values of the parameters, the last argument innermost, are ready at their classes. -/
theorem ready_inst {ps : List Nat} {vs : List Tm} (hl : vs.length = ps.length)
    (h : ∀ (i : Nat) p v, ps[i]? = some p → vs[i]? = some v → Ready root slots l lc p v) :
    ∀ (i : Nat) c, ps.reverse[i]? = some c → Ready root slots l lc c (inst vs.reverse i) := by
  intro i c hi
  have hp : i < ps.length := by simpa using (List.getElem?_eq_some_iff.mp hi).1
  have hv : i < vs.reverse.length := by simpa [hl] using hp
  rw [List.getElem?_reverse hp] at hi
  simp only [inst, dite_eq_left hv, List.getElem_reverse]
  exact h _ c _ (by rw [hl]; exact hi) (List.getElem?_eq_getElem _)

/-- **A dictionary term over ready parameters is ready.** -/
theorem DictTm.ready {cs : List Nat} {c : Nat} {w : Tm} (h : DictTm root slots l lc cs c w) :
    ∀ {σ : Nat → Tm}, (∀ (i : Nat) c', cs[i]? = some c' → Ready root slots l lc c' (σ i)) →
      Ready root slots l lc c (w.subst σ) := by
  induction h with
  | var hi => intro σ hσ; exact hσ _ _ hi
  | @glob cs j c r ps ds hg hm hex _ hl _ ihf ihd =>
    intro σ hσ
    obtain ⟨vs, hvl, hvs, hvr, hst⟩ := ready_args (ds := ds.map (·.subst σ)) (ps := ps)
      (by simpa using hl) (fun i d p h₁ h₂ => by
        rw [List.getElem?_map] at h₁
        cases hd : ds[i]? with
        | none => rw [hd] at h₁; cases h₁
        | some d₀ => rw [hd] at h₁; cases h₁; exact ihd i d₀ p hd h₂ hσ)
    have hσ' := ready_inst hvl hvr
    rw [appsC_subst]
    refine Ready.of_star ((hst _).trans (.step ((DStep.glob hg (lamsC_value .drec _)).apps vs)
      (by rw [← hvl]; exact lams_inst .drec hvs))) (.mk ?_ ?_ ?_)
    · intro hc
      obtain ⟨w, hw, hv⟩ := hm hc
      exact ⟨_, Tm.field_map (Homo.subst _) hw, hv.subst⟩
    · intro s c' hs
      obtain ⟨w, hw⟩ := hex s c' hs
      exact ⟨_, Tm.field_map (Homo.subst _) hw⟩
    · intro s c' w' hs hw'
      obtain ⟨w, hw⟩ := hex s c' hs
      rw [Tm.field_map (Homo.subst _) hw] at hw'
      cases hw'
      exact ihf s c' w hs hw hσ'
  | slot hs _ ih => intro σ hσ; exact (ih hσ).proj hs

end

/-- **The core form of a method reached through a superclass slot**: the elaborated method
`meth (slot d k) m` is `proj (proj d' (N.slot k)) (N.meth m)`, `d'` the dictionary `d`
translated. -/
theorem tr_meth_super {N : Names} {γ δ : Nat → Nat} {d : Dict} {k m : Nat} :
    Tr N γ δ (.meth (.dict (.slot d k)) m)
      (.proj (.proj (trDt N δ d) (N.slot k)) (N.meth m)) :=
  .meth (.dict (.slot (TrD.total δ d)))

/-- **Eta-reduction of a method of a dictionary term**: `fun x -> m x` and `m`, the method `l` of
a closed dictionary term `D` of the class `lc` (`DictTm`), are contextually equivalent when every
typed root makes `D` of globals whose bodies take their premises to records, whose superclass
slots (`slots`) are dictionary terms over the premises, and whose method `l`, in a record of the
class `lc`, is a value. `D` steps to such a record (`DictTm.ready`), and the projection reaches
the method by dictionary steps. -/
theorem eta_meth_dict {S : Sig} {D : Tm} {l : Label} {slots : Nat → Label → Option Nat}
    {lc : Nat} (hD : ∀ root, RootTy S root → DictTm root slots l lc [] lc D) :
    CtxEquiv S (.lam (.app ((Tm.proj D l).rename (· + 1)) (.var 0))) (.proj D l) := by
  intro root C₁ C₂ hc p₁ p₂ o
  have h := hD root p₁.1
  have hR : ∀ g v, root.glob g = some v → v.Src := p₁.2.1.2
  have hcl : D.Closed := fun j hj => by obtain ⟨_, h'⟩ := h.free hj; simp at h'
  have hr : Ready root slots l lc lc D := by
    have := h.ready (σ := .var) (fun _ _ h' => by simp at h')
    rwa [Tm.subst_fix D _ fun _ _ => rfl] at this
  obtain ⟨v, hst, hv, hrv⟩ := hr.value
  cases hrv with
  | step s _ => exact absurd hv s.not_value
  | mk hm _ _ =>
    obtain ⟨w, hw, hwv⟩ := hm rfl
    have hM : Star (DStep root) (.proj D l) w :=
      (star_map (fun s => s.proj) hst).trans (.step (.field hw hwv) .refl)
    rw [(show Tm.Closed (.proj D l) from hcl).rename] at hc
    exact EtaHolds.steps p₁.1 hR hM hwv h.src hcl (.inr ⟨_, _, rfl⟩) C₁ C₂ hc p₁ p₂ o

/-- **Eta-reduction of a method reached through a superclass slot**: `fun x -> eq x` and `eq`
are contextually equivalent, `eq` the method `l` of the superclass `lc` taken from the slot `s`
of a dictionary `D` of the class `c` (`M = proj (proj D s) l`, `tr_meth_super`), when
- every typed root makes `D` a closed dictionary term (`DictTm`): an instance or structural
  global applied to such terms, nested contexts included, or a slot of one;
- each global's body takes its premises to a record (`RealRun`): a dictionary is made by
  pure steps, without effects;
- the slots of each such record are dictionary terms over its premises (the superclass
  dictionaries of `RealRun.inst`): a slot that is no value steps to a record when projected;
- the method `l` of each record of the class `lc` is a value: a method that is no value runs
  when it is projected, while `fun x -> eq x` is made at once.
`D` a parameter of the declaration is not covered: a context may bind it to a record whose slot
runs forever when projected; eta holds of the dictionaries a call binds to it. -/
theorem eta_meth_super {S : Sig} {D : Tm} {s l : Label} {slots : Nat → Label → Option Nat}
    {c lc : Nat} (hD : ∀ root, RootTy S root → DictTm root slots l lc [] c D)
    (hs : slots c s = some lc) :
    CtxEquiv S (.lam (.app ((Tm.proj (.proj D s) l).rename (· + 1)) (.var 0)))
      (.proj (.proj D s) l) :=
  eta_meth_dict fun root h => .slot hs (hD root h)

end Flick.Equiv
