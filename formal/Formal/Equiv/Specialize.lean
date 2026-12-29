import Formal.Equiv.EtaInst
import Formal.Equiv.Steps

/-!
# Contextual equivalence: a function and its copy for known instances

A function with class constraints elaborates to a global that takes a dictionary per constraint,
`λ δ₁ … λ δₖ. b` (T6(b)); a call at known types passes the dictionaries of instances. A compiler
that specializes makes a copy of the function for them, a global of its own whose body has the
dictionaries in the places of the parameters and the methods of the instances in the places of their
projections, and calls the copy.

`specialize` states that this is sound: the call `f d₁ … dₖ` and the copy are contextually
equivalent. The copy's body need not be exactly `b[d₁ … dₖ]`: both have to rewrite to one term by
pure steps of closed terms (`Rewrite`), which project methods of known dictionaries, make the
dictionaries of instances with premises, and unfold the copies the body calls to what those are
copies of. Types are erased in the core, so a copy for types alone has the body of the function.

A function that calls itself does so inside its body, by `fix`, below the dictionaries; its copy
calls the copy of that `fix`.
-/

namespace Flick.Equiv

open Flick.Elab (lamsC appsC lamsC_subst inst_snoc Star Star.trans All2 All2.length)

variable {S : Sig}

/-- `λ^n. b` applied to `n` values steps to `b` with the values for its parameters. -/
theorem lams_steps_inst {root : Roots} : ∀ {vs : List Tm} {b : Tm}, Value b →
    (∀ v ∈ vs, Value v) → Star (DStep root) (appsC (lamsC vs.length b) vs) (b.subst (inst vs.reverse))
  | [], b, _, _ => by
    rw [List.reverse_nil, Tm.subst_fix b _ fun i _ => by simp [inst]]; exact .refl
  | v :: vs, b, hb, hvs => by
    have s : DStep root (.app (.lam (lamsC vs.length b)) v)
        (lamsC vs.length (b.subst (liftS vs.length (inst [v])))) := by
      rw [← lamsC_subst]
      exact .beta (hvs v (.head _)) (by rw [lamsC_subst]; exact lamsC_value hb.subst _)
    have e : (b.subst (liftS vs.length (inst [v]))).subst (inst vs.reverse) =
        b.subst (inst (v :: vs).reverse) := by
      rw [Tm.subst_subst, List.reverse_cons]; congr 1; funext i
      rw [← List.length_reverse]; exact inst_snoc vs.reverse v i
    rw [← e]
    exact .step (s.apps vs) (lams_steps_inst hb.subst fun u hu => hvs u (.tail _ hu))

/-- **A call of a function at known instances is contextually equivalent to its copy for them**,
when every typed root
- gives the global `f` a function of the dictionaries, `λ δ₁ … λ δₖ. b`, with `b` a value: a
  function, which does nothing before it has its own arguments;
- makes each dictionary `dⱼ` by pure steps, a record `vⱼ` (`InstDict.steps`);
- gives the copy `c` a value `v` that rewrites to the term `b[v₁ … vₖ]` rewrites to. -/
theorem specialize {f c : Nat} {ds : List Tm} (hs : ∀ d ∈ ds, d.Src) (hc : ∀ d ∈ ds, d.Closed)
    (h : ∀ root, RootTy S root → root.Src → ∃ b vs v e,
      root.glob f = some (lamsC ds.length b) ∧ Value b ∧
      All2 (fun d v => Star (DStep root) d v ∧ Value v) ds vs ∧
      root.glob c = some v ∧ Value v ∧
      Star (Rewrite root) (b.subst (inst vs.reverse)) e ∧ Star (Rewrite root) v e) :
    CtxEquiv S (appsC (.glob f) ds) (.glob c) := by
  have hsf : (appsC (.glob f) ds).Src := appsC_src trivial hs
  refine ctxEquiv_of_rewrites hsf trivial fun root hroot hR => ?_
  obtain ⟨b, vs, v, e, hgf, hb, hds, hgc, hv, h₁, h₂⟩ := h root hroot hR
  have call : Star (DStep root) (appsC (.glob f) ds) (b.subst (inst vs.reverse)) := by
    refine (args_steps hds).trans (.step ((DStep.glob hgf (lamsC_value hb _)).apps vs) ?_)
    rw [hds.length]; exact lams_steps_inst hb (all2_right hds fun h => h.2)
  exact ⟨e, (DStep.rewrites hroot hR.2 call hsf (appsC_closed (fun _ h => h) hc)).trans h₁,
    .step (.mk (.glob hgc hv) trivial (fun _ h => h) .hole) h₂⟩

/-- **A method of a known instance is contextually equivalent to a global with its body**: the
method `l` of the dictionary `i d₁ … dₖ` of an instance, whose body is a record with the value `w` at
`l`, and a global `m` whose body is `w` with the premises' dictionaries for its parameters. -/
theorem specialize_method {i m : Nat} {l : Label} {ds : List Tm} (hs : ∀ d ∈ ds, d.Src)
    (hc : ∀ d ∈ ds, d.Closed)
    (h : ∀ root, RootTy S root → root.Src → ∃ c r w vs,
      root.glob i = some (lamsC ds.length (.drec c r)) ∧ r.field l = some w ∧ Value w ∧
      All2 (fun d v => Star (DStep root) d v ∧ Value v) ds vs ∧
      root.glob m = some (w.subst (inst vs.reverse))) :
    CtxEquiv S (.proj (appsC (.glob i) ds) l) (.glob m) := by
  have hsd : (appsC (.glob i) ds).Src := appsC_src trivial hs
  refine ctxEquiv_of_rewrites (show Tm.Src (.proj (appsC (.glob i) ds) l) from hsd) trivial
    fun root hroot hR => ?_
  obtain ⟨c, r, w, vs, hgi, hw, hv, hds, hgm⟩ := h root hroot hR
  have dict : Star (DStep root) (appsC (.glob i) ds) ((Tm.drec c r).subst (inst vs.reverse)) := by
    refine (args_steps hds).trans (.step ((DStep.glob hgi (lamsC_value .drec _)).apps vs) ?_)
    rw [hds.length]; exact lams_steps_inst .drec (all2_right hds fun h => h.2)
  have proj : Star (DStep root) (.proj (appsC (.glob i) ds) l) (w.subst (inst vs.reverse)) :=
    (star_map (fun s => s.proj) dict).trans
      (.step (.field (Tm.field_map (Homo.subst _) hw) hv.subst) .refl)
  exact ⟨_, DStep.rewrites hroot hR.2 proj hsd (appsC_closed (fun _ h => h) hc),
    .step (.mk (.glob hgm hv.subst) trivial (fun _ h => h) .hole) .refl⟩

end Flick.Equiv
