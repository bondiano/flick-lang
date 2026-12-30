import Formal.Revision.Reading
import Formal.Revision.Unchanged

/-!
# The same clauses in both revisions

Two contracts whose clauses are the same code, and reach only what is unchanged, say the same,
and no certificate is asked for. `Unchanged.allows` and `Unchanged.promises` say so of arguments
and results without functions, whatever the clauses call. `domain_of_same` says it of all
arguments, for contracts that the checker accepted: such a clause looks into no function that it
is given and into no value of a type parameter.
-/

namespace Flick.Contract

open Flick.FixedWidth Flick.Refine Flick.Omega

variable {P Q : Program} {S : Def → Prop} {T : Name → Prop} {R : Name → Prop} {A : Val → Prop}

mutual
theorem Val.Built.alike (h : ∀ v, A v → Alike P Q S R v v) {v : Val} :
    Val.Built A v → Alike P Q S R v v
  | .part hv => h v hv
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .con hs => .con (Val.BuiltAll.alike h hs)
theorem Val.BuiltAll.alike (h : ∀ v, A v → Alike P Q S R v v) {vs : List Val} :
    Val.BuiltAll A vs → AlikeAll P Q S R vs vs
  | .nil => .nil
  | .cons hv hs => .cons (hv.alike h) (Val.BuiltAll.alike h hs)
end

/-- **Contracts with the same clauses allow the same arguments**, those with functions among
them. -/
theorem domain_of_same {g g' : Spec} (h : Unchanged P Q S T) (hc : SameContract S T g g')
    (hadm : Admitted P g) (hadm' : Admitted Q g') : Domain .exact P Q g g' := by
  intro vals hallows
  obtain ⟨m, hm⟩ := HasTys.marked (S := P) (T := fun _ => True)
    ⟨fun _ _ _ h => h, fun _ _ _ _ _ _ _ _ => trivial⟩ vals _ (fun _ _ => trivial) hallows.1
  have himg : ∀ {P : Program} {code stand}, Images P (.args stand) code (m .standIn) (m stand) :=
    fun {P code stand} => hm.image (C := .args stand) Change.args_keeps
  have hold := hadm.standIn hallows (hm.typed _) (by
    have := himg (P := P) (code := .ranged) (stand := id); rwa [hm.same] at this)
  -- one stand-in for every part
  let u : (Val → Val) := fun _ => Val.standIn .unit
  have halike : AlikeAll P Q S (fun _ => False) (m u) (m u) := (hm.built u).alike (by
    rintro _ ⟨_, rfl⟩
    exact .code rfl rfl rfl (by simp [Term.refs]) (.cons .unit .nil))
  have htys : ∀ f, HasTys Q (m f) (g'.params.map (·.2)) := fun f =>
    HasTys.same h.types _ _ hc.params (fun d hd => hc.datas d (by simp [hd])) (hm.typed f)
  have hat : ∀ {P : Program} {g : Spec} {r : Term} {b : Bool} (f : Val → Val),
      RunWith .strict P (.term .exact (g.env (m .standIn)) r) (.bool b) →
      Run P (.term .exact (g.env (m f)) r) (.bool b) := fun f hr => by
    obtain ⟨w, hw, hi⟩ := hr.carry (Change.args_fits (.inr rfl) fun _ => .inr rfl)
      (.term (.inl rfl) (.bindAll _ (himg (stand := f)) .nil) (.refl rfl rfl _))
    exact hi.bool_eq ▸ hw
  have hnew : ∀ d ∈ g'.requires, HoldsWith .strict Q (g'.env (m .standIn)) d :=
    forall_of_before _ fun before d after heq hbefore => by
      obtain ⟨b, hb⟩ := hadm' _ (htys _) before d after heq hbefore
      obtain ⟨c, hmem, hcd, hr⟩ := hc.requires.mem (heq ▸ by simp : d ∈ g'.requires)
      obtain ⟨w, hw, hi⟩ := h.clause (by simpa using (hm.typed u).length)
        (by simpa using (htys u).length) halike hcd hr (hat u (hold c hmem))
      have := (hat u hb).det (hi.eq _ (.inl rfl) ▸ hw)
      cases this
      exact hb
  exact ⟨hm.same ▸ htys id, fun d hd => hm.same ▸ hat id (hnew d hd)⟩

end Flick.Contract
