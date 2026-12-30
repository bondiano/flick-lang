import Formal.Contract.Strict
import Formal.Revision.Close
import Formal.Revision.Obligations

/-!
# The clauses that the statement assumes

The statement about two bodies takes the `require` clauses of the old contract over the integers
and with every definition in place. `Allows.exact`: a clause that is true with each result
in it an `Int` is true over the integers. `Admitted.standIn`: a clause that the checker admitted is
true with each step of what it names an `Int`, so it does not matter in which arithmetic that is
read once it is in place. Both hold at the stand-ins too.
-/

namespace Flick.Contract

open Flick.FixedWidth Flick.Refine Flick.Omega

/-! ## The ways to carry a run -/

/-- To other arguments. A step that has an `Int` in `ranged` has the same one in any reading. -/
def Change.args (stand : Val → Val) : Change := ⟨id, fun a b => a = b ∨ a = .ranged, stand, true⟩

/-- To other arguments of a body. -/
def Change.body (stand : Val → Val) : Change :=
  ⟨id, fun a b => a = .wraps ∧ b = .wraps, stand, true⟩

/-- To the closed code, which has one arithmetic `b`. -/
def Change.closed (r : Name → Name) (b : Arith) (stand : Val → Val) : Change :=
  ⟨Ctor.ren r, fun a c => (a = b ∨ a = .ranged) ∧ c = b, stand, false⟩

variable {P Q S : Program} {T : Name → Prop} {stand : Val → Val}

theorem result_ranged {b : Arith} {n r : Int} (h : Arith.ranged.result n = some r) :
    b.result n = some r := by
  simp only [Arith.result] at h
  split at h
  · next hr =>
    obtain rfl := Option.some.inj h
    cases b
    · exact congrArg some (wrap_eq_iff.mpr (inRange_iff.mpr hr))
    · rfl
    · simp [Arith.result, hr]
  · simp at h

theorem Change.args_fits {ρ : Rules} (hcode : ρ.code = .wraps ∨ ρ.code = .ranged)
    (hunder : ∀ a, ρ.under a = .wraps ∨ ρ.under a = .ranged) :
    (Change.args stand).Fits ρ .program P P where
  ctor _ _ h := h
  arity _ := rfl
  result h hr := h.elim (fun h => h ▸ hr) fun h => result_ranged (h ▸ hr)
  keep _ := ⟨rfl, rfl, hcode, fun _ => hunder _⟩
  unfold h := by cases h

theorem Change.body_fits : (Change.body stand).Fits .program .program P P where
  ctor _ _ h := h
  arity _ := rfl
  result h hr := by rw [h.2, ← h.1]; exact hr
  keep _ := ⟨rfl, rfl, ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  unfold h := by cases h

theorem Change.closed_fits {ρ : Rules} {b : Arith} {r : Name → Name}
    (hr : ∀ d e, r d = r e → d = e) (hcode : ρ.code = b ∨ ρ.code = .ranged)
    (hunder : ∀ a, ρ.under a = b ∨ ρ.under a = .ranged) :
    (Change.closed r b stand).Fits ρ .program P S where
  ctor := Ctor.ren_inj hr
  arity := Ctor.ren_arity r
  result h hr := by
    obtain ⟨h | h, rfl⟩ := h
    · exact h ▸ hr
    · exact result_ranged (h ▸ hr)
  keep h := by cases h
  unfold _ _ _ h := ⟨⟨hcode, h.2⟩, hunder _, h.2⟩

theorem Change.args_keeps : (Change.args stand).Keeps T := ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩
theorem Change.body_keeps : (Change.body stand).Keeps T := ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩
theorem Change.closed_keeps {r : Name → Name} {b : Arith} (hr : ∀ d, T d → r d = d) :
    (Change.closed r b stand).Keeps T :=
  ⟨fun _ => rfl, fun d _ _ hd => by simp [Change.closed, Ctor.ren, hr d hd]⟩

theorem Image.bool_eq {C : Change} {code : Arith} {b : Bool} {w : Val}
    (h : Image P C code (.bool b) w) : w = .bool b := by cases h; rfl

/-! ## Clauses -/

/-- **A clause that is true with each result in it an `Int` is true over the integers.** So
whichever of these two readings of an assumed clause is taken, the statement has all the arguments
that the contract allows. -/
theorem Allows.exact {g : Spec} {vals : List Val} (h : Allows .ranged P g vals) :
    Allows .exact P g vals :=
  ⟨h.1, fun r hr => by
    obtain ⟨w, hw, hi⟩ := RunWith.carry (Change.args_fits (stand := id) (.inl rfl)
      fun _ => .inl rfl) (h.2 r hr) (.term (b := .exact) (.inr rfl)
        (.refl rfl rfl (fun _ => Or.inl rfl) _) (.refl rfl rfl r))
    exact hi.bool_eq ▸ hw⟩

/-- What holds of each member once it holds of those in front of it. -/
theorem forall_of_before {α : Type} {p : α → Prop} : (l : List α) →
    (∀ before x after, l = before ++ x :: after → (∀ y ∈ before, p y) → p x) → ∀ x ∈ l, p x
  | [], _, _, h => by simp at h
  | y :: l, h, x, hx => by
    have hy := h [] y l rfl (by simp)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · refine forall_of_before l (fun before x after hl hb => ?_) x hx
      refine h (y :: before) x after (by simp [hl]) fun z hz => ?_
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact hb z hz

/-- Admitted clauses that are true at the arguments are true at the stand-ins, even where each
function they name must have only results that are `Int`s. -/
theorem Admitted.standIn {g : Spec} {vals toks : List Val} (h : Admitted P g)
    (hallows : Allows .exact P g vals) (htoks : HasTys P toks (g.params.map (·.2)))
    (hi : Images P (.args id) .ranged toks vals) :
    ∀ r ∈ g.requires, HoldsWith .strict P (g.env toks) r :=
  forall_of_before _ fun before r after hreq hbefore => by
    obtain ⟨b, hb⟩ := h toks htoks before r after hreq hbefore
    obtain ⟨w, hw, hi⟩ := hb.carry (Change.args_fits (.inr rfl) fun _ => .inr rfl)
      (.term (.inl rfl) (.bindAll _ hi .nil) (.refl rfl rfl r))
    rw [hi.bool_eq] at hw
    have := hw.det (hallows.2 r (hreq ▸ by simp))
    simp only [Val.bool.injEq] at this
    subst this
    exact hb

/-- So the contract allows the stand-ins. -/
theorem allows_of_strict {g : Spec} {toks : List Val} (htoks : HasTys P toks (g.params.map (·.2)))
    (hi : Images P (.args .standIn) .ranged toks toks)
    (h : ∀ r ∈ g.requires, HoldsWith .strict P (g.env toks) r) : Allows .exact P g toks :=
  ⟨htoks, fun r hr => by
    obtain ⟨w, hw, hi⟩ := (h r hr).carry (Change.args_fits (.inr rfl) fun _ => .inr rfl)
      (.term (.inl rfl) (.bindAll _ hi .nil) (.refl rfl rfl r))
    exact hi.bool_eq ▸ hw⟩

end Flick.Contract
