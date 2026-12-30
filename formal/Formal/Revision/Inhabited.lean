import Formal.Contract.Compute
import Formal.Contract.Session
import Formal.Revision.Obligations

/-!
# Whether a contract allows any arguments

`compared` is about the arguments that the old contract allows, so of a contract that allows none
it says nothing (`says_nothing`). The compiler asks apart, before it compares anything:

- that there are some: it finds arguments, and the checker accepts that each `require` is true of
  them. Here the clauses are evaluated instead (`Inhabited.of_allowed`).
- that there are none: the checker accepts that a function whose value is always `false` keeps the
  promise that it is `true` (`not_inhabited_of_never`). The report that no path reaches a body says
  the same (`not_inhabited_of_vacuous`).
-/

namespace Flick.Contract

variable {P Q : Program} {g : Fn} {K : Known} {fuel : Nat} {cert : Cert}

/-- **Arguments at which each `require` evaluates to `true`** are allowed. -/
theorem Inhabited.of_allowed {g : Spec} {vals : List Val} (h : allowed P fuel g vals = true) :
    Inhabited .exact P g := ⟨vals, allowed_sound h⟩

/-- **A contract reported as vacuous allows no arguments.** -/
theorem not_inhabited_of_vacuous (hK : K.Of .program P)
    (h : checkFn K fuel g cert = .ok .vacuous) : ¬ Inhabited .exact P g.toSpec :=
  fun ⟨_, hv, hreq⟩ => vacuous_sound hK h hv hreq

/-- With the arguments of `g` it has the value `false`, and it promises `true`. -/
def Fn.never (g : Fn) : Fn :=
  { g with result := .bool, ensures := [.lam 0 (.var 0)], body := .bool false }

/-- **If such a function keeps its contract, no arguments are allowed.** -/
theorem not_inhabited_of_never {c : Coverage} (hK : K.Of .program P)
    (h : checkFn K fuel g.never cert = .ok c) : ¬ Inhabited .exact P g.toSpec := by
  intro ⟨vals, hv, hreq⟩
  obtain ⟨v, hrun, -, hens⟩ := checkFn_sound hK h vals hv hreq
  obtain ⟨f, hf, h⟩ := hens _ (.head _)
  cases hrun
  cases hf
  cases h with | beta h =>
  cases h with | var h => simp at h

/-- **Of a contract that allows no arguments the other obligations hold**, whatever the new
function is. -/
theorem says_nothing {a : Arith} (h : ¬ Inhabited a P g.toSpec) (g' : Fn) :
    Domain a P Q g.toSpec g'.toSpec ∧ Guarantee a P Q g.toSpec g'.toSpec ∧ SameBody a P Q g g' :=
  ⟨fun vals hv => absurd ⟨vals, hv⟩ h, fun vals _ hv => absurd ⟨vals, hv⟩ h,
    fun vals _ hv => absurd ⟨vals, hv⟩ h⟩

end Flick.Contract
