import Formal.Revision.Obligations
import Formal.Revision.Same

/-!
# A changed function in any context

`Run.kept`: let every definition a term reaches be the same code in both programs, or a function
whose body was shown to give the same values where its old contract allows the arguments. If the
old program evaluates the term and calls each changed function inside its old contract, the new
program gives the same value.

A call passes the changed function values without functions in them. A type parameter may stand
for a function, and nothing here says that a body does not look into one.
-/

namespace Flick.Contract

mutual
/-- A type whose values contain no function: `Bool`, `Int`, `Unit` and tuples of these. -/
def Ty.ground : Ty → Bool
  | .int | .bool | .unit => true
  | .tuple ts => Ty.groundAll ts
  | _ => false
def Ty.groundAll : List Ty → Bool
  | [] => true
  | t :: ts => t.ground && Ty.groundAll ts
end

mutual
theorem HasTy.plain {P : Program} : (v : Val) → (t : Ty) → t.ground → HasTy P v t → v.plain
  | .int _, .int, _, _ | .bool _, .bool, _, _ | .unit, .unit, _, _ => rfl
  | .con _ vs, .tuple ts, ht, h => by
    simp only [HasTy] at h
    simpa only [Val.plain] using HasTys.plain vs ts (by simpa only [Ty.ground] using ht) h.2
  | _, .data .., ht, _ | _, .rigid _, ht, _ | _, .fn .., ht, _ | _, .refused, ht, _ => by
    simp [Ty.ground] at ht
  | .int _, .bool, _, h | .int _, .unit, _, h | .int _, .tuple _, _, h | .bool _, .int, _, h
  | .bool _, .unit, _, h | .bool _, .tuple _, _, h | .unit, .int, _, h | .unit, .bool, _, h
  | .unit, .tuple _, _, h | .con .., .int, _, h | .con .., .bool, _, h | .con .., .unit, _, h
  | .clo .., .int, _, h | .clo .., .bool, _, h | .clo .., .unit, _, h | .clo .., .tuple _, _, h
  | .fn .., .int, _, h | .fn .., .bool, _, h | .fn .., .unit, _, h | .fn .., .tuple _, _, h => by
    simp [HasTy] at h
theorem HasTys.plain {P : Program} : (vs : List Val) → (ts : List Ty) → Ty.groundAll ts →
    HasTys P vs ts → Val.plainAll vs
  | [], _, _, _ => rfl
  | v :: vs, t :: ts, ht, h => by
    simp only [Ty.groundAll, Bool.and_eq_true] at ht
    simp only [HasTys] at h
    simp only [Val.plainAll, Bool.and_eq_true]
    exact ⟨HasTy.plain v t ht.1 h.1, HasTys.plain vs ts ht.2 h.2⟩
  | _ :: _, [], _, h => by simp [HasTys] at h
end

/-- What the comparison of a changed function `f` gives its callers: at arguments that the old
contract allows, the new body has the value of the old one. -/
def Kept (a : Arith) (P Q : Program) (f : Name) : Prop :=
  ∃ g g', P.fn? f = some g ∧ Q.fn? f = some g' ∧ g'.params.length = g.params.length ∧
    ∀ vals v, Val.plainAll vals → Allows a P g.toSpec vals → Yields P g vals v →
      v.plain ∧ Yields Q g' vals v

/-- **own** of the old function and **body** give it, for a result without functions. -/
theorem Kept.of {a : Arith} {P Q : Program} {f : Name} {g g' : Fn} (hg : P.fn? f = some g)
    (hg' : Q.fn? f = some g') (hlen : g'.params.length = g.params.length) (hown : Own a P g)
    (hbody : SameBody a P Q g g') (hground : g.result.ground) : Kept a P Q f :=
  ⟨g, g', hg, hg', hlen, fun vals v _ hallows hv => by
    obtain ⟨w, hw, hty, -⟩ := hown vals hallows
    exact ⟨hw.det hv ▸ HasTy.plain _ _ hground hty, hbody vals v hallows hv⟩⟩

/-- A call that a context may make: of a changed function, where its old contract allows it. -/
def InContract (a : Arith) (P : Program) (R : Name → Prop) (f : Name) (vals : List Val) : Prop :=
  R f → Val.plainAll vals ∧ ∀ g, P.fn? f = some g → Allows a P g.toSpec vals

/-- **Every context has the same value after the change.** `S` holds what the term reaches, and
`R` the functions among them that changed. -/
theorem Run.kept {a : Arith} {P Q : Program} {S : Def → Prop} {R : Name → Prop}
    (hsame : ∀ d, S d → (∀ f, d = .value f → ¬ R f) → SameCode P Q S d)
    (hkept : ∀ f, R f → Kept a P Q f) {b : Arith} {t : Term} (hrefs : ∀ d ∈ t.refs, S d) {v : Val}
    (hv : v.plain) (h : Within (InContract a P R) P (.term b [] t) v) :
    Run Q (.term b [] t) v := by
  have hm : Matches P Q S R (InContract a P R) := by
    refine ⟨hsame, fun f hf => ?_⟩
    obtain ⟨g, g', hg, hg', hlen, hres⟩ := hkept f hf
    refine ⟨g, g', hg, hg', hlen, fun vals vals' v halike hA hrun => ?_⟩
    obtain ⟨hplain, hallows⟩ := hA hf
    obtain rfl := halike.eq _ (.inl hplain)
    obtain ⟨hv, hgives⟩ := hres vals v hplain (hallows g hg) hrun
    exact ⟨v, hgives, .of_plain v hv⟩
  obtain ⟨w, hw, halike⟩ := Run.alike hm h (.term (env' := []) t t rfl hrefs .nil)
  exact halike.eq v (.inl hv) ▸ hw

end Flick.Contract
