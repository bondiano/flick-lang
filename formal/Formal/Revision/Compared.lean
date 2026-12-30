import Formal.Revision.Guarantee
import Formal.Revision.SameContract

/-!
# What a comparison shows of a function

`compared` goes from the answers of the checker to what they mean, with no obligation of the pair
left to assume. The contract of the function is accepted in each revision, and **domain**,
**guarantee** and **body** are each shown by an accepted statement. The first two may also hold
because the clauses are the same, or because there is none to show.
-/

namespace Flick.Contract

open Flick.FixedWidth Flick.Refine Flick.Omega

/-- A certificate of the statement is accepted. No contract is known to it. -/
def Accepts (S : Program) (s : Fn) : Prop :=
  ∃ maxIndex fuel cert c, checkFn (S.known maxIndex []) fuel s cert = .ok c

/-- One is accepted with the definitions of `P` in place, with the data types that the clauses
`assumed` bring, and with the contracts of the functions of `P` that were accepted before. -/
def AcceptsIn (P : Program) (assumed : List Claim) (s : Fn) : Prop :=
  ∃ maxIndex fuel certs verified cert c,
    (∀ f ∈ verified, ∃ c, (f, .ok c) ∈ session P maxIndex fuel [] certs) ∧
    checkFn ((P.assuming assumed).known maxIndex verified) fuel s cert = .ok c

/-- **own**: the function is accepted in its own revision. If it has no contract there, it is a
definition of the program, and `R.fn` has no clauses. -/
def Revised.Kept (R : Revised) : Prop := AcceptsIn R.program [] R.fn

/-- The clauses of both contracts are the same, and so is all that they reach. -/
def SameClausesOf (old new : Revised) : Prop :=
  ∃ S T, Unchanged old.program new.program S T ∧
    SameContract S T old.fn.toSpec new.fn.toSpec

variable {old new : Revised}

theorem Accepts.meets {S : Program} {s : Fn} : Accepts S s → Meets S s
  | ⟨_, _, _, _, h⟩ => checkFn_sound (known_of Rules.program_sound (by simp)) h

theorem AcceptsIn.admitted {R : Revised} {assumed : List Claim} {s : Fn} (h : R.Apart assumed) :
    AcceptsIn R.program assumed s → Admitted (R.program.assuming assumed) s.toSpec
  | ⟨_, _, _, _, _, _, hver, hok⟩ =>
    checkFn_admitted (known_withData h.widens Rules.strict_sound hver) hok

theorem Revised.Kept.own {R : Revised} : R.Kept → Own .exact R.program R.fn
  | ⟨_, _, _, _, _, _, hver, h⟩ => own_exact.mpr
    (checkFn_sound (known_of_session Rules.program_sound hver) (R.program.assuming_nil ▸ h))

theorem Revised.Kept.admitted {R : Revised} : R.Kept → Admitted R.program R.fn.toSpec
  | ⟨_, _, _, _, _, _, hver, h⟩ =>
    checkFn_admitted (known_of_session Rules.strict_sound hver) (R.program.assuming_nil ▸ h)

/-- What a session accepts is kept. -/
theorem Revised.kept_of_session {R : Revised} {maxIndex fuel : Nat} {f : Name} {c : Coverage}
    {certs : List (Name × Cert)} (h : (f, .ok c) ∈ session R.program maxIndex fuel [] certs)
    (hf : R.program.fn? f = some R.fn) : R.Kept := by
  obtain ⟨verified, g, cert, hg, hok, hver⟩ := session_known h
  obtain rfl := Option.some.inj (hf.symm.trans hg)
  exact ⟨maxIndex, fuel, certs, verified, cert, c,
    fun f hf => (hver f hf).resolve_left List.not_mem_nil, R.program.assuming_nil.symm ▸ hok⟩

/-- The ways to show **domain**. -/
inductive DomainShown (old new : Revised) : Prop
  | same : SameClausesOf old new → DomainShown old new
  | nothing : new.fn.requires = [] → DomainShown old new
  | accepted {S : Program} {s : Fn} : domainStatement old new = some (S, s) → Accepts S s →
      DomainShown old new

/-- The ways to show **guarantee**. A statement comes with what the checker shows of the clauses in
it, for any result. -/
inductive GuaranteeShown (old new : Revised) : Prop
  | same : SameClausesOf old new → GuaranteeShown old new
  | nothing : old.fn.ensures = [] → GuaranteeShown old new
  | accepted {r : Name} {S : Program} {s : Fn} : old.Free r → new.Free r →
      AcceptsIn new.program old.needs (new.givesUnder r old.needs) →
      AcceptsIn old.program (old.needs ++ new.gives r)
        (old.givesUnder r (old.needs ++ new.gives r)) →
      guaranteeStatement r old new = some (S, s) → Accepts S s → GuaranteeShown old new

/-- An accepted statement of **body**. -/
def BodyAccepted (old new : Revised) : Prop :=
  ∃ n S s, statement n old new = some (S, s) ∧ Accepts S s

/-- **domain is shown**, for clauses over the integers. -/
theorem DomainShown.domain (hT : Comparable old new) (hold : old.Kept) (hnew : new.Kept) :
    DomainShown old new →
      Domain .exact old.program new.program old.fn.toSpec new.fn.toSpec
  | .same ⟨_, _, h, hc⟩ => domain_of_same h hc hold.admitted hnew.admitted
  | .nothing h => fun _ hv => (allows_free h).mpr
      (HasTys.same hT.sameTypes _ _ hT.params (fun _ h => (Reached.named h).param) hv.1)
  | .accepted hst hs => domain_of_statement hT hold.admitted hnew.admitted hst hs.meets

/-- **guarantee is shown**, for clauses over the integers and values without functions. Only the
first way asks that of the values: a clause of the same code may call a function that it is given,
and the code of that one is of its own revision. -/
theorem GuaranteeShown.promises (hT : Comparable old new) (hsep : Separate old new)
    (hold : old.Kept) (h : GuaranteeShown old new) {vals : List Val} {v : Val}
    (hplain : SameClausesOf old new → Val.plainAll vals ∧ v.plain)
    (hallows : Allows .exact old.program old.fn.toSpec vals)
    (hv : HasTy old.program v old.fn.result)
    (hp : Promises .exact new.program new.fn.toSpec vals v) :
    Promises .exact old.program old.fn.toSpec vals v := by
  cases h with
  | same hs =>
    obtain ⟨hvals, hv'⟩ := hplain hs
    obtain ⟨_, _, h, hc⟩ := hs
    exact (h.promises hc hvals hv' hallows.1).mpr hp
  | nothing h => exact promises_free h
  | accepted hr hr' hadm' hadm hst hs =>
    exact guarantee_of_statement hT hsep hr hr' hold.admitted (hadm'.admitted (hsep.apart_new hT))
      (hadm.admitted (hsep.apart_old hT)) hst hs.meets vals v hallows hv hp

/-- **body is shown**, once **domain** is. -/
theorem BodyAccepted.sameBody (hT : Comparable old new) (hold : old.Kept)
    (hnew : new.Kept)
    (hdomain : Domain .exact old.program new.program old.fn.toSpec new.fn.toSpec) :
    BodyAccepted old new → SameBody .exact old.program new.program old.fn new.fn
  | ⟨_, _, _, hst, hs⟩ =>
    sameBody_of_statement hT hst hs.meets hold.admitted hold.own fun vals h =>
      let ⟨v, hv, hty, _⟩ := hnew.own vals (hdomain vals h)
      ⟨v, hv, hty⟩

/-- **What a comparison shows.** The checker accepts all that the comparison of a pair asks it. Then
at all arguments that the old contract allows, the new one allows them, both bodies have one and
the same value, and it has what both contracts promise. And of every value that has what the new
contract promises, the old one promises no more. A clause is read over the integers. -/
theorem compared (hT : Comparable old new) (hsep : Separate old new) (hold : old.Kept)
    (hnew : new.Kept)
    (hdomain : DomainShown old new) (hguarantee : GuaranteeShown old new)
    (hbody : BodyAccepted old new) {vals : List Val}
    (h : Allows .exact old.program old.fn.toSpec vals) :
    Allows .exact new.program new.fn.toSpec vals ∧
    (∃ v, Yields old.program old.fn vals v ∧ Yields new.program new.fn vals v ∧
      HasTy old.program v old.fn.result ∧ Promises .exact old.program old.fn.toSpec vals v ∧
      Promises .exact new.program new.fn.toSpec vals v) ∧
    ∀ v, (SameClausesOf old new → Val.plainAll vals ∧ v.plain) →
      HasTy old.program v old.fn.result → Promises .exact new.program new.fn.toSpec vals v →
      Promises .exact old.program old.fn.toSpec vals v :=
  have hd := hdomain.domain hT hold hnew
  ⟨hd vals h, preserved hold.own hnew.own hd (hbody.sameBody hT hold hnew hd) h,
    fun _ hplain => hguarantee.promises hT hsep hold hplain h⟩

/-- **What it shows without body.** Whatever the new body returns, it keeps the old promise. So a
caller that relies on the old contract alone stays right, though the value may be another one. -/
theorem compared_contracts (hT : Comparable old new) (hsep : Separate old new) (hold : old.Kept)
    (hnew : new.Kept)
    (hdomain : DomainShown old new) (hguarantee : GuaranteeShown old new) {vals : List Val}
    (h : Allows .exact old.program old.fn.toSpec vals) :
    ∃ v, Yields new.program new.fn vals v ∧ HasTy old.program v old.fn.result ∧
      ((SameClausesOf old new → Val.plainAll vals ∧ v.plain) →
        Promises .exact old.program old.fn.toSpec vals v) := by
  obtain ⟨v, hv, hty, hp⟩ := hnew.own vals (hdomain.domain hT hold hnew vals h)
  have hty : HasTy old.program v old.fn.result :=
    HasTy.same hT.sameTypes.symm v _ hT.result.symm (fun d hd => .named (by
      rw [← Ty.datas_erase, ← hT.result, Ty.datas_erase] at hd
      simp only [Revised.types, Ty.datasAll, List.mem_append]; exact .inl hd)) hty
  exact ⟨v, hv, hty, fun hplain => hguarantee.promises hT hsep hold hplain h hty hp⟩

end Flick.Contract
