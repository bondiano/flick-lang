import Formal.Contract.Sound

/-!
# The contracts of a project

`flick-core/src/ir/lower/contracts.rs` checks the functions of a project one after another. A
function may use the contract of another only once that is checked, and never its own: `session`
refuses both with the function that has no checked contract yet (`FLICK-T082`).

- `session_sound`: each function with the answer `ok` meets its contract. The order is no
  assumption of the theorem. Rust takes the order of the calls; in another order the checker
  refuses more and is as sound.
- `no_own_contract`: a call of a function whose contract is not checked is refused, so neither a
  recursive function nor a circle of functions proves a contract from itself.
-/

namespace Flick.Contract

open Paths

/-- What the checker reads of a project, once the functions `verified` have met their contracts. -/
def Program.known (P : Program) (maxIndex : Nat) (verified : List Name) : Known where
  maxIndex := maxIndex
  data := P.decl?
  defs := P.def?
  contracted f := (P.fn? f).isSome
  spec f := if f ∈ verified then (P.fn? f).map (·.toSpec) else none

/-- The answer for each certificate, in the order of the list. -/
def session (P : Program) (maxIndex fuel : Nat) :
    List Name → List (Name × Cert) → List (Name × Except Failure Coverage)
  | _, [] => []
  | verified, (f, cert) :: rest =>
    match P.fn? f with
    | none => (f, .error (.refused (.undefined (.value f)))) :: session P maxIndex fuel verified rest
    | some g =>
      match checkFn (P.known maxIndex verified) fuel g cert with
      | .ok c => (f, .ok c) :: session P maxIndex fuel (f :: verified) rest
      | .error e => (f, .error e) :: session P maxIndex fuel verified rest

theorem ok_of_isOk {ε α : Type} : {x : Except ε α} → x.isOk = true → ∃ a, x = .ok a
  | .ok a, _ => ⟨a, rfl⟩

variable {ρ : Rules} {P : Program} {maxIndex fuel : Nat}

theorem known_of {verified : List Name} (hρ : ρ.Sound)
    (h : ∀ f ∈ verified, ∀ g, P.fn? f = some g → MeetsWith ρ P g) :
    (P.known maxIndex verified).Of ρ P where
  rules := hρ
  data _ := rfl
  defs _ := rfl
  contracted f hf := by simpa [Program.known] using hf
  spec f s hs := by
    simp only [Program.known] at hs
    split at hs
    · next hmem =>
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ⟨g, hg, rfl, h f hmem g hg⟩
    · simp at hs

/-- An accepted contract was checked when the contracts it uses were met. -/
theorem session_checked (hρ : ρ.Sound) {f : Name} {c : Coverage} :
    {certs : List (Name × Cert)} → {verified : List Name} →
    (∀ f ∈ verified, ∀ g, P.fn? f = some g → MeetsWith ρ P g) →
    (f, .ok c) ∈ session P maxIndex fuel verified certs →
    ∃ K : Known, K.Of ρ P ∧ ∃ g cert, P.fn? f = some g ∧ checkFn K fuel g cert = .ok c
  | [], _, _, hf => by simp [session] at hf
  | (f', cert) :: rest, verified, h, hf => by
    unfold session at hf
    split at hf
    · simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at hf
      exact session_checked hρ h hf
    · next g hg =>
      split at hf
      · next c' hok =>
        rcases List.mem_cons.mp hf with heq | hf
        · simp only [Prod.mk.injEq, Except.ok.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨_, known_of hρ h, g, cert, hg, hok⟩
        · refine session_checked hρ (fun f'' hf'' g'' hg'' => ?_) hf
          rcases List.mem_cons.mp hf'' with rfl | hf''
          · rw [hg, Option.some.injEq] at hg''
            exact hg'' ▸ checkFn_sound (known_of hρ h) hok
          · exact h f'' hf'' g'' hg''
      · simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at hf
        exact session_checked hρ h hf

/-- What the answer `ok` says: the contract is met, and a vacuous one by no arguments at all. -/
def Shown (P : Program) (f : Name) (c : Coverage) : Prop :=
  ∃ g, P.fn? f = some g ∧ Meets P g ∧ (c = .vacuous → ∀ vals, HasTys P vals (g.params.map (·.2)) →
    ¬ ∀ r ∈ g.requires, Holds P (bindAll (g.params.map (·.1)) vals []) r)

/-- **An accepted contract holds**: for each function that `session` answers `ok`, every call
with arguments of the parameters' types that satisfy its `require` clauses has a result of the
result's type, computed in wrapping arithmetic, that satisfies its `ensure` clauses. Where the
answer is `vacuous` there are no such arguments. -/
theorem session_sound {f : Name} {c : Coverage} {certs : List (Name × Cert)}
    (h : (f, .ok c) ∈ session P maxIndex fuel [] certs) : Shown P f c := by
  obtain ⟨K, hK, g, cert, hg, hok⟩ := session_checked Rules.program_sound (by simp) h
  exact ⟨g, hg, checkFn_sound hK hok, fun hc _ hv => vacuous_sound hK (hc ▸ hok) hv⟩

/-- `session_sound` of one function of a list of answers. -/
theorem session_meets {f : Name} {g : Fn} {c : Coverage} {certs : List (Name × Cert)}
    {answers : List (Name × Except Failure Coverage)}
    (h : session P maxIndex fuel [] certs = answers) (hf : (f, .ok c) ∈ answers)
    (hg : P.fn? f = some g) : Meets P g := by
  obtain ⟨g', hg', hm, -⟩ := session_sound (h ▸ hf)
  rw [hg, Option.some.injEq] at hg'
  exact hg' ▸ hm

/-- No certificate proves a contract that is false. -/
theorem session_never {f : Name} {g : Fn} {c : Coverage} {certs : List (Name × Cert)}
    (h : ¬ Meets P g) (hg : P.fn? f = some g) : (f, .ok c) ∉ session P maxIndex fuel [] certs :=
  fun hf => h (session_meets rfl hf hg)

/-- A function whose contract is not checked yet is known to have one, and is not known by it. -/
theorem no_own_contract {verified : List Name} {f : Name} {g : Fn} {ev : Eval} {m : Mode}
    {st : State} {cert : Cert} (hg : P.fn? f = some g) (hf : f ∉ verified) :
    unfold (P.known maxIndex verified) ev fuel (.value f) m st cert =
      Paths.refuse (.unverified f) := by
  simp [unfold, Program.known, hg, hf]

end Flick.Contract
