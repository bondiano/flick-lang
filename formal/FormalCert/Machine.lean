import FormalCert.Gen.Machine

/-!
# What the proof of a machine says

`Gen/Machine.lean` has an upload with a budget, its conditions and the certificates of both
questions about them. Here the answer is read as a law of numbers:

- `budget`: in every state that the upload comes to, at most 1000 bytes are used, and those used
  and those left are 1000 together.
- `stays_done`: an input that is accepted in a last state leaves the upload in one.
- `takes_600`: an upload does come to a state where 600 bytes are used.
-/

namespace Flick.Contract.Gen.Machine

open Flick.Contract.Machine

/-- The number of a name in the replay, which changes when the file is written again. -/
def number (name : String) : Name := names.idxOf name

/-- A value of the data type `d`. -/
def value (d c : String) (args : List Val) : Val :=
  .con (.data (number d) (number c) args.length) args

/-- A state of the upload. Its fields are in the order of their names. -/
def state (phase : String) (left used : Int) : Val :=
  value "App.Upload.State" "State$Make"
    [value "App.Upload.Phase" phase [], .con (.tuple 2) [.int left, .int used]]

/-- A value of a data type is made by one of its constructors, of values of the types there. -/
theorem made {v : Val} {d : Name} {decl : Decl} (hd : program.decl? d = some decl)
    (h : HasTy program v (.data d [])) : ∃ k ts vs, (k, ts) ∈ decl.ctors ∧
      v = .con (.data d k ts.length) vs ∧ HasTys program vs (Ty.insts decl.params [] ts) := by
  cases v <;> simp only [HasTy] at h
  next c vs =>
  obtain ⟨decl', k, ts, hd', hk, rfl, htys⟩ := h
  rw [hd, Option.some.injEq] at hd'
  subst hd'
  exact ⟨k, ts, vs, hk, rfl, htys⟩

theorem state_shape {v : Val} (h : HasTy program v upload.state) :
    ∃ phase left used, phase ∈ ["Open", "Done"] ∧ v = state phase left used := by
  obtain ⟨k, ts, vs, hk, rfl, htys⟩ := made rfl h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
  obtain ⟨rfl, rfl⟩ := hk
  match vs, htys with
  | [p, .con _ [.int left, .int used]], ⟨hp, ⟨hc, _⟩, _⟩ =>
    subst hc
    obtain ⟨k, ts, vs, hk, rfl, htys⟩ := made rfl hp
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases vs <;> simp only [Ty.insts, HasTys] at htys
    · exact ⟨"Open", left, used, by simp, rfl⟩
    · exact ⟨"Done", left, used, by simp, rfl⟩

/-- A condition is as it computes. -/
theorem computed {env : ValEnv} {t : Term} {b : Bool} (h : Holds program env t)
    (hb : compute program fuel (.term .exact env t) = some (.bool b)) : b = true := by
  simpa using RunWith.det (compute_sound hb) h

theorem both {env : ValEnv} {s t : Term} (h : Holds program env (.and s t)) :
    Holds program env s ∧ Holds program env t := by
  cases h with
  | and h =>
    cases h with
    | ite hs ht =>
      rename_i b
      cases b
      · cases ht
      · exact ⟨hs, ht⟩

/-- **In every run the budget is kept**, and no byte is lost. -/
theorem budget {v : Val} (h : upload.Reached .program program v) :
    ∃ phase left used, v = state phase left used ∧
      used ≤ 1000 ∧ used + left = 1000 ∧ 0 ≤ used ∧ 0 ≤ left := by
  obtain ⟨hty, holds⟩ := reached_holds first_meets step_meets rfl fits h
  obtain ⟨phase, left, used, -, rfl⟩ := state_shape hty
  have says := fun t ht => holds t ht [(upload.names.state, state phase left used)] (by simp)
  have within := computed (says _ (.head _)) (b := decide (used ≤ 1000)) rfl
  have counted := computed (says _ (.tail _ (.head _))) (b := decide (used + left = 1000)) rfl
  obtain ⟨hu, hl⟩ := both (says _ (.tail _ (.tail _ (.head _))))
  have hu := computed hu (b := decide (used ≥ 0)) rfl
  have hl := computed hl (b := decide (left ≥ 0)) rfl
  simp only [decide_eq_true_eq] at within counted hu hl
  exact ⟨phase, left, used, rfl, within, counted, hu, hl⟩

/-- **An upload that is done stays so**, whatever it accepts. -/
theorem stays_done {vals : List Val} {left used : Int} {i v cs : Val}
    (h : upload.Reached .program program (state "Done" left used))
    (hs : upload.Steps .program program vals (state "Done" left used) i v cs) :
    ∃ left used, v = state "Done" left used := by
  obtain ⟨hty, holds⟩ := reached_holds first_meets step_meets rfl fits h
  obtain ⟨hv, hcs, -⟩ := Machine.step_sound step_meets rfl fits hty holds hs
  obtain ⟨phase, left', used', hphase, rfl⟩ := state_shape hv
  have says := step_holds first_meets step_meets rfl fits h hs
    (t := _) (.tail _ (.tail _ (.tail _ (.head _))))
  obtain ⟨k, ts, vs, hk, rfl, htys⟩ := made rfl hcs
  have : phase = "Done" := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hphase
    rcases hphase with rfl | rfl
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
      have hvals : vals = [] := by
        obtain ⟨-, hvals, -⟩ := hs
        cases vals <;> simp_all [upload, HasTys]
      subst hvals
      -- a name is looked for in a list of texts, which `rfl` alone does not do
      simp only [state, value, number, names, List.length] at says
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases vs with _ | ⟨_, _ | _⟩ <;>
        simp only [Ty.insts, HasTys] at htys <;>
        exact absurd (computed says (b := false) rfl) (by simp)
    · rfl
  subst this
  exact ⟨left', used', rfl⟩

/-- An input of the upload. -/
def event (name : String) (args : List Val) : Val :=
  value "Machine.Spec.Input" "Event" [value "App.Upload.Event" name args]

theorem takes_600 : upload.Reached .program program (state "Open" 400 600) := by
  have start : upload.Reached .program program (state "Open" 1000 0) :=
    .first (vals := []) trivial (compute_sound (fuel := fuel) rfl)
  refine .step (vals := []) (i := event "Append" [.con (.tuple 1) [.int 600]]) start
    ⟨?_, trivial, compute_sound (fuel := fuel) rfl⟩
  exact typed_sound _ _ (by decide +kernel)

end Flick.Contract.Gen.Machine
