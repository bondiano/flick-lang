import Formal.Contract.Scoped
import Formal.Contract.Session

/-!
# A proof by induction over the steps of a machine

`flick spec verify --backend proof` makes two functions of a machine and asks the checker of
contracts about them (`flick-core/src/project/machine_induction`). `firstFn` is the first state, and its `ensure`
clauses are the conditions on a state. `stepFn` takes any state with an input and gives the
decision. It may require the conditions on a state of the state before, and has to ensure them of
the state after, with the conditions on a step.

- `Reached`: the states that the machine comes to, in any number of steps with any inputs.
- `reached_holds`: where both contracts are met, each condition on a state is true of every state
  that is reached.
- `step_holds`: and each condition on a step is true of every accepted input there.

A rejected input leaves the state, so it makes no step. What the prover does not look into, such
as whether two texts are equal, is a parameter more (`free`). A run may have any value there, so
there are more runs here than the program has, and never fewer.
-/

namespace Flick.Contract

/-- The names that the two functions and the conditions use. -/
structure Machine.Names where
  /-- The one state a condition on a state is about. -/
  state : Name
  before : Name
  input : Name
  after : Name
  commands : Name
  decision : Name
  deriving DecidableEq, Repr

structure Machine where
  names : Machine.Names
  state : Ty
  input : Ty
  commands : Ty
  /-- The type of a decision, with its constructors. -/
  decision : Name
  accepted : Name
  rejected : Name
  free : List (Name × Ty)
  first : Term
  step : Term
  deriving Repr

inductive Condition where
  | state (holds : Term)
  | step (holds : Term)
  deriving Repr

namespace Machine

variable (m : Machine)

def takes : Ctor := .data m.decision m.accepted 2
def refuses : Ctor := .data m.decision m.rejected 0

/-- A decision: the state after with the commands, or a refusal. -/
def decl : Decl where
  params := []
  ctors := [(m.accepted, [m.state, m.commands]), (m.rejected, [])]

/-- The condition of a decision. -/
def ensured (c : Condition) : Term :=
  .lam m.names.decision (.case (.var m.names.decision) [
    (.con m.takes [.bind m.names.after, .bind m.names.commands],
      match c with
      | .state t => .bind m.names.state (.var m.names.after) t
      | .step t => t),
    (.con m.refuses [], .bool true)])

def firstFn (cs : List Condition) : Fn where
  params := m.free
  result := m.state
  requires := []
  ensures := cs.filterMap fun
    | .state t => some (.lam m.names.state t)
    | .step _ => none
  body := m.first

def stepFn (cs : List Condition) : Fn where
  params := (m.names.before, m.state) :: (m.names.input, m.input) :: m.free
  result := .data m.decision []
  requires := cs.filterMap fun
    | .state t => some (.bind m.names.state (.var m.names.before) t)
    | .step _ => none
  ensures := cs.map m.ensured
  body := m.step

/-- The names a condition on a step may read. -/
def known : List Name :=
  m.names.before :: m.names.input :: m.names.after :: m.names.commands :: m.free.map (·.1)

/-- The names are as the two functions need them, and a condition reads none that it may not. -/
def fits (cs : List Condition) : Bool :=
  decide (m.names.decision :: m.known).Nodup && decide (m.accepted ≠ m.rejected) &&
  cs.all fun
    | .state t => t.reads [m.names.state]
    | .step t => t.reads m.known

/-- The values of the parameters of a step. -/
def given (v i : Val) (vals : List Val) : ValEnv :=
  bindAll ((m.stepFn []).params.map (·.1)) (v :: i :: vals) []

/-- The machine accepts `i` in the state `v`: it goes on in `v'` and gives the commands `cs`. -/
def Steps (ρ : Rules) (P : Program) (vals : List Val) (v i v' cs : Val) : Prop :=
  HasTy P i m.input ∧ HasTys P vals (m.free.map (·.2)) ∧
    RunWith ρ P (.term ρ.code (m.given v i vals) m.step) (.con m.takes [v', cs])

/-- The states that the machine comes to. -/
inductive Reached (ρ : Rules) (P : Program) : Val → Prop where
  | first {vals : List Val} {v : Val} : HasTys P vals (m.free.map (·.2)) →
      RunWith ρ P (.term ρ.code (bindAll (m.free.map (·.1)) vals []) m.first) v → Reached ρ P v
  | step {vals : List Val} {v i v' cs : Val} : Reached ρ P v → m.Steps ρ P vals v i v' cs →
      Reached ρ P v'

end Machine

mutual
theorem Ty.inst_nil : (t : Ty) → t.inst [] [] = t
  | .rigid _ => by simp [Ty.inst, argOf]
  | .tuple ts => by simp [Ty.inst, Ty.insts_nil ts]
  | .data _ ts => by simp [Ty.inst, Ty.insts_nil ts]
  | .fn a b => by simp [Ty.inst, Ty.inst_nil a, Ty.inst_nil b]
  | .int | .bool | .unit | .refused => by simp [Ty.inst]
theorem Ty.insts_nil : (ts : List Ty) → Ty.insts [] [] ts = ts
  | [] => rfl
  | t :: ts => by simp [Ty.insts, Ty.inst_nil t, Ty.insts_nil ts]
end

theorem lookup_none {α : Type} {x : Name} {as : List (Name × α)} (h : x ∉ as.map (·.1)) :
    as.lookup x = none := by
  cases hx : as.lookup x with
  | none => rfl
  | some a =>
    induction as with
    | nil => simp at hx
    | cons b bs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      have hne : (x == b.1) = false := by simpa using h.1
      simp only [List.lookup, hne] at hx
      exact absurd (ih h.2 hx) (by simp)

theorem zip_names {names : List Name} {vals : List Val} {x : Name} (h : x ∉ names) :
    x ∉ ((names.zip vals).reverse).map (·.1) := by
  simp only [List.map_reverse, List.mem_reverse, List.mem_map, not_exists, not_and]
  rintro ⟨y, v⟩ hy rfl
  exact h (List.of_mem_zip hy).1

namespace Machine

variable {m : Machine} {ρ : Rules} {P : Program} {cs : List Condition}

theorem given_eq (v i : Val) (vals : List Val) : m.given v i vals =
    ((m.free.map (·.1)).zip vals).reverse ++ [(m.names.input, i), (m.names.before, v)] := by
  simp [given, stepFn, bindAll]

structure Apart (m : Machine) : Prop where
  decision : m.names.decision ∉ m.known
  before : m.names.before ∉ m.free.map (·.1)
  input : m.names.input ∉ m.free.map (·.1)
  inputs : m.names.before ≠ m.names.input
  after : m.names.after ≠ m.names.commands
  afters : m.names.after ∉ m.free.map (·.1) ∧ m.names.commands ∉ m.free.map (·.1) ∧
    m.names.before ≠ m.names.after ∧ m.names.before ≠ m.names.commands ∧
    m.names.input ≠ m.names.after ∧ m.names.input ≠ m.names.commands
  ctors : m.accepted ≠ m.rejected

theorem apart (h : m.fits cs) : Apart m := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hc⟩, -⟩ := h
  simp only [known, List.nodup_cons, List.mem_cons, not_or] at hn
  constructor <;> simp_all [known]

theorem reads (h : m.fits cs) : ∀ c ∈ cs, match c with
    | .state t => t.reads [m.names.state]
    | .step t => t.reads m.known := by
  simp only [fits, Bool.and_eq_true, List.all_eq_true] at h
  intro c hc
  have := h.2 c hc
  cases c <;> simpa using this

theorem given_before (h : Apart m) (v i : Val) (vals : List Val) :
    (m.given v i vals).lookup m.names.before = some v := by
  rw [given_eq, lookup_append, lookup_none (zip_names h.before)]
  have hne : (m.names.before == m.names.input) = false := by simpa using h.inputs
  simp [List.lookup, hne]

/-- What a decision to accept says by an `ensure` clause. -/
theorem ensured_sound (hap : Apart m) {c : Condition} {env : ValEnv} {v cmds : Val}
    (h : HoldsOfWith ρ P env (.con m.takes [v, cmds]) (m.ensured c)) :
    let env' := (m.names.commands, cmds) :: (m.names.after, v) ::
      (m.names.decision, .con m.takes [v, cmds]) :: env
    match c with
    | .state t => HoldsWith ρ P ((m.names.state, v) :: env') t
    | .step t => HoldsWith ρ P env' t := by
  obtain ⟨f, hf, happ⟩ := h
  cases hf
  cases happ with
  | beta hr =>
    cases hr with
    | case hs harms =>
      cases hs with
      | var hx =>
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hx
        subst hx
        cases harms with
        | miss hp _ => simp [Pat.run, Pat.runs] at hp
        | hit hp hb =>
          simp only [Pat.run, Pat.runs, ↓reduceIte, Option.some.injEq] at hp
          subst hp
          cases c with
          | step t => simpa [HoldsWith, extend] using hb
          | state t =>
            simp only [extend] at hb
            cases hb with
            | bind hv ht =>
              cases hv with
              | var hx =>
                have hne : (m.names.after == m.names.commands) = false := by simpa using hap.after
                simp [List.lookup, hne] at hx
                subst hx
                simpa [HoldsWith] using ht

/-- What a step has to keep, and what it has to be. -/
theorem step_sound (hstep : MeetsWith ρ P (m.stepFn cs))
    (hdecl : P.decl? m.decision = some m.decl) (hfit : m.fits cs) {vals : List Val}
    {v i v' cmds : Val} (hty : HasTy P v m.state)
    (hv : ∀ t, .state t ∈ cs → ∀ env : ValEnv, env.lookup m.names.state = some v →
      HoldsWith ρ P env t) (hs : m.Steps ρ P vals v i v' cmds) :
    HasTy P v' m.state ∧ HasTy P cmds m.commands ∧
      ∀ c ∈ cs, HoldsOfWith ρ P (m.given v i vals) (.con m.takes [v', cmds]) (m.ensured c) := by
  obtain ⟨hi, hvals, hrun⟩ := hs
  have hap := apart hfit
  obtain ⟨w, hw, hwty, hens⟩ := hstep (v :: i :: vals) (by simp [stepFn, HasTys, hty, hi, hvals]) (by
    intro r hr
    simp only [stepFn, List.mem_filterMap] at hr
    obtain ⟨c, hc, hcr⟩ := hr
    cases c with
    | step t => simp at hcr
    | state t =>
      simp only [Option.some.injEq] at hcr
      subst hcr
      exact .bind (.var (given_before hap v i vals)) (hv t hc _ (by simp)))
  have : w = .con m.takes [v', cmds] := RunWith.det hw hrun
  subst this
  refine ⟨?_, ?_, fun c hc => hens _ (by simp only [stepFn, List.mem_map]; exact ⟨c, hc, rfl⟩)⟩ <;>
  · simp only [stepFn, HasTy] at hwty
    obtain ⟨d, k, ts, hd, hk, hcon, htys⟩ := hwty
    rw [hdecl, Option.some.injEq] at hd
    subst hd
    simp only [decl, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
    simp only [takes, Ctor.data.injEq, true_and] at hcon
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [decl, Ty.insts_nil, HasTys] at htys
      first | exact htys.1 | exact htys.2.1
    · simp at hcon

/-- **Each condition on a state is true of every state that the machine comes to.** -/
theorem reached_holds (hfirst : MeetsWith ρ P (m.firstFn cs)) (hstep : MeetsWith ρ P (m.stepFn cs))
    (hdecl : P.decl? m.decision = some m.decl) (hfit : m.fits cs) {v : Val}
    (h : m.Reached ρ P v) : HasTy P v m.state ∧ ∀ t, .state t ∈ cs →
      ∀ env : ValEnv, env.lookup m.names.state = some v → HoldsWith ρ P env t := by
  have moves : ∀ {t : Term} {env env' : ValEnv} {u : Val}, .state t ∈ cs →
      HoldsWith ρ P ((m.names.state, u) :: env) t → env'.lookup m.names.state = some u →
      HoldsWith ρ P env' t := fun ht hr hl =>
    RunWith.agree hr (reads hfit _ ht) (by intro x hx; simp at hx; simp [hx, hl])
  induction h with
  | first hvals hrun =>
    obtain ⟨w, hw, hwty, hens⟩ := hfirst _ hvals (by simp [firstFn])
    obtain rfl := RunWith.det hw hrun
    refine ⟨hwty, fun t ht env hl => ?_⟩
    obtain ⟨f, hf, happ⟩ := hens (.lam m.names.state t)
      (by simp only [firstFn, List.mem_filterMap]; exact ⟨_, ht, rfl⟩)
    cases hf
    cases happ with
    | beta hr => exact moves ht hr hl
  | step _ hs ih =>
    obtain ⟨hty, -, hens⟩ := step_sound hstep hdecl hfit ih.1 ih.2 hs
    refine ⟨hty, fun t ht env hl => ?_⟩
    exact moves ht (ensured_sound (apart hfit) (hens _ ht)) hl

/-- **Each condition on a step is true of every input that the machine accepts** in a state that it
comes to. -/
theorem step_holds (hfirst : MeetsWith ρ P (m.firstFn cs)) (hstep : MeetsWith ρ P (m.stepFn cs))
    (hdecl : P.decl? m.decision = some m.decl) (hfit : m.fits cs) {vals : List Val}
    {v i v' cmds : Val} (h : m.Reached ρ P v) (hs : m.Steps ρ P vals v i v' cmds) {t : Term}
    (ht : .step t ∈ cs) : HoldsWith ρ P
      ((m.names.commands, cmds) :: (m.names.after, v') :: m.given v i vals) t := by
  obtain ⟨hty, hv⟩ := reached_holds hfirst hstep hdecl hfit h
  obtain ⟨-, -, hens⟩ := step_sound hstep hdecl hfit hty hv hs
  refine RunWith.agree (ensured_sound (apart hfit) (hens _ ht)) (reads hfit _ ht) ?_
  intro x hx
  have hne : (x == m.names.decision) = false := by
    have := (apart hfit).decision
    simp only [beq_eq_false_iff_ne, ne_eq]
    rintro rfl
    exact this hx
  simp only [List.lookup, hne]

end Machine

end Flick.Contract
