import Formal.Bytecode.Sim.Correct
import Formal.Contract.Compute

/-!
# From a contract to the emitted bytecode (`docs/formal/contract-to-bytecode.md`)

A contract speaks of the term that the compiler reads from the source of a function, and the VM
runs bytecode. `contract_reaches_bytecode` joins the two for a function `Bool -> Bool` without
calls, allocation or host requests:

1. `Meets`: the contract holds of the term, by the certificate of the prover (`session_meets`).
2. `agrees`: for both arguments the block of the memory program has the value of the term. Two
   arguments are all there are, so this is no sample.
3. `block_returns`: the memory machine returns the value of the block from every state.
4. `translate_correct`: the bytecode halts with the outcome of the memory program.

The memory machine gives a `binary` operation no value, so neither does `valueOf`: arithmetic and
comparisons of `Int` end at step 1.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

abbrev Locals := List (Local × Val)

/-- The locals after an instruction that only moves and computes `Bool`s. A local that is dropped
may hold any value. -/
def after? : Locals → Instr → Option Locals
  | ls, .dup l =>
    match ls.find? fun p => p.1 == l with
    | some (_, .bool b) => some ((l, .bool b) :: ls)
    | _ => none
  | ls, .drop l =>
    match ls.find? fun p => p.1 == l with
    | some _ => some (Frame.takeLocal.removeFirst l ls)
    | none => none
  | ls, .let_ x (.literal (.bool b)) => some ((x, .bool b) :: ls)
  | ls, .let_ x (.not_ a) =>
    match ls.find? fun p => p.1 == a with
    | some (_, .bool b) => some ((x, .bool !b) :: Frame.takeLocal.removeFirst a ls)
    | _ => none
  | _, _ => none

def afterAll? : Locals → List Instr → Option Locals
  | ls, [] => some ls
  | ls, i :: is => (after? ls i).bind (afterAll? · is)

/-- The `Bool` that a block returns, where it is of this fragment. -/
def valueOf : Block → Locals → Option Bool
  | .mk instrs (.ret l), ls =>
    match afterAll? ls instrs with
    | none => none
    | some ls =>
      match ls.find? fun p => p.1 == l with
      | some (_, .bool b) => if (Frame.takeLocal.removeFirst l ls).isEmpty then some b else none
      | _ => none
  | .mk instrs (.branch c t e), ls =>
    match afterAll? ls instrs with
    | none => none
    | some ls =>
      match ls.find? fun p => p.1 == c with
      | some (_, .bool true) => valueOf t (Frame.takeLocal.removeFirst c ls)
      | some (_, .bool false) => valueOf e (Frame.takeLocal.removeFirst c ls)
      | _ => none

/-- More steps than any run of the block takes. -/
def stepsOf : Block → Nat
  | .mk instrs (.ret _) => instrs.length + 1
  | .mk instrs (.branch _ t e) => instrs.length + 1 + stepsOf t + stepsOf e

variable {p : Program} {oracle : HostOracle}

/-- One step of the running frame, as `Run` counts it. -/
theorem Run.running {s s₁ s₂ : State} {r : RuleName} {n : Nat} (hm : s.mode = .running)
    (hf : s.fuel = n + 1) (hs : stepRunning p { s with fuel := n } = .pure r s₁)
    (hr : Run (stepPure p) oracle s₁ [] s₂) : Run (stepPure p) oracle s [] s₂ := by
  refine .pure (r := r) (s₁ := s₁) (by simp [State.isTerminal, hm]) ?_ hr
  unfold stepPure stepWith
  simp only [hm, hf]
  rw [← hs, ← hm]

/-- A state that runs the block in its only frame, from this instruction on and with these
locals. The heap, the world and everything else may be anything. -/
structure At (s : State) (b : Block) (i : Nat) (ls : Locals) (fuel : Nat) : Prop where
  mode : s.mode = .running
  fuel : fuel ≤ s.fuel
  frame : ∃ f, s.frames = [f] ∧ f.block = b ∧ f.atIdx = i ∧ f.locals = ls ∧ f.dest = .top

theorem after_runs {s : State} {b : Block} {i fuel : Nat} {ls ls' : Locals} {ins : Instr}
    (h : At s b i ls (fuel + 1)) (hi : b.instrs[i]? = some ins) (ha : after? ls ins = some ls') :
    ∃ s', At s' b (i + 1) ls' fuel ∧ ∀ t, Run (stepPure p) oracle s' [] t →
      Run (stepPure p) oracle s [] t := by
  obtain ⟨hm, hfuel, f, hfs, rfl, rfl, rfl, hd⟩ := h
  obtain ⟨n, hn⟩ : ∃ n, s.fuel = n + 1 := ⟨s.fuel - 1, by omega⟩
  unfold after? at ha
  split at ha
  · split at ha <;> simp only [Option.some.injEq, reduceCtorEq] at ha
    next hl =>
    subst ha
    refine ⟨_, ?_, fun t => Run.running (r := .instr_dup) hm hn (by
      simp only [stepRunning, hfs, hi, Frame.getLocal, hl, isReuseTokenVal, Option.map_some]
      rfl)⟩
    exact ⟨hm, by simp [storeTop]; omega, _, rfl, rfl, rfl, rfl, hd⟩
  · split at ha <;> simp only [Option.some.injEq, reduceCtorEq] at ha
    next v hl =>
    subst ha
    refine ⟨_, ?_, fun t => Run.running (r := .instr_drop) hm hn (by
      simp only [stepRunning, hfs, hi, Frame.takeLocal, hl]
      rfl)⟩
    exact ⟨hm, by simp; omega, _, rfl, rfl, rfl, rfl, hd⟩
  · simp only [Option.some.injEq] at ha
    subst ha
    refine ⟨_, ?_, fun t => Run.running (r := .op_literal) hm hn (by
      simp only [stepRunning, hfs, hi, stepOp]
      rfl)⟩
    exact ⟨hm, by simp [storeTop]; omega, _, rfl, rfl, rfl, rfl, hd⟩
  · split at ha <;> simp only [Option.some.injEq, reduceCtorEq] at ha
    next hl =>
    subst ha
    refine ⟨_, ?_, fun t => Run.running (r := .op_not) hm hn (by
      simp only [stepRunning, hfs, hi, stepOp, Frame.takeLocal, hl]
      rfl)⟩
    exact ⟨hm, by simp [storeTop]; omega, _, rfl, rfl, rfl, rfl, hd⟩
  · simp at ha

theorem afterAll_runs {b : Block} {fuel : Nat} : {is : List Instr} → {s : State} → {i : Nat} →
    {ls ls' : Locals} → At s b i ls (is.length + fuel) → b.instrs.drop i = is →
    afterAll? ls is = some ls' →
    ∃ s', At s' b (i + is.length) ls' fuel ∧ ∀ t, Run (stepPure p) oracle s' [] t →
      Run (stepPure p) oracle s [] t
  | [], s, i, ls, ls', h, _, ha => by
    simp only [afterAll?, Option.some.injEq] at ha
    subst ha
    exact ⟨s, by simpa using h, fun _ => id⟩
  | ins :: is, s, i, ls, ls', h, hd, ha => by
    simp only [afterAll?, Option.bind_eq_some_iff] at ha
    obtain ⟨mid, hmid, ha⟩ := ha
    have hi : b.instrs[i]? = some ins := by
      have := congrArg List.head? hd
      simpa [List.head?_drop] using this
    have hd' : b.instrs.drop (i + 1) = is := by
      have := congrArg List.tail hd
      simpa [List.tail_drop] using this
    obtain ⟨s₁, h₁, r₁⟩ := after_runs (p := p) (oracle := oracle)
      (fuel := is.length + fuel) (by simpa [Nat.add_right_comm] using h) hi hmid
    obtain ⟨s₂, h₂, r₂⟩ := afterAll_runs h₁ hd' ha
    refine ⟨s₂, ?_, fun t ht => r₁ t (r₂ t ht)⟩
    have he : i + 1 + is.length = i + (ins :: is).length := by simp; omega
    exact he ▸ h₂

/-- **The memory machine returns the value of a block**, whatever else the state holds. -/
theorem block_returns : {b : Block} → {s : State} → {ls : Locals} → {v : Bool} →
    At s b 0 ls (stepsOf b) → valueOf b ls = some v →
    ∃ t, Run (stepPure p) oracle s [] t ∧ t.mode = .halted (.returned (.bool v))
  | .mk instrs (.ret l), s, ls, v, h, hv => by
    unfold valueOf at hv
    split at hv
    · simp at hv
    next ls' ha =>
    obtain ⟨s₁, ⟨hm, hfuel, f, hfs, hb, hi, hl, hd⟩, r₁⟩ :=
      afterAll_runs (p := p) (oracle := oracle) (fuel := 1) h rfl ha
    split at hv
    · next hfind =>
      split at hv <;> simp only [Option.some.injEq, reduceCtorEq] at hv
      next hempty =>
      subst hv
      obtain ⟨n, hn⟩ : ∃ n, s₁.fuel = n + 1 := ⟨s₁.fuel - 1, by omega⟩
      subst hl
      refine ⟨_, r₁ _ (Run.running (r := .exit_return) hm hn (by
        simp only [stepRunning, hfs, hb, hi, Block.instrs, Block.exit, Frame.takeLocal, hfind,
          isReuseTokenVal, hempty, hd, stepReturn]
        simp
        rfl) (.refl _)), ?_⟩
      simp [State.halt]
    · simp at hv
  | .mk instrs (.branch c t e), s, ls, v, h, hv => by
    unfold valueOf at hv
    split at hv
    · simp at hv
    next ls' ha =>
    have h : At s (.mk instrs (.branch c t e)) 0 ls
        (instrs.length + (1 + stepsOf t + stepsOf e)) := by
      simpa [stepsOf, Nat.add_assoc] using h
    obtain ⟨s₁, ⟨hm, hfuel, f, hfs, hb, hi, hl, hd⟩, r₁⟩ :=
      afterAll_runs (p := p) (oracle := oracle) h rfl ha
    obtain ⟨n, hn⟩ : ∃ n, s₁.fuel = n + 1 := ⟨s₁.fuel - 1, by omega⟩
    subst hl
    split at hv
    · next hfind =>
      obtain ⟨u, hu, hh⟩ := block_returns (b := t) (s := { s₁ with
          fuel := n
          frames := [{ f with
            locals := Frame.takeLocal.removeFirst c f.locals, block := t, atIdx := 0 }] })
        ⟨hm, by simp; omega, _, rfl, rfl, rfl, rfl, hd⟩ hv
      exact ⟨u, r₁ _ (Run.running (r := .exit_branch_true) hm hn (by
        simp [stepRunning, hfs, hb, hi, Block.instrs, Block.exit, Frame.takeLocal, hfind]) hu), hh⟩
    · next hfind =>
      obtain ⟨u, hu, hh⟩ := block_returns (b := e) (s := { s₁ with
          fuel := n
          frames := [{ f with
            locals := Frame.takeLocal.removeFirst c f.locals, block := e, atIdx := 0 }] })
        ⟨hm, by simp; omega, _, rfl, rfl, rfl, rfl, hd⟩ hv
      exact ⟨u, r₁ _ (Run.running (r := .exit_branch_false) hm hn (by
        simp [stepRunning, hfs, hb, hi, Block.instrs, Block.exit, Frame.takeLocal, hfind]) hu), hh⟩
    · simp at hv

/-- A machine that halts without a request to the host does so in every run. -/
theorem Run.one_outcome {step : State → StepAction} {s t t' : State} {tr : List HostEvent}
    (h : Run step oracle s [] t) (ht : t.isTerminal) (h' : Run step oracle s tr t')
    (ht' : t'.isTerminal) : tr = [] ∧ t' = t := by
  generalize he : ([] : List HostEvent) = none at h
  induction h with
  | refl s =>
    cases h' with
    | refl => exact ⟨rfl, rfl⟩
    | pure hnt => exact absurd ht hnt
    | host hnt => exact absurd ht hnt
  | pure hnt hs _ ih =>
    cases h' with
    | refl => exact absurd ht' hnt
    | pure _ hs' hr =>
      rw [hs, StepAction.pure.injEq] at hs'
      exact ih ht (hs'.2 ▸ hr) he
    | host _ hs' => simp [hs] at hs'
  | host => simp at he

/-- This value in place of `unit`. -/
def orElse (v : Val) : Val → Val
  | .unit => v
  | w => w

/-- The locals with this value where they hold `unit`. -/
def fill (v : Val) (ls : Locals) : Locals := ls.map fun p => (p.1, orElse v p.2)

theorem fill_find {v : Val} {l : Local} {ls : Locals} {kw : Local × Val}
    (h : ls.find? (fun p => p.1 == l) = some kw) :
    (fill v ls).find? (fun p => p.1 == l) = some (kw.1, orElse v kw.2) := by
  simp [fill, List.find?_map, Function.comp_def, h]

theorem fill_remove {v : Val} {l : Local} : (ls : Locals) →
    fill v (Frame.takeLocal.removeFirst l ls) = Frame.takeLocal.removeFirst l (fill v ls)
  | [] => rfl
  | (a, x) :: ls => by
    have h := fill_remove (v := v) (l := l) ls
    simp only [fill, Frame.takeLocal.removeFirst, List.map_cons] at h ⊢
    cases hx : a == l <;> simp [h]

theorem after_fill {v : Val} {ls ls' : Locals} {i : Instr} (h : after? ls i = some ls') :
    after? (fill v ls) i = some (fill v ls') := by
  unfold after? at h
  split at h
  · split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next hl =>
    subst h
    simp only [after?, fill_find hl, orElse]
    simp [fill, orElse]
  · split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next hl =>
    subst h
    simp [after?, fill_find hl, fill_remove]
  · simp only [Option.some.injEq] at h
    subst h; simp [after?, fill, orElse]
  · split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next hl =>
    subst h
    simp only [after?, fill_find hl, orElse, ← fill_remove]
    simp [fill, orElse]
  · simp at h

theorem afterAll_fill {v : Val} : {is : List Instr} → {ls ls' : Locals} →
    afterAll? ls is = some ls' → afterAll? (fill v ls) is = some (fill v ls')
  | [], _, _, h => by simpa [afterAll?] using congrArg (fill v) (by simpa [afterAll?] using h)
  | i :: is, ls, ls', h => by
    simp only [afterAll?, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨mid, hm, h⟩ := h
    exact ⟨_, after_fill hm, afterAll_fill h⟩

/-- A block that has a value where a local holds `unit` has it for any other value there: it
reads no such local. -/
theorem value_fill {v : Val} : {b : Block} → {ls : Locals} → {r : Bool} →
    valueOf b ls = some r → valueOf b (fill v ls) = some r
  | .mk instrs (.ret l), ls, r, h => by
    unfold valueOf at h ⊢
    split at h
    · simp at h
    next ls' ha =>
    rw [afterAll_fill ha]
    split at h
    · next hl =>
      simp only [fill_find hl, orElse, ← fill_remove]
      simpa [fill] using h
    · simp at h
  | .mk instrs (.branch c t e), ls, r, h => by
    unfold valueOf at h ⊢
    split at h
    · simp at h
    next ls' ha =>
    rw [afterAll_fill ha]
    split at h
    · next hl =>
      simp only [fill_find hl, orElse, ← fill_remove]
      exact value_fill h
    · next hl =>
      simp only [fill_find hl, orElse, ← fill_remove]
      exact value_fill h
    · simp at h

/-- The `Bool` that function `code` returns for this argument, where its body is of the
fragment. Its first parameter is its closure, which the fragment cannot read. -/
def returned (p : Program) (code : CodeId) (arg : Bool) : Option Bool :=
  match p.getFunction code with
  | some ⟨[self, x], body⟩ => valueOf body [(self, .unit), (x, .bool arg)]
  | _ => none

/-- A bound on the steps of a call of `code`. -/
def callSteps (p : Program) (code : CodeId) : Nat :=
  match p.getFunction code with
  | some fn => stepsOf fn.body
  | none => 0

/-- A call from any state returns that `Bool`, and every run that halts does. -/
theorem call_returns {code : CodeId} {arg v : Bool} (h : returned p code arg = some v)
    (self : Val) (s : State) (hfuel : callSteps p code ≤ s.fuel) :
    ∃ m, start p s code [self, .bool arg] = some m ∧
      ∃ t, Run (stepPure p) oracle m [] t ∧ t.mode = .halted (.returned (.bool v)) := by
  unfold returned at h
  split at h
  · next a x body hf =>
    have hv := value_fill (v := self) h
    simp only [callSteps, hf] at hfuel
    refine ⟨_, by simp [start, pushCallFrame, hf]; rfl, ?_⟩
    refine block_returns (b := body) ⟨rfl, hfuel, _, rfl, rfl, rfl, ?_, rfl⟩ hv
    simp [fill, orElse, Program.enterFrame]
  · simp at h

/-- The same of the emitted bytecode, by the correctness of the translation. -/
theorem bytecode_returns {bp : BProgram} (ht : translate p = .ok bp) {code : CodeId}
    {arg v : Bool} (h : returned p code arg = some v) (self : Val) (s : State)
    (hfuel : callSteps p code ≤ s.fuel) :
    ∃ b, start bp.shell s code [self, .bool arg] = some b ∧
      (∃ t, Run (stepByte bp) oracle b [] t ∧ t.mode = .halted (.returned (.bool v))) ∧
      ∀ tr t o, Run (stepByte bp) oracle b tr t → t.mode = .halted o →
        tr = [] ∧ o = .returned (.bool v) := by
  obtain ⟨m, hm, hrun⟩ := call_returns (oracle := oracle) h self s hfuel
  obtain ⟨b, hb, hall⟩ := translate_correct ht hm
  obtain ⟨t, hr, hh⟩ := (hall oracle [] _).mp hrun
  refine ⟨b, hb, ⟨t, hr, hh⟩, fun tr t' o hr' ho => ?_⟩
  obtain ⟨rfl, rfl⟩ := Run.one_outcome hr ⟨_, hh⟩ hr' ⟨_, ho⟩
  rw [hh, Mode.halted.injEq] at ho
  exact ⟨rfl, ho.symm⟩

/-- `value` with a `Bool` in it. -/
def boolean : Option Contract.Val → Option Bool
  | some (.bool b) => some b
  | _ => none

/-- Code `code` of the program returns for both arguments what the body of `g` computes. -/
def agrees (P : Contract.Program) (g : Contract.Fn) (steps : Nat) (p : Program)
    (code : CodeId) : Bool :=
  match g.params with
  | [(x, .bool)] => [false, true].all fun arg =>
    match boolean (Contract.compute P steps (.term .wraps [(x, .bool arg)] g.body)),
        returned p code arg with
    | some v, some w => v == w
    | _, _ => false
  | _ => false

/-- **What a contract promises is true of the bytecode.** The function is `Bool -> Bool` and
meets its contract, the memory program agrees with its body, and the bytecode is the translation
of that program. Then a call from any state with enough fuel, for an argument that each
`require` admits, asks nothing of the host and halts with a `Bool` that satisfies each `ensure`,
and no run halts in another way. -/
theorem contract_reaches_bytecode {P : Contract.Program} {g : Contract.Fn} {steps : Nat}
    {bp : BProgram} {code : CodeId} (hm : Contract.Meets P g)
    (ha : agrees P g steps p code = true) (ht : translate p = .ok bp) (arg : Bool)
    (hr : ∀ r ∈ g.requires, Contract.Holds P
      (Contract.bindAll (g.params.map (·.1)) [.bool arg] []) r)
    (self : Val) (s : State) (hfuel : callSteps p code ≤ s.fuel) :
    ∃ v b, (∀ e ∈ g.ensures, Contract.HoldsOf P
        (Contract.bindAll (g.params.map (·.1)) [.bool arg] []) (.bool v) e) ∧
      start bp.shell s code [self, .bool arg] = some b ∧
      (∃ t, Run (stepByte bp) oracle b [] t ∧ t.mode = .halted (.returned (.bool v))) ∧
      ∀ tr t o, Run (stepByte bp) oracle b tr t → t.mode = .halted o →
        tr = [] ∧ o = .returned (.bool v) := by
  unfold agrees at ha
  split at ha
  · next x hx =>
    obtain ⟨w, hw, -, he⟩ := hm [.bool arg] (by simp [hx, Contract.HasTys, Contract.HasTy]) hr
    have hb := List.all_eq_true.mp ha arg (by cases arg <;> simp)
    split at hb
    · next v v' hv hv' =>
      obtain rfl : v = v' := by simpa using hb
      have hc : Contract.compute P steps (.term .wraps [(x, .bool arg)] g.body) =
          some (.bool v) := by
        unfold boolean at hv
        split at hv <;> simp_all
      simp only [hx] at hw
      obtain rfl := hw.det (Contract.compute_sound hc)
      obtain ⟨b, hb, hrun⟩ := bytecode_returns (oracle := oracle) ht hv' self s hfuel
      exact ⟨v, b, he, hb, hrun⟩
    · simp at hb
  · simp at ha

/-- Whether the bytecode of a function branches on a `Bool`. -/
def branches (bp : BProgram) (code : CodeId) : Bool :=
  (bp.functions.lookup code).any fun f => f.code.any fun
    | .branch .. => true
    | _ => false

end Flick.Bytecode
