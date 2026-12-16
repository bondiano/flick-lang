prelude
import Init.Omega
import Anneal.MirSymExec
import Anneal.MirWp.Scalars
import Anneal.MirWp.Execution
import Anneal.InitLemmas

/-! Running a body step by step where symbolic runs stop: at a branch on a
condition the path decides, at an `assert`, and at `/` or `%`. -/

namespace Proof.Step

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirTotal Anneal.MirSymExec
open Anneal.Framework.StepWp

/-- `s` with slot `i` replaced. -/
def setSlot (s : SymState) (i : Nat) (v : SymSlot) : SymState := { s with slots := s.slots.set i v }

/-- The state a symbolic run reached, or `d` if it did not. -/
def stepOf (r : SymRes) (d : SymState) : SymState := match r with | .step s => s | _ => d

/-- A boolean the path has decided. -/
def lit (b : Bool) : SymSlot := .immediate (some (.conc (.bool b)))

theorem map_set {α β : Type} (f : α → β) :
    ∀ (l : List α) (i : Nat) (v : α), (l.set i v).map f = (l.map f).set i (f v)
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | a :: l, i + 1, v => by
    show f a :: (l.set i v).map f = f a :: (l.map f).set i (f v)
    rw [map_set f l i v]

theorem set_self {α : Type} : ∀ (l : List α) (i : Nat) (v : α), l[i]? = some v → l.set i v = l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; rfl
  | a :: l, i + 1, v, h => by
    show a :: l.set i v = a :: l
    rw [set_self l i v h]

theorem getElem?_map' {α β : Type} (f : α → β) :
    ∀ (l : List α) (i : Nat), (l.map f)[i]? = l[i]?.map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => getElem?_map' f l i

/-- Replacing a slot by one with the same value under `env` keeps the state. -/
theorem toState_setSlot {env : SymEnv} {s : SymState} {i : Nat} {old new : SymSlot}
    (h : s.slots[i]? = some old) (he : new.eval env = old.eval env) :
    (setSlot s i new).toState env = s.toState env := by
  unfold setSlot SymState.toState
  dsimp only
  rw [map_set, he]
  have : (s.slots.map (SymSlot.eval env))[i]? = some (old.eval env) := by
    rw [getElem?_map', h]; rfl
  rw [set_self _ _ _ this]

/-- One concrete step in front of a run. -/
theorem runsFrom_step {body : Body} {n : Nat} {s s' : State} {out : Val}
    (h : evalStep (bodyProg body) 0 s = .step s') (hRest : RunsFrom body n s' out) :
    RunsFrom body (n + 1) s out := by
  dsimp only [RunsFrom, execState, execOutcomeState, execStepOutcome] at hRest ⊢
  rw [execStepPred_succ_iff, h]
  exact hRest

/-- A run from the entry state: the call returns `out` and never faults. -/
theorem behavior_of_runs {p : Program} {defId : DefId} {body : Body} {fuel : Nat}
    {args : List Val} {out : Val}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmitted p body = true) (hArgs : ValidEntryArgs body args)
    (hNoCall : bodyHasAnyCall body = false) (hRuns : Runs body fuel args out) :
    SatisfiesPost (entryProgForBody p defId) { args := args }
        (fun o => o = .returned ⟨out, ⟨[]⟩⟩) ∧
      ¬ Diverges (entryProgForBody p defId) { args := args } := by
  have hExec : execProg (entryProgForBody p defId) fuel { args := args }
      (fun o => o = .returned ⟨out, ⟨[]⟩⟩) := by
    unfold execProg
    rw [initState_entryProgForBody hBody hAdm hArgs]
    exact execOutcomeState_entryProg_of_noFault hBody (isSingleFrame0_mkState 0 0 _) hRuns hNoCall
  have hAll := spec_and_behavior_of_wp_eq (wpProg_of_execProg hExec)
  exact ⟨hAll.2.2.2 _ rfl, hAll.2.2.1⟩

/-- A body that runs to a return on every valid argument list is safe. -/
theorem verified_of_runs {p : Program} {defId : DefId} {body : Body}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmitted p body = true) (hNoCall : bodyHasAnyCall body = false)
    (hRuns : ∀ args, ValidEntryArgs body args → ∃ fuel out, Runs body fuel args out) :
    BodyVerified p defId body (fun _ => True) :=
  bodyVerified_of_safe hBody hAdm (fun args valid _ =>
    let ⟨_, _, h⟩ := hRuns args valid
    (run_initial_success h).1) hNoCall

/-! ## Assignments the symbolic runs cannot evaluate -/

/-- Step an assignment given what its right-hand side and the write produce. -/
theorem step_assign {body : Body} {s : State} {frame : FrameState} {bb : BasicBlock}
    {dst : Place} {rv : Rvalue} {ty : MirTy} {val : Val} {locals₁ locals₂ : List LocalSlot}
    {mem₁ mem₂ : MemoryState}
    (hfr : s.frames = [frame]) (hsys : frame.sysrootOp? = none) (hdef : frame.defId = 0)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx = some bb)
    (hst : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx = some (.assign dst rv))
    (hproj : dst.projection.isEmpty = true)
    (hty : Trusted.MirSemantics.getElem? body.locals dst.localId = some ty)
    (hrv : evalRvalue body.locals frame.locals s.mem ty rv = .ok (val, locals₁, mem₁))
    (hw : writePlace locals₁ mem₁ dst.localId ty val = .ok (locals₂, mem₂)) :
    evalStep (bodyProg body) 0 s =
      .step ⟨[{ frame with stmtIdx := frame.stmtIdx + 1, locals := locals₂ }], s.callerMem, mem₂⟩ := by
  unfold evalStep
  rw [hfr]
  try dsimp only
  unfold activeFrameBody
  rw [hsys]
  try dsimp only
  rw [show Trusted.MirSemantics.getElem? (bodyProg body).bodies frame.defId = some body by
    rw [hdef]; rfl]
  try dsimp only
  rw [hbb]
  try dsimp only
  rw [hst]
  dsimp only [attachCallers]
  unfold evalStatement
  try dsimp only
  rw [hproj, ite_bool_false (rfl : (!true) = false)]
  try dsimp only
  rw [hty]
  try dsimp only
  rw [hrv]
  try dsimp only
  rw [hw]
  try dsimp only
  rw [hsys]

/-- A binary operation whose operands read and whose operator evaluates. -/
theorem evalRvalue_binaryOp {tys : List MirTy} {locals locals₁ locals₂ : List LocalSlot}
    {mem mem₁ mem₂ : MemoryState} {ty : MirTy} {op : BinOp} {lhs rhs : Operand} {l r v : Val}
    (hl : evalPrimitiveOperand tys locals mem lhs = .ok (l, locals₁, mem₁))
    (hr : evalPrimitiveOperand tys locals₁ mem₁ rhs = .ok (r, locals₂, mem₂))
    (hop : evalBinOp op l r = .ok v) :
    evalRvalue tys locals mem ty (.binaryOp op lhs rhs) = .ok (v, locals₂, mem₂) := by
  unfold evalRvalue
  try dsimp only
  rw [hl]
  try dsimp only
  rw [hr]
  try dsimp only
  rw [hop]

/-- Writing a value of the local's type to an immediate local. -/
theorem writePlace_immediate {locals locals' : List LocalSlot} {mem : MemoryState} {i : Nat}
    {ty : MirTy} {val : Val} {old : Option Val} (hc : checkVal val ty = true)
    (hs : Trusted.MirSemantics.getElem? locals i = some (.immediate old))
    (hset : setElem? locals i (.immediate (some val)) = some locals') :
    writePlace locals mem i ty val = .ok (locals', mem) := by
  unfold writePlace
  rw [hc, ite_bool_false (rfl : (!true) = false)]
  try dsimp only
  rw [hs]
  try dsimp only
  rw [hset]

/-! ## Division and remainder -/

theorem guard (w : IntWidth) (s : Bool) : (!(IntWidth.beq w w && (s == s))) = false := by
  have hw : IntWidth.beq w w = true := by cases w <;> rfl
  have hs : (s == s) = true := by cases s <;> rfl
  rw [hw, hs]; rfl

theorem evalBinOp_div_eq (w : IntWidth) (s : Bool) (b₁ b₂ : BitVec 128)
    (hz : (decodeScalar ⟨w, s, b₂⟩ == 0) = false)
    (ho : (s && (decodeScalar ⟨w, s, b₁⟩ == signedMinInt w &&
      decodeScalar ⟨w, s, b₂⟩ == Neg.neg 1)) = false) :
    evalBinOp .div (.scalar ⟨w, s, b₁⟩) (.scalar ⟨w, s, b₂⟩) =
      .ok (.scalar ⟨w, s, truncateBits w (bvOfInt 128
        (intTdiv (decodeScalar ⟨w, s, b₁⟩) (decodeScalar ⟨w, s, b₂⟩)))⟩) := by
  dsimp only [evalBinOp]
  rw [ite_bool_false (b := BinOp.div.isShift) rfl, ite_bool_false (guard w s)]
  dsimp only [evalArithOp]
  rw [ite_bool_false (b := (true && _)) (by rw [Bool.true_and]; exact hz),
    ite_bool_false (b := (s && true && _)) (by rw [Bool.and_true]; exact ho)]
  cases s with
  | false =>
    rw [truncateScalar_unsigned_eq]
    dsimp only
    rw [ite_bool_false (b := (_ && BinOp.div.isUnchecked)) (Bool.and_false _),
      ite_bool_false (b := BinOp.div.isOverflowing) rfl]
  | true =>
    rw [truncateScalar_signed_eq]
    dsimp only
    rw [ite_bool_false (b := (_ && BinOp.div.isUnchecked)) (Bool.and_false _),
      ite_bool_false (b := BinOp.div.isOverflowing) rfl]


theorem evalBinOp_rem_eq (w : IntWidth) (s : Bool) (b₁ b₂ : BitVec 128)
    (hz : (decodeScalar ⟨w, s, b₂⟩ == 0) = false)
    (ho : (s && (decodeScalar ⟨w, s, b₁⟩ == signedMinInt w &&
      decodeScalar ⟨w, s, b₂⟩ == Neg.neg 1)) = false) :
    evalBinOp .rem (.scalar ⟨w, s, b₁⟩) (.scalar ⟨w, s, b₂⟩) =
      .ok (.scalar ⟨w, s, truncateBits w (bvOfInt 128
        (intTmod (decodeScalar ⟨w, s, b₁⟩) (decodeScalar ⟨w, s, b₂⟩)))⟩) := by
  dsimp only [evalBinOp]
  rw [ite_bool_false (b := BinOp.rem.isShift) rfl, ite_bool_false (guard w s)]
  dsimp only [evalArithOp]
  rw [ite_bool_false (b := (true && _)) (by rw [Bool.true_and]; exact hz),
    ite_bool_false (b := (s && true && _)) (by rw [Bool.and_true]; exact ho)]
  cases s with
  | false =>
    rw [truncateScalar_unsigned_eq]
    dsimp only
    rw [ite_bool_false (b := (_ && BinOp.rem.isUnchecked)) (Bool.and_false _),
      ite_bool_false (b := BinOp.rem.isOverflowing) rfl]
  | true =>
    rw [truncateScalar_signed_eq]
    dsimp only
    rw [ite_bool_false (b := (_ && BinOp.rem.isUnchecked)) (Bool.and_false _),
      ite_bool_false (b := BinOp.rem.isOverflowing) rfl]


/-! ## Runs built from symbolic segments, decided branches and single steps -/

/-- `RunsFrom`, folded: elaboration would otherwise unfold a run while checking a
goal and evaluate it; the kernel still does. -/
@[irreducible] def Run (body : Body) (fuel : Nat) (start : State) (out : Val) : Prop :=
  RunsFrom body fuel start out

/-- A symbolic segment in front of a run. -/
theorem run_sym {body : Body} {k n : Nat} {s s' : SymState} {env : SymEnv} {out : Val}
    (h : symRunSteps body k s = .step s') (hr : Run body n (s'.toState env) out) :
    Run body (k + n) (s.toState env) out := by
  unfold Run at hr ⊢
  exact symRunSteps_step_runsFrom h env hr

/-- A symbolic segment that returns. -/
theorem run_ret {body : Body} {k : Nat} {s : SymState} {env : SymEnv} {v : SymVal} {out : Val}
    (h : symRunSteps body k s = .ret v) (hv : v.eval env = out) :
    Run body k (s.toState env) out := by
  unfold Run
  exact hv ▸ symRunSteps_ret_runsFrom h env

/-- One concrete step in front of a run. -/
theorem run_step {body : Body} {n : Nat} {s s' : State} {out : Val}
    (h : evalStep (bodyProg body) 0 s = .step s') (hr : Run body n s' out) :
    Run body (n + 1) s out := by
  unfold Run at hr ⊢
  exact runsFrom_step h hr

/-- Continue a run with a boolean slot replaced by the value the path gives it. -/
theorem refine_bool {body : Body} {n : Nat} {out : Val} {env : SymEnv} {s : SymState} {i : Nat}
    {c : SymBool} {b : Bool} (hs : s.slots[i]? = some (.immediate (some (.bool c))))
    (hc : c.eval env = b) (h : Run body n ((setSlot s i (lit b)).toState env) out) :
    Run body n (s.toState env) out := by
  rw [← toState_setSlot (new := lit b) hs (by
    show LocalSlot.immediate (some (Val.bool b)) = .immediate (some (.bool (c.eval env)))
    rw [hc])]
  exact h

/-- Continue a run with a slot replaced by its value. -/
theorem refine_val {body : Body} {n : Nat} {out : Val} {env : SymEnv} {s : SymState} {i : Nat}
    {v : SymVal} {w : Val} (hs : s.slots[i]? = some (.immediate (some v))) (hv : v.eval env = w)
    (h : Run body n ((setSlot s i (.immediate (some (.conc w)))).toState env) out) :
    Run body n (s.toState env) out := by
  rw [← toState_setSlot (new := .immediate (some (.conc w))) hs (by
    show LocalSlot.immediate (some w) = .immediate (some (v.eval env))
    rw [hv])]
  exact h

/-- A run from the symbolic entry state is a run on the arguments it stands for. -/
theorem runs_of {body : Body} {args : List SymVal} {env : SymEnv} {vals : List Val} {fuel : Nat}
    {out : Val} (hv : args.map (SymVal.eval env) = vals)
    (h : Run body fuel ((symEntry body args).toState env) out) : Runs body fuel vals out := by
  unfold Run at h
  show RunsFrom body fuel (mkState 0 0 (initLocalsLoop body vals 0 body.locals)) out
  rw [← hv, ← symEntry_toState]
  exact h

end Proof.Step
