import Formal.MemoryMachine.Syntax
import Formal.MemoryMachine.State
import Formal.MemoryMachine.Unwind
import Formal.MemoryMachine.UnwindProofs
import Formal.MemoryMachine.StepBase
import Formal.MemoryMachine.StepIntrinsics
import Formal.MemoryMachine.StepOpsData
import Formal.MemoryMachine.StepOps
import Formal.MemoryMachine.Step
import Formal.MemoryMachine.Progress
import Formal.MemoryMachine.HostLease
import Formal.MemoryMachine.Properties
import Formal.MemoryMachine.Trace

/-!
# Full Memory IR Operation and Unwind Semantics (#979)

Umbrella module re-exporting the mechanized operational semantics of
`flick_ir::memory`, covering every IR operation (all 50 `Operation` variants,
`Dup`/`Drop`, `Return`/`Branch`, `Intrinsic` classes, `tail`/`abort`/`control`
handlers with one-shot resume and discontinuation, `raise`/`try` and unwinding,
scopes and arenas with C0–C6 close order, cooperative tasks/fibers, and host
calls via an explicit oracle relation), together with:
- determinism given a deterministic host oracle (`step_deterministic`, `multiStep_deterministic`);
- progress / no-stuck for validated programs (`progress_validated`);
- exact LIFO, exactly-once finalization on every exit path (`finalization_lifo_exact_once_all_exits`);
- one-shot continuation safety (`control_resume_twice_defects`, `control_discontinue_triggers_discard`);
- exhaustive IR op -> Lean rule coverage (`every_memOp_has_rule`, `every_instr_has_rule`);
- step-by-step trace checking (`checkMachineTrace`, `checkMachineTrace_sound`, `checkTrace`).
-/
