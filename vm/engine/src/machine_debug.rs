//! The debugger's checks inside the Engine step loop.

#[cfg(feature = "wasm-region-emit")]
use flick_vm_core::debug::DebugRun;
use flick_vm_core::debug::{Site, raised_defect};
use flick_vm_core::{CauseToken, Error};

use super::machine::Machine;
use super::opcode::Instr;
use super::stepper_debug::value_preview;

impl Machine<'_, '_> {
    /// Whether the attached debugger stops before the top frame's next
    /// instruction, which has not run then.
    #[inline(never)]
    pub(super) fn debug_stops_before(&mut self) -> bool {
        let Some(mut run) = self.attn.take_debug() else {
            return false;
        };
        let frame = self.frames.last().expect("running frame");
        let (code, pc) = (frame.code, frame.pc);
        let function = &self.image.functions[code];
        let operation = match function.instructions.get(pc) {
            Some(
                Instr::Perform { op_id, .. }
                | Instr::PerformScalar { op_id, .. }
                | Instr::PerformUnitMemo { op_id, .. },
            ) => self
                .image
                .operations
                .get(*op_id)
                .map(|op| (op.effect.as_str(), op.op.as_str())),
            _ => None,
        };
        let site = Site {
            code: self.image.ir_codes[code],
            helper: function.debug.helper,
            entry: pc == 0,
            span: function.spans.get(pc).copied().flatten(),
            prologue: function.debug.prologue,
            depth: self.frames.len(),
            operation,
        };
        if run.wants_return() {
            match function.instructions.get(pc) {
                Some(Instr::Return { value }) => {
                    let reg = self
                        .registers
                        .get(frame.base + value)
                        .filter(|r| r.is_occupied());
                    run.set_returned(reg.map(|reg| value_preview(self.heap, reg)));
                }
                Some(Instr::ReturnUnit) => run.set_returned(Some("()".to_owned())),
                _ => {}
            }
        }
        let image = self.image;
        let frames = &self.frames;
        let stop = run.before(&site, |depth| {
            image.functions[frames[depth].code].debug.helper
        });
        self.attn.set_debug(Some(run));
        stop
    }

    /// Tells the attached debugger the cause a failure was elected to.
    pub(super) fn debug_saw_failure(&mut self) {
        let id = self.attn.failure().map(CauseToken::object_id);
        if let (Some(run), Some(id)) = (self.attn.debug_mut(), id) {
            run.saw_failure(id);
        }
    }

    /// Whether the attached debugger stops on the failure raised since the
    /// last step, before it is elected and frames unwind for it.
    #[inline(never)]
    pub(super) fn debug_stops_on_failure(&mut self) -> Result<bool, Error> {
        let Some(mut run) = self.attn.take_debug() else {
            return Ok(false);
        };
        let cause = self.attn.failure().expect("raised failure");
        let stop = match raised_defect(self.heap, cause)? {
            Some(defect) => run.on_failure(cause.object_id(), defect),
            None => false,
        };
        self.attn.set_debug(Some(run));
        Ok(stop)
    }

    /// Whether a native region must run as bytecode for the debugger.
    #[cfg(feature = "wasm-region-emit")]
    pub(super) fn debug_blocks_native(&self) -> bool {
        self.attn.debug().is_some_and(DebugRun::blocks_native)
    }
}
