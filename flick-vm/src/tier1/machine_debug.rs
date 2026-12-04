//! The debugger's checks inside the tier-1 step loop.

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use crate::debug::DebugRun;
use crate::debug::{Site, raised_defect};
use crate::tier0::Error;

use super::machine::Machine;
use super::opcode::Instr;

impl Machine<'_, '_> {
    /// Whether the attached debugger stops before the top frame's next
    /// instruction, which has not run then.
    pub(super) fn debug_stops_before(&mut self) -> bool {
        let Some(mut run) = self.debug.take() else {
            return false;
        };
        let frame = self.frames.last().expect("running frame");
        let (code, pc) = (frame.code, frame.pc);
        let function = &self.image.functions[code];
        let operation = match function.instructions.get(pc) {
            Some(Instr::Perform { op_id, .. }) => self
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
        let image = self.image;
        let frames = &self.frames;
        let stop = run.before(&site, |depth| {
            image.functions[frames[depth].code].debug.helper
        });
        self.debug = Some(run);
        stop
    }

    /// Whether the attached debugger stops on the failure raised since the
    /// last step, before it is elected and frames unwind for it.
    pub(super) fn debug_stops_on_failure(&mut self) -> Result<bool, Error> {
        let Some(mut run) = self.debug.take() else {
            return Ok(false);
        };
        let cause = self.failure.as_ref().expect("raised failure");
        let stop = match raised_defect(self.heap, cause)? {
            Some(defect) => run.on_failure(defect),
            None => false,
        };
        self.debug = Some(run);
        Ok(stop)
    }

    /// Whether a native region must run as bytecode for the debugger.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(super) fn debug_blocks_native(&self) -> bool {
        self.debug.as_deref().is_some_and(DebugRun::blocks_native)
    }
}
