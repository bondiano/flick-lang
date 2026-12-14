//! Shared debugger step hooks (`saw_failure`, `stops_on_failure`,
//! `blocks_native`) across Reference and Engine VMs.

use flick_vm_core::debug::{DebugRun, raised_defect};
use flick_vm_core::{CauseToken, Error, Heap};

/// Host interface exposing attached debugger run state and failure inspection.
pub trait DebugHost {
    fn take_debug_run(&mut self) -> Option<Box<DebugRun>>;
    fn set_debug_run(&mut self, run: Option<Box<DebugRun>>);
    fn debug_run(&self) -> Option<&DebugRun>;
    fn debug_run_mut(&mut self) -> Option<&mut DebugRun>;
    fn failure_cause(&self) -> Option<&CauseToken>;
    fn debug_heap(&self) -> &Heap;
}

/// Evaluates `DebugRun::before` cleanly by temporarily extracting and restoring
/// the attached [`DebugRun`].
#[inline(never)]
pub fn debug_stops_before_with<H: DebugHost>(
    host: &mut H,
    run_before: impl FnOnce(&mut DebugRun, &H) -> bool,
) -> bool {
    let Some(mut run) = host.take_debug_run() else {
        return false;
    };
    let stop = run_before(&mut run, host);
    host.set_debug_run(Some(run));
    stop
}

/// Tells the attached debugger the cause a failure was elected to.
pub fn debug_saw_failure<H: DebugHost>(host: &mut H) {
    let id = host.failure_cause().map(CauseToken::object_id);
    if let (Some(run), Some(id)) = (host.debug_run_mut(), id) {
        run.saw_failure(id);
    }
}

/// Whether the attached debugger stops on the failure raised since the last
/// step, before it is elected and frames unwind for it.
#[inline(never)]
pub fn debug_stops_on_failure<H: DebugHost>(host: &mut H) -> Result<bool, Error> {
    let Some(mut run) = host.take_debug_run() else {
        return Ok(false);
    };
    let cause = host.failure_cause().expect("raised failure");
    let stop = match raised_defect(host.debug_heap(), cause)? {
        Some(defect) => run.on_failure(cause.object_id(), defect),
        None => false,
    };
    host.set_debug_run(Some(run));
    Ok(stop)
}

/// Whether a native region must run as bytecode for the debugger.
pub fn debug_blocks_native<H: DebugHost>(host: &H) -> bool {
    host.debug_run().is_some_and(DebugRun::blocks_native)
}
