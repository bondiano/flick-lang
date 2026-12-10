//! `SIGINT` and `SIGTERM` during `flick run --target vm` interrupt the
//! program's main fiber, so its scopes close: servers stop accepting, let
//! running requests finish within their grace period and close. A second
//! signal ends the process at once.

use std::process::ExitCode;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use flick_vm::reference::{ExecutionReport, Heap, ProgramOutcome};
use flick_vm::stdlib::with_host_interrupt;
use signal_hook::consts::{SIGINT, SIGTERM};
use signal_hook::{flag, low_level};

use super::run_image::finish_report;

/// Runs `body` with the VM's host interruption raised by `SIGINT` and
/// `SIGTERM`; answers the signal that arrived, if any.
pub(super) fn interruptible<R>(body: impl FnOnce() -> R) -> (R, Option<i32>) {
    let interrupt = Arc::new(AtomicBool::new(false));
    let seen = Arc::new(AtomicBool::new(false));
    let signal = Arc::new(AtomicUsize::new(0));
    let mut ids = Vec::new();
    for sig in [SIGINT, SIGTERM] {
        // Registered before `seen` is raised, so only a second signal exits.
        ids.extend(flag::register_conditional_shutdown(sig, 128 + sig, Arc::clone(&seen)).ok());
        ids.extend(flag::register(sig, Arc::clone(&seen)).ok());
        ids.extend(flag::register(sig, Arc::clone(&interrupt)).ok());
        let number = usize::try_from(sig).unwrap_or_default();
        ids.extend(flag::register_usize(sig, Arc::clone(&signal), number).ok());
    }
    let result = with_host_interrupt(interrupt, body);
    for id in ids {
        low_level::unregister(id);
    }
    let sig = i32::try_from(signal.load(Ordering::Acquire)).unwrap_or_default();
    (result, (sig != 0).then_some(sig))
}

/// Reports a run; one a signal interrupted exits with `128 + signal`, as a
/// process the signal killed would.
pub(super) fn finish_signalled(
    heap: &mut Heap,
    report: ExecutionReport,
    signal: Option<i32>,
) -> ExitCode {
    let Some(sig) = signal else {
        return finish_report(heap, report);
    };
    let ProgramOutcome::Failed(cause) = report.outcome else {
        return finish_report(heap, report);
    };
    let _ = heap.drop_cause(cause);
    let _ = heap.finish();
    ExitCode::from(u8::try_from(128 + sig).unwrap_or(1))
}
