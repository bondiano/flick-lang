//! Host interruption of the VMs a thread runs: the embedder raises a flag,
//! as `flick run` does on `SIGINT` and `SIGTERM`, and the VM interrupts its
//! main fiber, so scopes close and their finalizers run.

use std::cell::RefCell;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

thread_local! {
    static HOST_INTERRUPT: RefCell<Option<Arc<AtomicBool>>> = const { RefCell::new(None) };
}

/// Runs `body` with `flag` as the host interruption of every VM it starts on
/// this thread. Each time the flag is raised, the VM clears it and
/// interrupts its main fiber once.
pub fn with_host_interrupt<R>(flag: Arc<AtomicBool>, body: impl FnOnce() -> R) -> R {
    let previous = HOST_INTERRUPT.with(|slot| slot.replace(Some(flag)));
    let result = body();
    HOST_INTERRUPT.with(|slot| *slot.borrow_mut() = previous);
    result
}

/// The host interruption flag of VMs started on this thread now.
pub(crate) fn host_interrupt() -> Option<Arc<AtomicBool>> {
    HOST_INTERRUPT.with(|slot| slot.borrow().clone())
}
