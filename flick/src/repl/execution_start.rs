//! The signal a session worker waits for to start counting `:set timeout`:
//! compilation and lowering are done and runtime execution begins.

use std::cell::RefCell;
use std::sync::mpsc::Sender;

thread_local! {
    static EXECUTION_START_TX: RefCell<Option<Sender<()>>> = const { RefCell::new(None) };
}

/// RAII scope holding the worker's execution-start channel on the current
/// thread. Dropping the guard without calling [`notify_execution_start`]
/// closes the channel so the caller knows the request finished before runtime
/// execution began.
#[cfg(any(feature = "vm", test))]
pub(super) struct ExecutionStartGuard {
    prev: Option<Sender<()>>,
}

#[cfg(any(feature = "vm", test))]
impl ExecutionStartGuard {
    pub(super) fn enter(tx: Option<Sender<()>>) -> Self {
        let prev = EXECUTION_START_TX.with(|slot| slot.replace(tx));
        Self { prev }
    }
}

#[cfg(any(feature = "vm", test))]
impl Drop for ExecutionStartGuard {
    fn drop(&mut self) {
        let prev = self.prev.take();
        EXECUTION_START_TX.with(|slot| {
            let _ = slot.replace(prev);
        });
    }
}

/// Signals an enclosing [`super::worker::SessionWorker`] that compilation and
/// lowering are done and runtime execution is starting, so `:set timeout`
/// begins counting now.
pub(super) fn notify_execution_start() {
    EXECUTION_START_TX.with(|slot| {
        if let Some(tx) = slot.borrow_mut().take() {
            let _ = tx.send(());
        }
    });
}
