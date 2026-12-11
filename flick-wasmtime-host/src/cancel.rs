//! Per-call cooperative epoch cancellation independent of other stores on an engine.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Duration;
use std::{fmt, thread};

use wasmtime::{Engine, Error, Store, UpdateDeadline};

/// One build or operation's cancellation token, independent of other stores
/// sharing the same [`Engine`].
#[derive(Clone)]
pub struct Cancellation {
    engine: Engine,
    shared: Arc<CancelState>,
}

struct CancelState {
    cancelled: AtomicBool,
    active: AtomicUsize,
}

impl fmt::Debug for Cancellation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Cancellation")
            .field("cancelled", &self.is_cancelled())
            .field("active", &self.shared.active.load(Ordering::Relaxed))
            .finish_non_exhaustive()
    }
}

/// Guard tracking an in-flight call registered with a [`Cancellation`].
#[must_use = "dropping ActiveCall immediately marks the call inactive"]
pub struct ActiveCall(Arc<CancelState>);

impl fmt::Debug for ActiveCall {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ActiveCall")
            .field("active", &self.0.active.load(Ordering::Relaxed))
            .finish_non_exhaustive()
    }
}

impl Drop for ActiveCall {
    fn drop(&mut self) {
        self.0.active.fetch_sub(1, Ordering::SeqCst);
    }
}

impl Cancellation {
    /// Creates an uncancelled token bound to `engine`.
    pub fn new(engine: &Engine) -> Self {
        Self {
            engine: engine.clone(),
            shared: Arc::new(CancelState {
                cancelled: AtomicBool::new(false),
                active: AtomicUsize::new(0),
            }),
        }
    }

    /// Returns `true` once [`Self::cancel`] has been called.
    pub fn is_cancelled(&self) -> bool {
        self.shared.cancelled.load(Ordering::SeqCst)
    }

    /// Fails with `"component call cancelled"` if this token is already cancelled.
    pub fn check(&self) -> Result<(), String> {
        if self.is_cancelled() {
            Err("component call cancelled".to_owned())
        } else {
            Ok(())
        }
    }

    /// Cancels this token and nudges the engine's epoch until all active calls exit.
    pub fn cancel(&self) {
        if self.shared.cancelled.swap(true, Ordering::SeqCst) {
            return;
        }
        self.engine.increment_epoch();
        if self.shared.active.load(Ordering::SeqCst) != 0 {
            let token = self.clone();
            // Repeat while a call is active, including when another token's
            // epoch callback is concurrently rearming this store.
            drop(thread::spawn(move || {
                while token.shared.active.load(Ordering::SeqCst) != 0 {
                    token.engine.increment_epoch();
                    thread::sleep(Duration::from_millis(1));
                }
            }));
        }
    }

    /// Attaches this cancellation token to `store` for the lifetime of the
    /// returned [`ActiveCall`] guard.
    pub fn enter<T>(&self, store: &mut Store<T>) -> Result<ActiveCall, String> {
        if !Engine::same(&self.engine, store.engine()) {
            return Err("cancellation token belongs to another engine".to_owned());
        }
        self.shared.active.fetch_add(1, Ordering::SeqCst);
        let guard = ActiveCall(self.shared.clone());
        if self.is_cancelled() {
            return Err("component call cancelled".to_owned());
        }
        let state = self.shared.clone();
        store.epoch_deadline_callback(move |_| {
            if state.cancelled.load(Ordering::SeqCst) {
                Err(Error::msg("component call cancelled"))
            } else {
                Ok(UpdateDeadline::Continue(1))
            }
        });
        store.set_epoch_deadline(1);
        Ok(guard)
    }
}
