//! Safe counted handle wrapper for native C pointers and external resources.
//!
//! Concrete finalizers live in `flick-vm-host` (`ffi/raw.rs`); this module is
//! strictly `#![forbid(unsafe_code)]` and `wasm32`-clean.

#[cfg(target_arch = "wasm32")]
use core::convert::Infallible;
#[cfg(not(target_arch = "wasm32"))]
use std::fmt;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::Arc;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::{AtomicU8, Ordering};

#[cfg(not(target_arch = "wasm32"))]
use crate::causes::DefectSpec;

#[cfg(not(target_arch = "wasm32"))]
const HANDLE_LIVE: u8 = 0;
#[cfg(not(target_arch = "wasm32"))]
const HANDLE_TRANSFERRED: u8 = 1;
#[cfg(not(target_arch = "wasm32"))]
const HANDLE_FINALIZED: u8 = 2;

/// Finalizer callback invoked at most once when a [`NativeHandle`] drops its
/// last VM reference without having been transferred to C via `owned`.
#[cfg(not(target_arch = "wasm32"))]
pub trait NativeFinalizer: fmt::Debug + Send + Sync {
    fn run(&self, addr: usize);
}

#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug)]
struct NativeHandleInner {
    addr: usize,
    state: AtomicU8,
    type_module: String,
    type_name: String,
    finalizer: Option<Box<dyn NativeFinalizer>>,
}

#[cfg(not(target_arch = "wasm32"))]
impl NativeHandleInner {
    fn finalize_once(&self) {
        if self
            .state
            .compare_exchange(
                HANDLE_LIVE,
                HANDLE_FINALIZED,
                Ordering::AcqRel,
                Ordering::Acquire,
            )
            .is_ok()
            && self.addr != 0
            && let Some(fin) = &self.finalizer
        {
            fin.run(self.addr);
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
impl Drop for NativeHandleInner {
    fn drop(&mut self) {
        self.finalize_once();
    }
}

/// Counted VM wrapper around a native C pointer or external resource handle.
#[derive(Debug, Clone)]
pub struct NativeHandle(
    #[cfg(not(target_arch = "wasm32"))] Arc<NativeHandleInner>,
    #[cfg(target_arch = "wasm32")] Infallible,
);

impl NativeHandle {
    /// Creates a counted native handle with an optional one-shot finalizer.
    #[cfg(not(target_arch = "wasm32"))]
    #[must_use]
    pub fn from_raw(
        addr: usize,
        type_module: &str,
        type_name: &str,
        finalizer: Option<Box<dyn NativeFinalizer>>,
    ) -> Self {
        Self(Arc::new(NativeHandleInner {
            addr,
            state: AtomicU8::new(HANDLE_LIVE),
            type_module: type_module.to_owned(),
            type_name: type_name.to_owned(),
            finalizer,
        }))
    }

    #[must_use]
    pub fn raw_addr(&self) -> usize {
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.0.addr
        }
        #[cfg(target_arch = "wasm32")]
        {
            match self.0 {}
        }
    }

    /// Borrows the raw pointer for a C call without transferring ownership.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn borrow_addr(&self) -> Result<usize, DefectSpec> {
        if self.0.state.load(Ordering::Acquire) == HANDLE_TRANSFERRED {
            return Err(DefectSpec::custom(format!(
                "use of C handle `{}.{}` after ownership was transferred to C via `owned`",
                self.0.type_module, self.0.type_name
            )));
        }
        Ok(self.0.addr)
    }

    /// Transfers ownership of the handle to C (`owned` parameter), disarming the VM finalizer.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn transfer_to_c(&self) -> Result<usize, DefectSpec> {
        match self.0.state.compare_exchange(
            HANDLE_LIVE,
            HANDLE_TRANSFERRED,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => Ok(self.0.addr),
            Err(_) => Err(DefectSpec::custom(format!(
                "cannot transfer C handle `{}.{}` via `owned` more than once",
                self.0.type_module, self.0.type_name
            ))),
        }
    }

    /// Runs the attached C finalizer at most once when the VM heap drops the last reference.
    pub fn finalize_on_drop(&self) {
        #[cfg(not(target_arch = "wasm32"))]
        {
            if Arc::strong_count(&self.0) == 1 {
                self.0.finalize_once();
            }
        }
        #[cfg(target_arch = "wasm32")]
        {
            match self.0 {}
        }
    }
}
