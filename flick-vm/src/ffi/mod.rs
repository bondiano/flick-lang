//! In-process native C FFI for `flick-vm`: load-time `dlopen`/`dlsym` symbol
//! resolution, `libffi` call & callback trampolines, and counted C handles with
//! one-shot finalizers.
//!
//! Only `raw.rs` permits `unsafe` code; every sibling submodule and public item
//! here carries `#[forbid(unsafe_code)]`.

#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
pub mod layout;
#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
mod link;
#[forbid(unsafe_code)]
#[cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]
mod marshal;
#[forbid(unsafe_code)]
#[cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]
mod marshal_read;
#[cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]
mod raw;

#[cfg(target_arch = "wasm32")]
use core::convert::Infallible;
#[cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]
use std::collections::BTreeMap;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::Arc;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::{AtomicU8, Ordering};
#[cfg(not(target_arch = "wasm32"))]
use std::{error, fmt};

#[cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]
use flick_core::ir::memory::CCallAbi;
#[cfg(not(target_arch = "wasm32"))]
use flick_core::ir::memory::{ForeignCallSpec, MemorySpan};

#[cfg(not(target_arch = "wasm32"))]
pub use link::{link_program, link_specs};

#[cfg(not(target_arch = "wasm32"))]
use crate::reference::{CauseToken, DefectSpec, Error, Heap, Value};
#[cfg(not(target_arch = "wasm32"))]
use crate::sandbox::Capability;

/// Documented defect message raised when C invokes a `FuncRef` trampoline from
/// an OS thread other than the owning VM thread.
#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
pub const FOREIGN_THREAD_CALLBACK_MESSAGE: &str = "C callback invoked from a foreign OS thread; Flick VM callbacks may only run on the owning VM thread";

#[cfg(not(target_arch = "wasm32"))]
const HANDLE_LIVE: u8 = 0;
#[cfg(not(target_arch = "wasm32"))]
const HANDLE_TRANSFERRED: u8 = 1;
#[cfg(not(target_arch = "wasm32"))]
const HANDLE_FINALIZED: u8 = 2;

/// Reason a native C FFI binding failed at program load time.
#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FfiLinkErrorKind {
    CapabilityDenied,
    UnsupportedTarget,
    MissingLibrary {
        library: String,
        symbol: String,
        cause: String,
    },
    MissingSymbol {
        library: String,
        symbol: String,
        cause: String,
    },
    InvalidAbi {
        symbol: String,
        cause: String,
    },
}

/// Structured load-time native C FFI link error carrying the binding's span.
#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FfiLinkError {
    pub binding: String,
    pub decl_span: Option<MemorySpan>,
    pub kind: FfiLinkErrorKind,
}

#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
impl FfiLinkError {
    #[must_use]
    pub fn into_vm_error(self) -> Error {
        match self.kind {
            FfiLinkErrorKind::CapabilityDenied => Error::CapabilityDenied {
                capability: Capability::Ffi,
                binding: self.binding,
            },
            _ => Error::NativeFfi(self.to_string()),
        }
    }
}

#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
impl fmt::Display for FfiLinkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            FfiLinkErrorKind::CapabilityDenied => write!(
                f,
                "capability `ffi` denied for native C binding `{}`",
                self.binding
            ),
            FfiLinkErrorKind::UnsupportedTarget => write!(
                f,
                "native C binding `{}` requires the `ffi` feature on a Unix `flick-vm` target",
                self.binding
            ),
            FfiLinkErrorKind::MissingLibrary {
                library,
                symbol,
                cause,
            } => write!(
                f,
                "cannot load C library `{library}` for foreign binding `{}` (`{symbol}`): {cause}",
                self.binding
            ),
            FfiLinkErrorKind::MissingSymbol {
                library,
                symbol,
                cause,
            } => write!(
                f,
                "missing C symbol `{symbol}` in library `{library}` for foreign binding `{}`: {cause}",
                self.binding
            ),
            FfiLinkErrorKind::InvalidAbi { symbol, cause } => write!(
                f,
                "invalid C ABI for foreign binding `{}` (`{symbol}`): {cause}",
                self.binding
            ),
        }
    }
}

#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
impl error::Error for FfiLinkError {}

#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug)]
struct NativeHandleInner {
    addr: usize,
    state: AtomicU8,
    type_module: String,
    type_name: String,
    #[cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]
    finalizer: Option<raw::RawFinalizer>,
}

#[forbid(unsafe_code)]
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
        {
            #[cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]
            if let Some(fin) = &self.finalizer {
                fin.run(self.addr);
            }
        }
    }
}

#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
impl Drop for NativeHandleInner {
    fn drop(&mut self) {
        self.finalize_once();
    }
}

/// Counted VM wrapper around a native C pointer or external resource handle.
#[forbid(unsafe_code)]
#[derive(Debug, Clone)]
pub struct NativeHandle(
    #[cfg(not(target_arch = "wasm32"))] Arc<NativeHandleInner>,
    #[cfg(target_arch = "wasm32")] Infallible,
);

#[forbid(unsafe_code)]
impl NativeHandle {
    #[cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]
    fn new_handle(
        addr: usize,
        type_module: &str,
        type_name: &str,
        finalizer: Option<raw::RawFinalizer>,
    ) -> Self {
        Self(Arc::new(NativeHandleInner {
            addr,
            state: AtomicU8::new(HANDLE_LIVE),
            type_module: type_module.to_owned(),
            type_name: type_name.to_owned(),
            finalizer,
        }))
    }

    #[cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]
    fn new_raw_pointer(addr: usize, type_module: &str, type_name: &str) -> Self {
        Self::new_handle(addr, type_module, type_name, None)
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
            self.0.finalize_once();
        }
        #[cfg(target_arch = "wasm32")]
        {
            match self.0 {}
        }
    }
}

#[cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct FfiCallKey {
    pub(super) module: String,
    pub(super) name: String,
    pub(super) library: String,
    pub(super) symbol: String,
}

#[cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]
#[derive(Debug, Clone)]
struct LinkedCall {
    _lib: raw::LoadedLibrary,
    func_addr: usize,
    abi: CCallAbi,
    finalizers: BTreeMap<(String, String), raw::RawFinalizer>,
}

#[cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]
#[derive(Debug, Default)]
struct LinkedFfiInner {
    calls: BTreeMap<FfiCallKey, LinkedCall>,
}

/// Pre-linked native C dynamic libraries and resolved symbols for one VM program.
#[forbid(unsafe_code)]
#[derive(Debug, Clone, Default)]
pub struct LinkedFfi {
    #[cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]
    inner: Arc<LinkedFfiInner>,
}

/// Outcome of invoking a Flick `FuncRef` callback from a C trampoline on the owning VM.
#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
pub enum CallbackOutcome {
    Value(Value),
    Raised(Value),
    Failed(CauseToken),
    Defect(DefectSpec),
    Fault(Error),
}

/// Outcome of a synchronous C `ffi_call` (either returning a value or propagating a callback trap).
#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
pub enum FfiCallOutcome {
    Value(Value),
    Raised(Value),
    Failed(CauseToken),
    Defect(DefectSpec),
}

#[cfg(not(target_arch = "wasm32"))]
#[cfg_attr(
    not(all(feature = "ffi", unix, not(target_arch = "wasm32"))),
    allow(dead_code)
)]
pub(super) enum CallbackTrap {
    Raised(Value),
    Failed(CauseToken),
    Defect(DefectSpec),
    Fault(Error),
}

/// Callback execution hook implemented by Reference and the Engine VM machines.
#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
pub trait CallbackInvoker {
    fn heap_mut(&mut self) -> &mut Heap;
    fn invoke_callback(&mut self, closure: &Value, args: Vec<Value>) -> CallbackOutcome;
}

#[forbid(unsafe_code)]
impl LinkedFfi {
    #[must_use]
    pub fn empty() -> Self {
        Self::default()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        #[cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]
        {
            self.inner.calls.is_empty()
        }
        #[cfg(not(all(feature = "ffi", unix, not(target_arch = "wasm32"))))]
        {
            true
        }
    }

    #[must_use]
    pub fn len(&self) -> usize {
        #[cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]
        {
            self.inner.calls.len()
        }
        #[cfg(not(all(feature = "ffi", unix, not(target_arch = "wasm32"))))]
        {
            0
        }
    }

    /// Merges newly linked C symbols from `other` into `self` (used when loading modules into a `VmSession`).
    pub fn extend(&mut self, other: &Self) {
        #[cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]
        {
            if other.is_empty() {
                return;
            }
            let mut combined = self.inner.calls.clone();
            for (k, v) in &other.inner.calls {
                combined.entry(k.clone()).or_insert_with(|| v.clone());
            }
            self.inner = Arc::new(LinkedFfiInner { calls: combined });
        }
        #[cfg(not(all(feature = "ffi", unix, not(target_arch = "wasm32"))))]
        let _ = other;
    }

    /// Invokes a pre-linked native C symbol with `args` (whose ownership stays with the caller,
    /// except `owned` handle states which transition to `TransferredToC`).
    #[cfg(not(target_arch = "wasm32"))]
    pub fn call(
        &self,
        spec: &ForeignCallSpec,
        args: &[Value],
        invoker: &mut dyn CallbackInvoker,
    ) -> Result<FfiCallOutcome, Error> {
        let Some(abi) = spec.native_abi.as_ref() else {
            return Err(Error::NativeFfi(format!(
                "foreign binding `{}.{}` has no native C ABI",
                spec.module, spec.name
            )));
        };
        #[cfg(not(all(feature = "ffi", unix, not(target_arch = "wasm32"))))]
        {
            let _ = (abi, args, invoker);
            Err(Error::NativeFfi(format!(
                "native C binding `{}.{}` requires the `ffi` feature on a Unix `flick-vm` target",
                spec.module, spec.name
            )))
        }
        #[cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]
        {
            use std::sync::Mutex;

            let key = link::call_key(spec, abi);
            let linked = self.inner.calls.get(&key).ok_or_else(|| {
                Error::NativeFfi(format!(
                    "native C binding `{}.{}` (`{}`) was not linked before execution",
                    spec.module, spec.name, abi.symbol
                ))
            })?;
            let call_args = if args.len() >= spec.dicts + spec.arity {
                &args[spec.dicts..spec.dicts + spec.arity]
            } else {
                return Err(Error::ArgumentCount {
                    expected: spec.dicts + spec.arity,
                    actual: args.len(),
                });
            };
            let trap = Arc::new(Mutex::new(None));
            let mut arena = marshal::CallArena::new();
            let arg_bufs = match marshal::marshal_call_args(
                invoker.heap_mut(),
                &linked.abi.params,
                &spec.adapter.owned,
                call_args,
                &linked.finalizers,
                &trap,
                &mut arena,
            ) {
                Ok(bufs) => bufs,
                Err(CallbackTrap::Defect(d)) => {
                    let _ = arena.release_closures(invoker.heap_mut());
                    return Ok(FfiCallOutcome::Defect(d));
                }
                Err(CallbackTrap::Raised(v)) => {
                    let _ = arena.release_closures(invoker.heap_mut());
                    return Ok(FfiCallOutcome::Raised(v));
                }
                Err(CallbackTrap::Failed(c)) => {
                    let _ = arena.release_closures(invoker.heap_mut());
                    return Ok(FfiCallOutcome::Failed(c));
                }
                Err(CallbackTrap::Fault(e)) => {
                    let _ = arena.release_closures(invoker.heap_mut());
                    return Err(e);
                }
            };

            let res = raw::invoke_raw_call(
                &linked.abi,
                linked.func_addr,
                &arg_bufs,
                &arena.trampolines,
                &trap,
                &linked.finalizers,
                invoker,
            );
            let drop_res = arena.release_closures(invoker.heap_mut());
            let outcome = res?;
            drop_res?;
            Ok(outcome)
        }
    }
}
