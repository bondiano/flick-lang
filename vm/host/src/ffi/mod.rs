//! In-process native C FFI for `flick-vm-host` on Linux, macOS and Windows:
//! load-time library and symbol resolution (`libloading`), `libffi` call &
//! callback trampolines, and counted C handles with one-shot finalizers.
//!
//! Only `raw.rs` permits `unsafe` code; every sibling submodule and public item
//! here carries `#[forbid(unsafe_code)]`.

#[forbid(unsafe_code)]
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
mod callbacks;
#[forbid(unsafe_code)]
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
mod cif;
#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
mod link;
#[forbid(unsafe_code)]
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
mod marshal;
#[forbid(unsafe_code)]
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
mod marshal_read;
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
mod raw;

#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use std::any::Any;
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use std::collections::BTreeMap;
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use std::sync::{Arc, Mutex};

#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use flick_core::ir::memory::CCallAbi;
#[cfg(not(target_arch = "wasm32"))]
use flick_core::ir::memory::ForeignCallSpec;
#[cfg(not(target_arch = "wasm32"))]
use flick_vm_core::sandbox::CapabilitySet;
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use flick_vm_core::{CauseToken, DefectSpec, Error, NativeFinalizer, Value};
#[cfg(not(target_arch = "wasm32"))]
use flick_vm_stdlib::ffi_abi::FfiLinker;
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use flick_vm_stdlib::ffi_abi::LinkedFfiBackend;

pub use flick_vm_core::NativeHandle;
#[cfg(not(target_arch = "wasm32"))]
pub use flick_vm_stdlib::ffi_abi::{
    CallbackInvoker, CallbackOutcome, FOREIGN_THREAD_CALLBACK_MESSAGE, FfiCallOutcome,
    FfiLinkError, FfiLinkErrorKind, LinkedFfi, layout,
};
#[cfg(not(target_arch = "wasm32"))]
pub use link::{link_program, link_specs};

#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug)]
pub(crate) struct NativeFfiLinker;

#[cfg(not(target_arch = "wasm32"))]
pub(crate) static NATIVE_FFI_LINKER: NativeFfiLinker = NativeFfiLinker;

#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
impl FfiLinker for NativeFfiLinker {
    fn link_specs(
        &self,
        specs: &[&ForeignCallSpec],
        capabilities: CapabilitySet,
    ) -> Result<LinkedFfi, FfiLinkError> {
        link::link_specs(specs.iter().copied(), capabilities)
    }
}

#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct FfiCallKey {
    pub(super) module: String,
    pub(super) name: String,
    pub(super) library: String,
    pub(super) symbol: String,
}

#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
#[derive(Debug, Clone)]
struct LinkedCall {
    _lib: raw::LoadedLibrary,
    func_addr: usize,
    /// The binding's C types, and the signature libffi calls, in which a
    /// struct passed by pointer is a `void *` (`pointers`: `(index, mutable)`).
    abi: CCallAbi,
    call_abi: CCallAbi,
    pointers: Vec<(usize, bool)>,
    /// The binding's name, and the `FuncRef` parameters C keeps after the
    /// call (`keep`) or no longer calls (`release`).
    binding: String,
    keeps: Vec<usize>,
    releases: Vec<usize>,
    finalizers: BTreeMap<(String, String), raw::RawFinalizer>,
}

#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
#[derive(Debug, Default)]
struct LinkedFfiInner {
    calls: BTreeMap<FfiCallKey, LinkedCall>,
    callbacks: Arc<callbacks::Callbacks>,
}

#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
pub(super) enum CallbackTrap {
    Raised(Value),
    Failed(CauseToken),
    Defect(DefectSpec),
    Fault(Error),
}

#[forbid(unsafe_code)]
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
fn new_native_handle(
    addr: usize,
    type_module: &str,
    type_name: &str,
    finalizer: Option<raw::RawFinalizer>,
) -> NativeHandle {
    let boxed: Option<Box<dyn NativeFinalizer>> =
        finalizer.map(|f| Box::new(f) as Box<dyn NativeFinalizer>);
    NativeHandle::from_raw(addr, type_module, type_name, boxed)
}

#[forbid(unsafe_code)]
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
fn new_raw_pointer(addr: usize, type_module: &str, type_name: &str) -> NativeHandle {
    NativeHandle::from_raw(addr, type_module, type_name, None)
}

#[forbid(unsafe_code)]
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
impl LinkedFfiBackend for LinkedFfiInner {
    fn len(&self) -> usize {
        self.calls.len()
    }

    fn merge(&self, other: &dyn LinkedFfiBackend) -> Arc<dyn LinkedFfiBackend> {
        let mut combined = self.calls.clone();
        if let Some(other_inner) = other.as_any().downcast_ref::<Self>() {
            for (k, v) in &other_inner.calls {
                combined.entry(k.clone()).or_insert_with(|| v.clone());
            }
        }
        Arc::new(Self {
            calls: combined,
            callbacks: Arc::clone(&self.callbacks),
        })
    }

    fn call(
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
        let key = link::call_key(spec, abi);
        let linked = self.calls.get(&key).ok_or_else(|| {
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
        let trap = Mutex::new(None);
        let mut arena = marshal::CallArena::new(Some((&self.callbacks, &linked.binding)));
        let lent: Vec<Option<usize>> = (0..linked.abi.params.len())
            .map(|idx| invoker.lent_bytes(idx))
            .collect();
        let arg_bufs = match marshal::marshal_call_args(
            invoker.heap_mut(),
            &linked.abi.params,
            &spec.adapter.owned,
            call_args,
            &lent,
            &linked.pointers,
            &linked.finalizers,
            &mut arena,
        ) {
            Ok(bufs) => {
                let built = arena.cstrings.len() + arena.byte_views.len() + arena.structs.len();
                invoker.record_copies(built as u64);
                bufs
            }
            Err(CallbackTrap::Defect(d)) => return Ok(FfiCallOutcome::Defect(d)),
            Err(CallbackTrap::Raised(v)) => return Ok(FfiCallOutcome::Raised(v)),
            Err(CallbackTrap::Failed(c)) => return Ok(FfiCallOutcome::Failed(c)),
            Err(CallbackTrap::Fault(e)) => return Err(e),
        };

        let res = raw::invoke_raw_call(
            &linked.call_abi,
            linked.func_addr,
            &arg_bufs,
            &trap,
            &self.callbacks.late,
            &linked.finalizers,
            invoker,
        );
        callbacks::settle(
            &arena.loans,
            &linked.binding,
            &linked.keeps,
            &linked.releases,
        );
        let mut outcome = res?;
        // a `pointer mut` binding returns the struct C changed in place
        if let FfiCallOutcome::Value(Value::Unit) = outcome
            && let Some(&(idx, _)) = linked.pointers.iter().find(|&&(_, mutable)| mutable)
            && let Some((_, changed)) = arena.structs.iter().find(|(at, _)| *at == idx)
        {
            outcome = match marshal_read::read_c_value(
                invoker.heap_mut(),
                &linked.abi.params[idx],
                changed.as_bytes(),
                false,
                &linked.finalizers,
            ) {
                Ok(val) => FfiCallOutcome::Value(val),
                Err(CallbackTrap::Defect(spec)) => FfiCallOutcome::Defect(spec),
                Err(CallbackTrap::Raised(v)) => FfiCallOutcome::Raised(v),
                Err(CallbackTrap::Failed(c)) => FfiCallOutcome::Failed(c),
                Err(CallbackTrap::Fault(err)) => return Err(err),
            };
        }
        drop(arena);
        if matches!(outcome, FfiCallOutcome::Value(_)) && marshal::read_copies(&linked.abi.ret) {
            invoker.record_copies(1);
        }
        Ok(outcome)
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}
