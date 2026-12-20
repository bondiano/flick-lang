//! Safe, `wasm32`-clean FFI ABI types, callback invoker trait, and pluggable
//! `LinkedFfi` / `FfiLinker` seam implemented by `flick-vm-host`.

#[cfg(not(target_arch = "wasm32"))]
use std::any::Any;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::Arc;
#[cfg(not(target_arch = "wasm32"))]
use std::{error, fmt};

#[cfg(not(target_arch = "wasm32"))]
use flick_core::ir::memory::{
    Block, Exit, ForeignCallSpec, Instruction, MemorySpan, Operation, Program,
};
#[cfg(not(target_arch = "wasm32"))]
use flick_vm_core::sandbox::{Capability, CapabilitySet};
#[cfg(not(target_arch = "wasm32"))]
use flick_vm_core::{CauseToken, DefectSpec, Error, Heap, Value};

pub use flick_vm_core::NativeHandle;

#[cfg(not(target_arch = "wasm32"))]
#[path = "ffi_layout.rs"]
pub mod layout;

/// Documented defect message raised when C invokes a `FuncRef` trampoline from
/// an OS thread other than the owning VM thread.
#[cfg(not(target_arch = "wasm32"))]
pub const FOREIGN_THREAD_CALLBACK_MESSAGE: &str = "C callback invoked from a foreign OS thread; Flick VM callbacks may only run on the owning VM thread";

/// Reason a native C FFI binding failed at program load time.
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
#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FfiLinkError {
    pub binding: String,
    pub decl_span: Option<MemorySpan>,
    pub kind: FfiLinkErrorKind,
}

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
                "native C binding `{}` requires the `ffi` feature on a native `flick-vm` target",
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

#[cfg(not(target_arch = "wasm32"))]
impl error::Error for FfiLinkError {}

/// Outcome of invoking a Flick `FuncRef` callback from a C trampoline on the owning VM.
#[cfg(not(target_arch = "wasm32"))]
pub enum CallbackOutcome {
    Value(Value),
    Raised(Value),
    Failed(CauseToken),
    Defect(DefectSpec),
    Fault(Error),
}

/// Outcome of a synchronous C `ffi_call` (either returning a value or propagating a callback trap).
#[cfg(not(target_arch = "wasm32"))]
pub enum FfiCallOutcome {
    Value(Value),
    Raised(Value),
    Failed(CauseToken),
    Defect(DefectSpec),
}

/// Callback execution hook implemented by Reference and the Engine VM machines.
#[cfg(not(target_arch = "wasm32"))]
pub trait CallbackInvoker {
    fn heap_mut(&mut self) -> &mut Heap;
    fn invoke_callback(&mut self, closure: &Value, args: Vec<Value>) -> CallbackOutcome;

    /// The address of the bytes the caller lends in place of the `index`-th
    /// C argument (a `Bytes` parameter, or a struct passed by `pointer` in
    /// its C layout), valid until the call returns; the argument value is
    /// then a placeholder.
    fn lent_bytes(&self, _index: usize) -> Option<usize> {
        None
    }

    /// Counts `n` values copied to cross the C boundary.
    fn record_copies(&mut self, _n: u64) {}
}

/// Concrete linked native-library backend implemented by `flick-vm-host`.
#[cfg(not(target_arch = "wasm32"))]
pub trait LinkedFfiBackend: fmt::Debug + Send + Sync {
    fn len(&self) -> usize;
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
    fn merge(&self, other: &dyn LinkedFfiBackend) -> Arc<dyn LinkedFfiBackend>;
    fn call(
        &self,
        spec: &ForeignCallSpec,
        args: &[Value],
        invoker: &mut dyn CallbackInvoker,
    ) -> Result<FfiCallOutcome, Error>;
    fn as_any(&self) -> &dyn Any;
}

/// Load-time native C library linker implemented by `flick-vm-host`.
#[cfg(not(target_arch = "wasm32"))]
pub trait FfiLinker: fmt::Debug + Send + Sync {
    fn link_specs(
        &self,
        specs: &[&ForeignCallSpec],
        capabilities: CapabilitySet,
    ) -> Result<LinkedFfi, FfiLinkError>;
}

/// Pre-linked native C dynamic libraries and resolved symbols for one VM program.
#[derive(Debug, Clone, Default)]
pub struct LinkedFfi {
    #[cfg(not(target_arch = "wasm32"))]
    inner: Option<Arc<dyn LinkedFfiBackend>>,
}

impl LinkedFfi {
    #[must_use]
    pub fn empty() -> Self {
        Self::default()
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[must_use]
    pub fn from_backend(backend: Arc<dyn LinkedFfiBackend>) -> Self {
        Self {
            inner: Some(backend),
        }
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.inner.as_ref().is_none_or(|b| b.is_empty())
        }
        #[cfg(target_arch = "wasm32")]
        {
            true
        }
    }

    #[must_use]
    pub fn len(&self) -> usize {
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.inner.as_ref().map_or(0, |b| b.len())
        }
        #[cfg(target_arch = "wasm32")]
        {
            0
        }
    }

    /// Merges newly linked C symbols from `other` into `self`.
    pub fn extend(&mut self, other: &Self) {
        #[cfg(not(target_arch = "wasm32"))]
        {
            let Some(other_inner) = other.inner.as_ref() else {
                return;
            };
            if other_inner.is_empty() {
                return;
            }
            match &self.inner {
                Some(cur) => {
                    self.inner = Some(cur.merge(other_inner.as_ref()));
                }
                None => {
                    self.inner = Some(Arc::clone(other_inner));
                }
            }
        }
        #[cfg(target_arch = "wasm32")]
        let _ = other;
    }

    /// Invokes a pre-linked native C symbol with `args`.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn call(
        &self,
        spec: &ForeignCallSpec,
        args: &[Value],
        invoker: &mut dyn CallbackInvoker,
    ) -> Result<FfiCallOutcome, Error> {
        let Some(_abi) = spec.native_abi.as_ref() else {
            return Err(Error::NativeFfi(format!(
                "foreign binding `{}.{}` has no native C ABI",
                spec.module, spec.name
            )));
        };
        let Some(inner) = self.inner.as_ref() else {
            return Err(Error::NativeFfi(format!(
                "native C binding `{}.{}` requires the `ffi` feature on a native `flick-vm` target",
                spec.module, spec.name
            )));
        };
        inner.call(spec, args, invoker)
    }
}

/// Collects all native C [`ForeignCallSpec`] nodes from `program`.
#[cfg(not(target_arch = "wasm32"))]
#[must_use]
pub fn collect_program_native_specs(program: &Program) -> Vec<&ForeignCallSpec> {
    fn walk<'a>(block: &'a Block, out: &mut Vec<&'a ForeignCallSpec>) {
        for inst in &block.instructions {
            if let Instruction::Let {
                value: Operation::ForeignCall { spec, .. },
                ..
            } = inst
                && spec.native_abi.is_some()
            {
                out.push(spec.as_ref());
            }
        }
        if let Exit::Branch { then_, else_, .. } = &block.exit {
            walk(then_, out);
            walk(else_, out);
        }
    }
    let mut specs = Vec::new();
    for func in program.functions.values() {
        walk(&func.body, &mut specs);
    }
    specs
}

/// Returns the human-readable binding label for a [`ForeignCallSpec`].
#[cfg(not(target_arch = "wasm32"))]
#[must_use]
pub fn binding_label(spec: &ForeignCallSpec) -> String {
    let item_name = spec
        .native_abi
        .as_ref()
        .map_or(spec.name.as_str(), |abi| abi.flick_name.as_str());
    if spec.module.is_empty() {
        item_name.to_owned()
    } else {
        format!("{}.{item_name}", spec.module)
    }
}

/// Default stub linker used when native C FFI is disabled or unavailable.
#[cfg(not(target_arch = "wasm32"))]
pub fn link_specs_unsupported<'a>(
    specs: impl IntoIterator<Item = &'a ForeignCallSpec>,
    capabilities: CapabilitySet,
) -> Result<LinkedFfi, FfiLinkError> {
    let specs: Vec<&'a ForeignCallSpec> = specs
        .into_iter()
        .filter(|s| s.native_abi.is_some())
        .collect();
    if specs.is_empty() {
        return Ok(LinkedFfi::empty());
    }
    let first = specs[0];
    if !capabilities.contains(Capability::Ffi) {
        return Err(FfiLinkError {
            binding: binding_label(first),
            decl_span: first.decl_span,
            kind: FfiLinkErrorKind::CapabilityDenied,
        });
    }
    Err(FfiLinkError {
        binding: binding_label(first),
        decl_span: first.decl_span,
        kind: FfiLinkErrorKind::UnsupportedTarget,
    })
}

/// Links `specs` using `linker` when provided, or rejects native C bindings cleanly.
#[cfg(not(target_arch = "wasm32"))]
pub fn link_specs_with(
    specs: &[ForeignCallSpec],
    capabilities: CapabilitySet,
    linker: Option<&dyn FfiLinker>,
) -> Result<LinkedFfi, FfiLinkError> {
    let native_specs: Vec<&ForeignCallSpec> =
        specs.iter().filter(|s| s.native_abi.is_some()).collect();
    if let Some(linker) = linker {
        linker.link_specs(&native_specs, capabilities)
    } else {
        link_specs_unsupported(native_specs, capabilities)
    }
}

/// Links `program` using `linker` when provided, or rejects native C bindings cleanly.
#[cfg(not(target_arch = "wasm32"))]
pub fn link_program_with(
    program: &Program,
    capabilities: CapabilitySet,
    linker: Option<&dyn FfiLinker>,
) -> Result<LinkedFfi, FfiLinkError> {
    let specs = collect_program_native_specs(program);
    if let Some(linker) = linker {
        linker.link_specs(&specs, capabilities)
    } else {
        link_specs_unsupported(specs, capabilities)
    }
}
