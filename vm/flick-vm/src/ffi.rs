//! In-process native C FFI facade re-exporting ABI types from
//! `flick-vm-stdlib` / `flick-vm-core` and native linking from `flick-vm-host`.

pub use flick_vm_core::NativeHandle;
pub use flick_vm_stdlib::ffi_abi::LinkedFfi;
#[cfg(not(target_arch = "wasm32"))]
pub use flick_vm_stdlib::ffi_abi::{
    CallbackInvoker, CallbackOutcome, FOREIGN_THREAD_CALLBACK_MESSAGE, FfiCallOutcome,
    FfiLinkError, FfiLinkErrorKind, layout,
};

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
pub use flick_vm_host::ffi::{link_program, link_specs};

#[cfg(all(not(feature = "native-host"), not(target_arch = "wasm32")))]
use crate::sandbox::CapabilitySet;
#[cfg(all(not(feature = "native-host"), not(target_arch = "wasm32")))]
use flick_core::ir::memory::{ForeignCallSpec, Program};
#[cfg(all(not(feature = "native-host"), not(target_arch = "wasm32")))]
use flick_vm_stdlib::ffi_abi;

#[cfg(all(not(feature = "native-host"), not(target_arch = "wasm32")))]
pub fn link_program(
    program: &Program,
    capabilities: CapabilitySet,
) -> Result<LinkedFfi, FfiLinkError> {
    ffi_abi::link_program_with(program, capabilities, None)
}

#[cfg(all(not(feature = "native-host"), not(target_arch = "wasm32")))]
pub fn link_specs<'a>(
    specs: impl IntoIterator<Item = &'a ForeignCallSpec>,
    capabilities: CapabilitySet,
) -> Result<LinkedFfi, FfiLinkError> {
    ffi_abi::link_specs_unsupported(specs, capabilities)
}
