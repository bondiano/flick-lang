//! Safe Rust embedding API and host-owned non-blocking scheduler for `flick-vm`.
//!
//! Host applications construct an [`EmbeddedVm`] with a [`crate::sandbox::SandboxConfig`],
//! register synchronous or suspending `"host"` / `"host:<ns>"` callbacks, load
//! `.fvm` module images, look up exported functions with their closed Flick
//! types, and either call them synchronously via [`EmbeddedVm::call`] or drive
//! them cooperatively without blocking via [`EmbeddedVm::start_call`],
//! [`EmbeddedVm::step`], [`EmbeddedVm::run_until_idle`],
//! [`EmbeddedVm::wake_host_task`], and [`EmbeddedVm::fail_host_task`].

pub mod device;
mod error;
mod host;
pub mod int_columns;
mod lease;
mod marshal;
pub mod memory;
#[cfg(feature = "dist-mobile")]
mod mobile;
mod signature;
#[cfg(feature = "dist-mobile")]
mod ui;
mod value;
mod vm;
mod vm_call;

pub use crate::memory_log::MemoryLog;
pub use error::{
    CallHandle, CallOutcome, EmbedError, EmbedStepOutcome, ExportedFunction, HostCallContext,
    HostCallOutcome, HostTaskId,
};
pub use flick_vm_core::{MachineBytes, StorageBytes};
pub use lease::HostLease;
#[cfg(feature = "dist-mobile")]
pub use mobile::{MobileApp, PointerPhase, PointerResult};
pub use signature::same_signature;
#[cfg(feature = "dist-mobile")]
pub use ui::UiApp;
pub use value::EmbedValue;
pub use vm::EmbeddedVm;
