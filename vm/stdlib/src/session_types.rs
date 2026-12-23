//! Shared persistent session state types used by Reference, the Engine, and
//! `flick-vm::session`.

use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::{CodeId, Name};
use flick_vm_core::sandbox::SandboxConfig;
use flick_vm_core::{ExecutionReport, Value};

use crate::ffi_abi::LinkedFfi;
use crate::host::HostMode;

/// Calling convention of a session-installed `:handle` closure.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SessionHandlerKind {
    Thunk { returns_task: bool },
    Task { returns_task: bool },
}

/// Reserved synthetic `CodeId`s installed in every session `Program`.
#[derive(Debug, Clone, Copy)]
pub struct SessionSyntheticCodes {
    pub await_task: CodeId,
    pub apply: CodeId,
    pub apply_and_await: CodeId,
}

/// Long-lived heap roots owned by a `VmSession` across phrases.
#[derive(Default)]
pub struct SessionPersistentState {
    pub globals: BTreeMap<Name, Value>,
    pub cells: Vec<Value>,
    pub lazies: Vec<Value>,
    pub native_ffi: LinkedFfi,
    #[cfg(feature = "vm-plugins")]
    pub plugins: Option<Arc<dyn flick_vm_core::PluginInvoker>>,
}

/// Parameters for one phrase/command evaluation step on a persistent session.
pub struct SessionRunSpec<'a> {
    pub entry: &'a Name,
    pub await_task: bool,
    pub root_layer: Option<&'a Value>,
    pub provided_layers: &'a [Value],
    pub handlers: &'a [(Value, SessionHandlerKind)],
    pub fuel: u64,
    pub host_mode: HostMode,
    pub program_args: &'a [String],
    pub external_interrupt: Option<Arc<AtomicBool>>,
    pub synthetic_codes: SessionSyntheticCodes,
    pub sandbox: &'a SandboxConfig,
}

/// Result of advancing a suspended session evaluation by one fuel slice.
pub enum SessionStepStatus {
    Yielded { fuel_used: u64 },
    Finished(ExecutionReport),
}
