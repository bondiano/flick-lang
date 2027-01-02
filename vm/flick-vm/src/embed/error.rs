//! Public error, task-handle, export-descriptor, and outcome types for [`super::EmbeddedVm`].

use std::{error, fmt};

use flick_core::types::Type;

use super::EmbedValue;
use crate::image::ImageError;
use crate::sandbox::{Capability, LimitKind, SandboxError};

/// Opaque identifier for a host-owned async task suspended inside an embedded VM call.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HostTaskId(u64);

impl HostTaskId {
    /// Constructs a [`HostTaskId`] from a raw non-zero integer identifier.
    #[must_use]
    pub const fn new(raw: u64) -> Self {
        Self(raw)
    }

    /// Returns the raw integer value of this task identifier.
    #[must_use]
    pub const fn as_u64(self) -> u64 {
        self.0
    }
}

impl fmt::Display for HostTaskId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "host-task#{}", self.0)
    }
}

/// Handle identifying an in-flight cooperative call started by [`super::EmbeddedVm::start_call`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CallHandle(u64);

impl CallHandle {
    pub(crate) const fn new(raw: u64) -> Self {
        Self(raw)
    }

    /// Returns the raw call sequence identifier.
    #[must_use]
    pub const fn as_u64(self) -> u64 {
        self.0
    }
}

/// Typed descriptor for an exported callable function loaded into [`super::EmbeddedVm`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExportedFunction {
    /// Defining Flick module name (for example `"Game.Score"`).
    pub module: String,
    /// Exported value name inside `module` (for example `"apply_turn"`).
    pub name: String,
    /// Closed Flick type scheme from the loaded image's module interface.
    pub scheme: Type,
    /// Human-readable source rendering of [`Self::scheme`].
    pub display_type: String,
    pub(crate) params: Vec<Type>,
    pub(crate) return_type: Type,
    pub(crate) returns_eff: bool,
}

impl ExportedFunction {
    /// Returns the number of arguments expected when calling this export.
    #[must_use]
    pub const fn arity(&self) -> usize {
        self.params.len()
    }

    /// Returns the closed Flick parameter types in application order.
    #[must_use]
    pub fn param_types(&self) -> &[Type] {
        &self.params
    }

    /// Returns the closed Flick result type (unwrapping `Eff r e a` to `a`).
    #[must_use]
    pub const fn return_type(&self) -> &Type {
        &self.return_type
    }

    /// Returns `true` when this export produces an `Eff` task that the embedder auto-awaits.
    #[must_use]
    pub const fn returns_eff(&self) -> bool {
        self.returns_eff
    }
}

/// Execution context passed to registered host callbacks.
#[derive(Debug)]
pub struct HostCallContext<'a> {
    from: &'a str,
    name: &'a str,
    next_task_id: &'a mut u64,
}

impl<'a> HostCallContext<'a> {
    pub(crate) const fn new(from: &'a str, name: &'a str, next_task_id: &'a mut u64) -> Self {
        Self {
            from,
            name,
            next_task_id,
        }
    }

    /// Returns the host module name of the invoked binding (`"host"` or `"host:<ns>"`).
    #[must_use]
    pub const fn from(&self) -> &str {
        self.from
    }

    /// Returns the host export name of the invoked binding.
    #[must_use]
    pub const fn name(&self) -> &str {
        self.name
    }

    /// Allocates a fresh, monotonically increasing non-zero [`HostTaskId`] for
    /// returning [`HostCallOutcome::Suspend`].
    pub fn next_task_id(&mut self) -> HostTaskId {
        let id = *self.next_task_id;
        *self.next_task_id = self.next_task_id.checked_add(1).unwrap_or(1);
        HostTaskId::new(id)
    }
}

/// Return value of a registered host function callback.
#[derive(Debug, Clone, PartialEq)]
pub enum HostCallOutcome {
    /// Complete the foreign call synchronously with a Flick value.
    Ready(EmbedValue),
    /// Fail the foreign call synchronously with a typed Flick error payload.
    TypedError(EmbedValue),
    /// Park the calling fiber until the host calls [`super::EmbeddedVm::wake_host_task`]
    /// or [`super::EmbeddedVm::fail_host_task`] with the returned [`HostTaskId`].
    Suspend(HostTaskId),
    /// Abort the foreign call with an unrecoverable host defect message.
    Fault(String),
}

/// Terminal outcome of an embedded VM call.
#[derive(Debug, Clone, PartialEq)]
pub enum CallOutcome {
    /// Function returned normally with a typed value.
    Returned(EmbedValue),
    /// Function exited with an unhandled typed Flick error payload.
    TypedError(EmbedValue),
    /// A sandbox resource limit fired and unwound LIFO scope finalizers cleanly.
    LimitExceeded(LimitKind),
    /// Execution attempted an operation requiring a denied sandbox capability.
    CapabilityDenied {
        capability: Capability,
        binding: String,
    },
    /// An unrecoverable VM or host defect stopped execution.
    Fault(String),
}

/// Result of advancing an embedded call via [`super::EmbeddedVm::step`] or
/// [`super::EmbeddedVm::run_until_idle`].
#[derive(Debug, Clone, PartialEq)]
pub enum EmbedStepOutcome {
    /// The fuel slice finished and runnable VM work remains; call `step` again.
    Yielded { fuel_used: u64 },
    /// No fibers are runnable; the VM is parked on host tasks and/or timers
    /// without blocking the host thread.
    Idle {
        pending_host_tasks: Vec<HostTaskId>,
        next_timer_ns: Option<u64>,
    },
    /// The active call reached a terminal [`CallOutcome`].
    Completed(CallOutcome),
}

/// Typed error returned by [`super::EmbeddedVm`] operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EmbedError {
    /// Decoding, verifying, or linking a `.fvm` image failed.
    Image(ImageError),
    /// Reading an image file from disk failed.
    Io(String),
    /// A sandbox policy or verifier check rejected the operation.
    Sandbox(SandboxError),
    /// A required host capability was denied by the active sandbox policy.
    CapabilityDenied {
        capability: Capability,
        binding: String,
    },
    /// A sandbox resource limit (`fuel`, `heap_bytes`, `wall_time_ms`, or
    /// `max_stack_depth`) was exceeded before or during call setup.
    LimitExceeded(LimitKind),
    /// No exported binding `module.name` exists in the loaded images.
    MissingExport { module: String, name: String },
    /// Export `module.name` exists but is not a callable function or `Eff` task.
    NotAFunction {
        module: String,
        name: String,
        actual: String,
    },
    /// A registered host callback's signature disagrees with the image's closed Flick type.
    SignatureMismatch {
        binding: String,
        expected: String,
        actual: String,
    },
    /// A reachable `"host"` / `"host:..."` foreign binding has no registered callback.
    UnboundHostFunction { from: String, name: String },
    /// The program calls `function` of a service the manifest of the host does not name.
    MissingService { service: String, function: String },
    /// The manifest names a service, but the host registered no such function of it.
    IncompleteService { service: String, function: String },
    /// Caller supplied the wrong number of arguments for an exported function.
    ArityMismatch {
        export: String,
        expected: usize,
        actual: usize,
    },
    /// A value crossed the embedder boundary with the wrong Flick type or record shape.
    TypeMismatch {
        context: String,
        expected: String,
        actual: String,
    },
    /// `wake_host_task` / `fail_host_task` named a task ID that is not currently parked.
    UnknownHostTask(HostTaskId),
    /// `complete_lease` named a host operation that ended before, or one of another VM.
    StaleLease,
    /// Invalid host API usage or host-side error (e.g., overlapping calls or bad module name).
    HostError(String),
    /// Underlying counted VM or teardown error.
    Vm(String),
}

impl fmt::Display for EmbedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Image(err) => write!(f, "image error: {err}"),
            Self::Io(msg) => write!(f, "i/o error: {msg}"),
            Self::Sandbox(err) => write!(f, "sandbox error: {err}"),
            Self::CapabilityDenied {
                capability,
                binding,
            } => write!(f, "capability `{capability}` denied for `{binding}`"),
            Self::LimitExceeded(kind) => write!(f, "{kind}"),
            Self::MissingExport { module, name } => {
                write!(f, "missing export `{module}.{name}`")
            }
            Self::NotAFunction {
                module,
                name,
                actual,
            } => write!(
                f,
                "export `{module}.{name}` has type `{actual}`, which is not callable"
            ),
            Self::SignatureMismatch {
                binding,
                expected,
                actual,
            } => write!(
                f,
                "host signature mismatch for `{binding}`: image expects `{expected}`, registered `{actual}`"
            ),
            Self::UnboundHostFunction { from, name } => {
                write!(f, "unbound host function `{from}`.`{name}`")
            }
            Self::MissingService { service, function } => write!(
                f,
                "this host has no service `{service}`, which the program needs for `{function}`"
            ),
            Self::IncompleteService { service, function } => write!(
                f,
                "the manifest names `{service}`, but its function `{function}` is not registered"
            ),
            Self::ArityMismatch {
                export,
                expected,
                actual,
            } => write!(
                f,
                "arity mismatch calling `{export}`: expected {expected} argument(s), got {actual}"
            ),
            Self::TypeMismatch {
                context,
                expected,
                actual,
            } => write!(
                f,
                "type mismatch in {context}: expected `{expected}`, got `{actual}`"
            ),
            Self::UnknownHostTask(id) => write!(f, "unknown pending host task {id}"),
            Self::StaleLease => write!(f, "the host does not work with this lease"),
            Self::HostError(msg) => write!(f, "host error: {msg}"),
            Self::Vm(msg) => write!(f, "vm error: {msg}"),
        }
    }
}

impl error::Error for EmbedError {
    fn source(&self) -> Option<&(dyn error::Error + 'static)> {
        match self {
            Self::Image(err) => Some(err),
            Self::Sandbox(err) => Some(err),
            _ => None,
        }
    }
}

impl From<ImageError> for EmbedError {
    fn from(err: ImageError) -> Self {
        match err {
            ImageError::Sandbox(SandboxError::CapabilityDenied {
                capability,
                binding,
                ..
            }) => Self::CapabilityDenied {
                capability,
                binding,
            },
            ImageError::Sandbox(sandbox) => Self::Sandbox(sandbox),
            other => Self::Image(other),
        }
    }
}

impl From<SandboxError> for EmbedError {
    fn from(err: SandboxError) -> Self {
        match err {
            SandboxError::CapabilityDenied {
                capability,
                binding,
                ..
            } => Self::CapabilityDenied {
                capability,
                binding,
            },
            other => Self::Sandbox(other),
        }
    }
}
