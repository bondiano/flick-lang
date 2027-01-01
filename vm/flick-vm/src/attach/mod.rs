//! Authenticated REPL attach server, safe-point execution, and wire protocol for [`crate::session::VmSession`].
//!
//! Attach is disabled by default. Enabling it via [`AttachConfig`] or `flick run --target vm --attach`
//! binds either an owner-only Unix domain socket (verified via `0600` filesystem permissions and
//! kernel peer-UID credentials) or an explicit TCP socket authenticated with a 256-bit random
//! token written to an owner-only `0600` file.
//!
//! The attached client may also claim control of `main`: it sets breakpoints, and `main` waits for
//! it at a stop, but no longer than the client stays and [`AttachConfig::with_pause_limit`] allows.
//!
//! Incoming evaluations and hot swaps are framed with [`flick_core::repl::framing`], verified
//! through `#992`'s CBOR budget, memory-IR, capability, and register-bytecode verifiers, and
//! executed as cooperative tasks at VM safe points under bounded fuel limits.

mod auth;
mod config;
mod control;
mod handler;
mod handler_swap;
mod runner;
mod server;
mod server_conn;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_eval;
#[cfg(test)]
mod tests_runtime;
mod wire;

use std::{error, fmt, io};

pub use auth::default_attach_runtime_dir;
pub use config::{
    AttachAddress, AttachConfig, AttachDiagnosticEvent, AttachDiagnosticSink, AttachSource,
    DEFAULT_ATTACH_FUEL, DEFAULT_PAUSE_LIMIT, StderrDiagnosticSink,
};
pub use control::{ERR_NO_CONTROL, ERR_PROGRAM_ENDED};
pub(crate) use runner::ActiveMainTask;
pub use runner::{AttachBridge, AttachMainOutcome};
pub use server::{AttachServer, BoundAttachEndpoint};
pub use wire::{
    AttachClaimResult, AttachDebugReply, AttachDebugRequest, AttachDescribeResult, AttachEvalKind,
    AttachEvalOutcomeWire, AttachEvalRequest, AttachEvalResponse, AttachGlobalInfo,
    AttachHotSwapRequest, AttachHotSwapResponse, AttachListGlobalsParams, AttachListGlobalsResult,
    AttachMachine, AttachMachineSource, AttachMigrationBatchPayload, AttachModuleInfo,
    AttachRunState, AttachSaveImageRequest, AttachSaveImageResponse, AttachShowValueRequest,
    AttachShowValueResponse, AttachSkippedResource, AttachStateMigrationPayload, AttachSwapPayload,
    PROTOCOL_VERSION, decode_bytes_b64, decode_cbor_b64, encode_bytes_b64, encode_cbor_b64,
    hash_to_hex, prepare_client_bytecode,
};

/// Errors raised while configuring, binding, authenticating, or servicing REPL attach.
#[derive(Debug)]
pub enum AttachError {
    /// Invalid attach address or configuration parameter.
    InvalidAddress(String),
    /// Underlying socket, filesystem, or CSPRNG failure.
    Io(io::Error),
    /// Framing, CBOR, or protocol version mismatch.
    Protocol(String),
}

impl fmt::Display for AttachError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidAddress(msg) => write!(f, "invalid attach address: {msg}"),
            Self::Io(err) => write!(f, "attach I/O error: {err}"),
            Self::Protocol(msg) => write!(f, "attach protocol error: {msg}"),
        }
    }
}

impl error::Error for AttachError {
    fn source(&self) -> Option<&(dyn error::Error + 'static)> {
        match self {
            Self::Io(err) => Some(err),
            Self::InvalidAddress(_) | Self::Protocol(_) => None,
        }
    }
}

impl From<io::Error> for AttachError {
    fn from(err: io::Error) -> Self {
        Self::Io(err)
    }
}
