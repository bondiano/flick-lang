//! Optional interactive REPL session contract (`flick:backend/session@0.1.0`)
//! and validated host-side drivers (`open_session`, `emit_phrase`).

pub mod protocol;

use std::collections::BTreeSet;
use std::error;
use std::fmt;

use flick_ir::Program;

use crate::validate::path as output_path;
use crate::{Backend, Diagnostic, Failure, Limits, Severity};

// Generate bindings for the optional `session` world, sharing all core
// types with `crate::bindings` so native and guest records stay identical.
#[allow(clippy::all, clippy::pedantic, missing_docs)]
#[doc(hidden)]
pub mod bindings {
    wit_bindgen::generate!({
        world: "repl-session",
        path: "wit",
        generate_unused_types: true,
        with: {
            "flick:backend/types@0.1.0": crate::bindings::flick::backend::types,
            "flick:command/types@0.1.0": crate::bindings::flick::command::types,
        },
        additional_derives: [serde::Serialize, serde::Deserialize, PartialEq, Eq],
        pub_export_macro: true,
        export_macro_name: "export_session_world",
        default_bindings_module: "flick_backend::session::bindings",
    });
}

pub use bindings::exports::flick::backend::session::{
    PhraseKind, PhraseOutput, PhraseRequest, PriorPhrase, SessionCapability, SessionConfig,
    SessionPlan,
};

/// Optional interactive REPL session operations corresponding to
/// `flick:backend/session@0.1.0`. Implemented separately from [`Backend`] so
/// existing components implementing only `world backend` remain unaffected.
pub trait BackendSession: Backend {
    /// Whether this backend supports interactive REPL sessions (`live`, `replay`, or `none`).
    fn session_capability(&self) -> SessionCapability {
        SessionCapability::None
    }

    /// Produces the launcher plan for starting a REPL session runner.
    fn session_open(&self, config: &SessionConfig) -> Result<SessionPlan, Vec<Diagnostic>> {
        let _ = config;
        Err(vec![Diagnostic {
            code: "P012".into(),
            severity: Severity::Error,
            message: "this backend does not support interactive REPL sessions".into(),
            span: None,
            notes: vec![],
        }])
    }

    /// Emits deterministic chunk artifacts (`live`) or whole session program (`replay`).
    fn session_emit_phrase(
        &self,
        request: &PhraseRequest,
    ) -> Result<PhraseOutput, Vec<Diagnostic>> {
        let _ = request;
        Err(vec![Diagnostic {
            code: "P012".into(),
            severity: Severity::Error,
            message: "this backend does not support interactive REPL sessions".into(),
            span: None,
            notes: vec![],
        }])
    }
}

/// Exports `flick:backend/session@0.1.0` through the [`BackendSession`] value
/// `$backend` alongside the component's `world backend` exports.
#[macro_export]
macro_rules! export_session {
    ($component:ident, $backend:expr) => {
        impl $crate::session::bindings::exports::flick::backend::session::Guest for $component {
            fn capability() -> $crate::session::SessionCapability {
                $crate::session::BackendSession::session_capability(&$backend)
            }
            fn open(
                config: $crate::session::SessionConfig,
            ) -> ::std::result::Result<
                $crate::session::SessionPlan,
                ::std::vec::Vec<$crate::Diagnostic>,
            > {
                $crate::session::BackendSession::session_open(&$backend, &config)
            }
            fn emit_phrase(
                request: $crate::session::PhraseRequest,
            ) -> ::std::result::Result<
                $crate::session::PhraseOutput,
                ::std::vec::Vec<$crate::Diagnostic>,
            > {
                $crate::session::BackendSession::session_emit_phrase(&$backend, &request)
            }
        }
        $crate::session::bindings::export_session_world!($component);
    };
}

/// Errors produced when opening a backend REPL session via [`open_session`].
#[derive(Debug)]
pub enum SessionOpenError {
    /// Backend reported [`SessionCapability::None`] or does not export `session`.
    Unsupported { backend_id: String },
    /// Backend launcher plan requires an incompatible stdio protocol version.
    ProtocolMismatch { host: u32, runner: u32 },
    /// Backend returned diagnostics refusing the session request.
    Rejected(Vec<Diagnostic>),
    /// Plan violated host safety or validation rules.
    Protocol(String),
}

impl fmt::Display for SessionOpenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unsupported { backend_id } => write!(
                f,
                "backend `{backend_id}` does not support interactive REPL sessions (session capability: none)"
            ),
            Self::ProtocolMismatch { host, runner } => write!(
                f,
                "session protocol version mismatch: host version {host}, runner version {runner}"
            ),
            Self::Rejected(diagnostics) => {
                if let Some(first) = diagnostics.first() {
                    write!(f, "backend refused REPL session: {}", first.message)
                } else {
                    f.write_str("backend refused REPL session without diagnostics")
                }
            }
            Self::Protocol(why) => write!(f, "invalid backend session plan: {why}"),
        }
    }
}

impl error::Error for SessionOpenError {}

/// Validates capability, pin, protocol version, and bootstrap artifacts for `open`.
pub fn open_session(
    backend: &dyn BackendSession,
    config: &SessionConfig,
) -> Result<(SessionCapability, SessionPlan), SessionOpenError> {
    let capability = backend.session_capability();
    if capability == SessionCapability::None {
        return Err(SessionOpenError::Unsupported {
            backend_id: config.backend.identity.id.clone(),
        });
    }
    if let Some(pin) = backend.loaded_pin()
        && pin != &config.backend
    {
        return Err(SessionOpenError::Protocol(
            "session config backend pin differs from the loaded component".into(),
        ));
    }
    backend
        .check_cancelled()
        .map_err(SessionOpenError::Rejected)?;
    let plan = backend
        .session_open(config)
        .map_err(SessionOpenError::Rejected)?;
    if plan.command.trim().is_empty() {
        return Err(SessionOpenError::Protocol(
            "session launcher command must not be empty".into(),
        ));
    }
    if plan.protocol_version != config.protocol_version {
        return Err(SessionOpenError::ProtocolMismatch {
            host: config.protocol_version,
            runner: plan.protocol_version,
        });
    }
    validate_artifact_paths(&plan.bootstrap, Limits::default())
        .map_err(SessionOpenError::Protocol)?;
    Ok((capability, plan))
}

/// Validates `request`, invokes `emit-phrase`, validates output artifacts, and
/// optionally verifies determinism by repeating emission and comparing byte-for-byte.
pub fn emit_phrase(
    backend: &dyn BackendSession,
    request: &PhraseRequest,
    verify_determinism: bool,
) -> Result<PhraseOutput, Failure> {
    if let Some(pin) = backend.loaded_pin()
        && pin != &request.backend
    {
        return Err(Failure::Rejected(vec![Diagnostic {
            code: "P013".into(),
            severity: Severity::Error,
            message: format!(
                "backend {}@{}#{} session emit-phrase: request backend pin differs from the loaded component",
                pin.identity.id, pin.identity.version, pin.sha256
            ),
            span: None,
            notes: vec![],
        }]));
    }
    backend.check_cancelled().map_err(Failure::Rejected)?;
    if request.program.len() > Limits::default().request_bytes {
        return Err(Failure::Protocol(
            "session phrase IR exceeds request size limit".into(),
        ));
    }
    Program::from_cbor(&request.program)
        .map_err(|e| Failure::Protocol(format!("invalid session phrase IR CBOR: {e}")))?;

    let first = backend
        .session_emit_phrase(request)
        .map_err(Failure::Rejected)?;
    validate_phrase_output(&first)?;

    if verify_determinism {
        let repeated = backend
            .session_emit_phrase(request)
            .map_err(Failure::Rejected)?;
        validate_phrase_output(&repeated)?;
        if first != repeated {
            return Err(Failure::Unstable);
        }
    }
    Ok(first)
}

fn validate_phrase_output(output: &PhraseOutput) -> Result<(), Failure> {
    if output
        .diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error)
    {
        return Err(Failure::Rejected(output.diagnostics.clone()));
    }
    let limits = Limits::default();
    validate_artifact_paths(&output.artifacts, limits).map_err(Failure::Protocol)?;
    if output.entry_artifact.is_empty() {
        return Err(Failure::Protocol(
            "phrase output entry-artifact must not be empty".into(),
        ));
    }
    if !output
        .artifacts
        .iter()
        .any(|a| a.path == output.entry_artifact)
    {
        return Err(Failure::Protocol(format!(
            "phrase output entry-artifact `{}` is not among emitted artifacts",
            output.entry_artifact
        )));
    }
    Ok(())
}

fn validate_artifact_paths(artifacts: &[crate::Artifact], limits: Limits) -> Result<(), String> {
    let mut paths = BTreeSet::new();
    let mut ids = BTreeSet::new();
    let mut total_bytes: usize = 0;
    for artifact in artifacts {
        if artifact.id.is_empty() || !ids.insert(artifact.id.as_str()) {
            return Err(format!(
                "invalid or duplicate artifact id `{}`",
                artifact.id
            ));
        }
        output_path::insert(&artifact.path, &mut paths, limits)?;
        total_bytes = total_bytes
            .checked_add(artifact.bytes.len())
            .ok_or_else(|| "session artifact size overflow".to_owned())?;
        if total_bytes > limits.result_bytes {
            return Err("session artifacts exceed total output limit".into());
        }
    }
    Ok(())
}
