//! Configuration and secret-free diagnostic events for REPL attach.

use std::fmt;
use std::io::{self, Write as _};
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;

use flick_core::ir::memory::Name;

use crate::sandbox::{CapabilitySet, ResourceLimits, SandboxConfig};

use super::AttachError;

/// Default fuel limit applied to every phrase evaluated over REPL attach so a
/// runaway loop ends cleanly without starving the attached VM process.
pub const DEFAULT_ATTACH_FUEL: u64 = 5_000_000;

/// How long a program stays paused without a command from its controller.
pub const DEFAULT_PAUSE_LIMIT: Duration = Duration::from_mins(5);

/// Transport endpoint requested for an [`super::AttachServer`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AttachAddress {
    /// Owner-only Unix domain socket placed in the process runtime directory.
    UnixAuto,
    /// Owner-only Unix domain socket at an explicit filesystem path.
    UnixPath(PathBuf),
    /// Explicit TCP socket (`host:port`) protected by a startup-generated token file.
    Tcp {
        addr: String,
        token_file: Option<PathBuf>,
    },
}

impl AttachAddress {
    /// Parses an attach endpoint string (`"auto"`, `"/path/to.sock"`, `"unix:///path"`,
    /// `"127.0.0.1:9000"`, `"tcp://127.0.0.1:9000"`, or `"tcp:127.0.0.1:9000"`).
    ///
    /// # Errors
    ///
    /// Returns [`AttachError::InvalidAddress`] when an explicit scheme is empty or malformed,
    /// or when Unix sockets are requested on a non-Unix platform.
    pub fn parse(raw: &str, token_file: Option<PathBuf>) -> Result<Self, AttachError> {
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed == "auto" || trimmed == "unix" {
            if !cfg!(unix) {
                return Err(AttachError::InvalidAddress(
                    "default Unix attach socket requires a Unix platform; pass an explicit TCP `host:port`".to_owned(),
                ));
            }
            return Ok(Self::UnixAuto);
        }
        if let Some(rest) = trimmed
            .strip_prefix("unix://")
            .or_else(|| trimmed.strip_prefix("unix:"))
        {
            if !cfg!(unix) {
                return Err(AttachError::InvalidAddress(
                    "Unix attach sockets are only supported on Unix platforms".to_owned(),
                ));
            }
            if rest.is_empty() {
                return Err(AttachError::InvalidAddress(
                    "empty path after `unix:`".to_owned(),
                ));
            }
            return Ok(Self::UnixPath(PathBuf::from(rest)));
        }
        if let Some(rest) = trimmed
            .strip_prefix("tcp://")
            .or_else(|| trimmed.strip_prefix("tcp:"))
        {
            let rest = rest.trim();
            if rest.is_empty() || !rest.contains(':') {
                return Err(AttachError::InvalidAddress(format!(
                    "expected `host:port` after `tcp:`, got `{trimmed}`"
                )));
            }
            return Ok(Self::Tcp {
                addr: rest.to_owned(),
                token_file,
            });
        }
        let ext = Path::new(trimmed).extension();
        if trimmed.contains('/')
            || trimmed.starts_with('.')
            || ext.is_some_and(|e| e.eq_ignore_ascii_case("sock"))
        {
            if !cfg!(unix) {
                return Err(AttachError::InvalidAddress(
                    "Unix attach sockets are only supported on Unix platforms".to_owned(),
                ));
            }
            return Ok(Self::UnixPath(PathBuf::from(trimmed)));
        }
        if trimmed.contains(':') {
            return Ok(Self::Tcp {
                addr: trimmed.to_owned(),
                token_file,
            });
        }
        if cfg!(unix) {
            Ok(Self::UnixPath(PathBuf::from(trimmed)))
        } else {
            Err(AttachError::InvalidAddress(format!(
                "expected `host:port` TCP address, got `{trimmed}`"
            )))
        }
    }
}

/// Structured attach diagnostic events.
///
/// Variants carry endpoint metadata, peer identifiers, refusal reasons, and
/// swapped symbol names, never authentication tokens or runtime values.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AttachDiagnosticEvent {
    ListeningUnix {
        path: PathBuf,
    },
    ListeningTcp {
        addr: SocketAddr,
        token_file: PathBuf,
    },
    ClientConnected {
        peer: String,
    },
    ClientDisconnected {
        peer: String,
    },
    ConnectionRefused {
        peer: String,
        reason: String,
    },
    HotSwapCommitted {
        bindings: Vec<Name>,
    },
    /// The client may now stop the program.
    ControlTaken,
    ControlEnded {
        reason: String,
    },
    /// The whole program waits at `location`, `Module.fn:42`.
    Paused {
        location: Option<String>,
    },
}

impl fmt::Display for AttachDiagnosticEvent {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ListeningUnix { path } => {
                write!(f, "[flick-attach] listening on unix://{}", path.display())
            }
            Self::ListeningTcp { addr, token_file } => write!(
                f,
                "[flick-attach] listening on tcp://{addr} (token file: {})",
                token_file.display()
            ),
            Self::ClientConnected { peer } => {
                write!(f, "[flick-attach] client connected ({peer})")
            }
            Self::ClientDisconnected { peer } => {
                write!(f, "[flick-attach] client disconnected ({peer})")
            }
            Self::ConnectionRefused { peer, reason } => {
                write!(f, "[flick-attach] connection refused ({peer}): {reason}")
            }
            Self::HotSwapCommitted { bindings } => {
                let names: Vec<String> = bindings
                    .iter()
                    .map(|n| format!("{}.{}", n.module, n.name))
                    .collect();
                write!(f, "[flick-attach] hot swap committed: {}", names.join(", "))
            }
            Self::ControlTaken => f.write_str("[flick-attach] the client controls the program"),
            Self::ControlEnded { reason } => {
                write!(f, "[flick-attach] control ended: {reason}")
            }
            Self::Paused {
                location: Some(location),
            } => write!(f, "[flick-attach] paused at {location}"),
            Self::Paused { location: None } => f.write_str("[flick-attach] paused"),
        }
    }
}

/// Sink receiving secret-free [`AttachDiagnosticEvent`] notifications.
pub trait AttachDiagnosticSink: Send + Sync {
    fn on_event(&self, event: &AttachDiagnosticEvent);
}

/// Default diagnostic sink writing `[flick-attach]` lines to standard error.
#[derive(Debug, Default)]
pub struct StderrDiagnosticSink;

impl AttachDiagnosticSink for StderrDiagnosticSink {
    fn on_event(&self, event: &AttachDiagnosticEvent) {
        let mut err = io::stderr().lock();
        let _ = writeln!(err, "{event}");
    }
}

/// A source file of the program, for breakpoints on its lines.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AttachSource {
    pub module: String,
    /// Its id in the spans of the program.
    pub file: u32,
    pub path: String,
    /// The byte offsets where its lines start, ascending.
    pub starts: Vec<u32>,
    /// The SHA-256 of its text in hexadecimal.
    pub digest: String,
}

/// Explicit opt-in configuration for [`super::AttachServer`].
#[derive(Clone)]
pub struct AttachConfig {
    pub(super) address: AttachAddress,
    pub(super) sandbox: SandboxConfig,
    pub(super) allowed_uid: Option<u32>,
    pub(super) diagnostics: Arc<dyn AttachDiagnosticSink>,
    pub(super) control: bool,
    pause_limit: Duration,
    sources: Vec<AttachSource>,
}

impl fmt::Debug for AttachConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AttachConfig")
            .field("address", &self.address)
            .field("sandbox", &self.sandbox)
            .field("allowed_uid", &self.allowed_uid)
            .field("control", &self.control)
            .field("pause_limit", &self.pause_limit)
            .finish_non_exhaustive()
    }
}

impl AttachConfig {
    /// Creates an [`AttachConfig`] for `address` using [`DEFAULT_ATTACH_FUEL`] and
    /// owner-only authentication.
    #[must_use]
    pub fn new(address: AttachAddress) -> Self {
        let sandbox = SandboxConfig {
            capabilities: CapabilitySet::all(),
            limits: ResourceLimits::unlimited().with_fuel(DEFAULT_ATTACH_FUEL),
        };
        Self {
            address,
            sandbox,
            allowed_uid: None,
            diagnostics: Arc::new(StderrDiagnosticSink),
            control: true,
            pause_limit: DEFAULT_PAUSE_LIMIT,
            sources: Vec::new(),
        }
    }

    /// Creates an [`AttachConfig`] using the default owner-only Unix socket.
    #[must_use]
    pub fn unix_default() -> Self {
        Self::new(AttachAddress::UnixAuto)
    }

    /// Creates an [`AttachConfig`] bound to a Unix domain socket at `path`.
    #[must_use]
    pub fn unix_path(path: impl Into<PathBuf>) -> Self {
        Self::new(AttachAddress::UnixPath(path.into()))
    }

    /// Creates an [`AttachConfig`] bound to an explicit TCP `addr` and optional `token_file`.
    #[must_use]
    pub fn tcp(addr: impl Into<String>, token_file: Option<PathBuf>) -> Self {
        Self::new(AttachAddress::Tcp {
            addr: addr.into(),
            token_file,
        })
    }

    /// Overrides the `#992` [`SandboxConfig`] enforced on attached phrase evaluations
    /// and hot swaps. If `sandbox.limits.fuel` is `None`, [`DEFAULT_ATTACH_FUEL`] is
    /// still applied so attach evaluations always have a finite fuel bound.
    #[must_use]
    pub fn with_sandbox(mut self, mut sandbox: SandboxConfig) -> Self {
        if sandbox.limits.fuel.is_none() {
            sandbox.limits.fuel = Some(DEFAULT_ATTACH_FUEL);
        }
        self.sandbox = sandbox;
        self
    }

    /// Overrides the expected peer effective UID on Unix domain sockets (defaults to
    /// the current process effective UID).
    #[must_use]
    pub const fn with_allowed_uid(mut self, uid: u32) -> Self {
        self.allowed_uid = Some(uid);
        self
    }

    /// Installs a custom [`AttachDiagnosticSink`] for connection and hot-swap logs.
    #[must_use]
    pub fn with_diagnostics(mut self, sink: Arc<dyn AttachDiagnosticSink>) -> Self {
        self.diagnostics = sink;
        self
    }

    /// Whether the client may set breakpoints in `main` and pause it, which
    /// it may by default. [`super::AttachServer::control_switch`] changes it later.
    #[must_use]
    pub const fn with_control(mut self, allowed: bool) -> Self {
        self.control = allowed;
        self
    }

    /// How long `main` stays paused without a command from the client,
    /// [`DEFAULT_PAUSE_LIMIT`] by default; then it runs on by itself.
    #[must_use]
    pub const fn with_pause_limit(mut self, limit: Duration) -> Self {
        self.pause_limit = limit;
        self
    }

    /// The source files of the program, without which a client cannot stop
    /// it at a line or see where it stopped.
    #[must_use]
    pub fn with_sources(mut self, sources: Vec<AttachSource>) -> Self {
        self.sources = sources;
        self
    }

    pub(super) const fn pause_limit(&self) -> Duration {
        self.pause_limit
    }

    pub(super) fn sources(&self) -> &[AttachSource] {
        &self.sources
    }

    /// Returns the configured [`AttachAddress`].
    #[must_use]
    pub const fn address(&self) -> &AttachAddress {
        &self.address
    }

    /// Returns the `#992` [`SandboxConfig`] applied to attach operations.
    #[must_use]
    pub const fn sandbox(&self) -> &SandboxConfig {
        &self.sandbox
    }
}
