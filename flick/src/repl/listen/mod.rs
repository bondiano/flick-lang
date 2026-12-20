//! Local JSON-RPC REPL server (`flick repl --listen`) and client (`--connect`) (`#1023`).
//!
//! Serves one shared REPL session per project root over a `0600` Unix domain socket
//! (or localhost TCP + `0600` random bearer token discovery file on Windows / `--listen tcp`),
//! or directly over `stdio` with LSP-shared `Content-Length` JSON-RPC framing.

mod commands;
pub mod connect;
mod connect_oneshot;
mod connect_stream;
mod handlers;
mod handlers_spans;
pub mod hub;
pub mod phrase;
#[cfg(test)]
mod tests;
pub mod transport;
#[cfg(all(test, feature = "vm"))]
mod watch_tests;
mod watches;

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::{env, fs, io};

use flick_core::project::store;
use sha2::{Digest, Sha256};

use super::engine::ReplEngine;
use super::history::find_project_root;
use super::watch::build_watch_roots;

/// Wire protocol version reported by `describe` and discovery files.
pub const PROTOCOL_VERSION: &str = "flick-repl/0.1";

/// Selected transport target for `--listen` or `--connect`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ListenTarget {
    /// Content-Length JSON-RPC over stdin/stdout (for editors spawning the process).
    Stdio,
    /// Per-project default endpoint (Unix socket in cache dir on Unix, localhost TCP on Windows).
    Auto,
    /// Explicit Unix domain socket path.
    Unix(PathBuf),
    /// Localhost TCP address (e.g. `127.0.0.1:0`) with random bearer token discovery file.
    Tcp(String),
}

/// Parses the optional value of `--listen [TARGET]` or `--connect [TARGET]`.
#[must_use]
pub fn parse_listen_target(raw: &str) -> ListenTarget {
    let trimmed = raw.trim();
    if trimmed.is_empty() || trimmed.eq_ignore_ascii_case("auto") {
        return ListenTarget::Auto;
    }
    if trimmed.eq_ignore_ascii_case("stdio") {
        return ListenTarget::Stdio;
    }
    if trimmed.eq_ignore_ascii_case("tcp") {
        return ListenTarget::Tcp("127.0.0.1:0".to_owned());
    }
    if let Some(addr) = trimmed
        .strip_prefix("tcp://")
        .or_else(|| trimmed.strip_prefix("tcp:"))
    {
        let addr = addr.trim();
        let bind = if addr.is_empty() {
            "127.0.0.1:0".to_owned()
        } else {
            addr.to_owned()
        };
        return ListenTarget::Tcp(bind);
    }
    ListenTarget::Unix(PathBuf::from(trimmed))
}

/// Resolves the canonical project root (or current directory when outside a project).
pub fn resolve_project_root(explicit: Option<&Path>) -> PathBuf {
    let start = explicit
        .map(Path::to_path_buf)
        .or_else(|| env::current_dir().ok())
        .unwrap_or_else(|| PathBuf::from("."));
    let root = find_project_root(&start).unwrap_or(start);
    fs::canonicalize(&root).unwrap_or(root)
}

/// Computes the per-project REPL endpoint directory inside the Flick cache directory.
pub fn project_endpoint_dir() -> PathBuf {
    store::cache_dir()
        .unwrap_or_else(|| env::temp_dir().join("flick"))
        .join("repl")
}

/// Deterministic 16-hex-character key for one canonical project root.
pub fn project_key(project_root: &Path) -> String {
    let mut hasher = Sha256::new();
    hasher.update(project_root.to_string_lossy().as_bytes());
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(16);
    for byte in &digest[..8] {
        let _ = write!(hex, "{byte:02x}");
    }
    hex
}

/// Default Unix domain socket path for `project_root`.
pub fn default_socket_path(project_root: &Path) -> PathBuf {
    project_endpoint_dir().join(format!("session-{}.sock", project_key(project_root)))
}

/// Default TCP discovery/token file path for `project_root`.
pub fn default_discovery_path(project_root: &Path) -> PathBuf {
    project_endpoint_dir().join(format!("session-{}.json", project_key(project_root)))
}

/// Runs `flick repl --listen [TARGET]` serving `engine` over the selected transport.
/// Serves `engine` on `target`; with `watch`, edits under the project and
/// the session's loaded files reload it (`flick repl --listen --watch`).
pub fn serve_listen<E>(
    engine: E,
    target: &ListenTarget,
    project_root: &Path,
    watch: bool,
) -> io::Result<()>
where
    E: ReplEngine + Send + 'static,
{
    // shortcut: the roots are fixed at start, so files a client `:load`s
    // later are not followed; refresh them after each eval if clients need it
    let roots = watch.then(|| build_watch_roots(Some(project_root), engine.tracked_watch_paths()));
    match target {
        ListenTarget::Stdio => transport::serve_stdio(engine, roots),
        ListenTarget::Auto => {
            #[cfg(unix)]
            {
                let sock = default_socket_path(project_root);
                transport::serve_unix(engine, &sock, roots)
            }
            #[cfg(not(unix))]
            {
                let disc = default_discovery_path(project_root);
                transport::serve_tcp(engine, "127.0.0.1:0", &disc, roots)
            }
        }
        ListenTarget::Unix(path) => {
            #[cfg(unix)]
            {
                transport::serve_unix(engine, path, roots)
            }
            #[cfg(not(unix))]
            {
                let _ = (engine, path, roots);
                Err(io::Error::new(
                    io::ErrorKind::Unsupported,
                    "Unix domain sockets are not supported on this platform; use `--listen tcp` or `--listen stdio`",
                ))
            }
        }
        ListenTarget::Tcp(addr) => {
            let disc = default_discovery_path(project_root);
            transport::serve_tcp(engine, addr, &disc, roots)
        }
    }
}
