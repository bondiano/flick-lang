//! Local compiler session client (`#2553`).
//!
//! Connects to an optional user-private Unix socket; if the session is absent,
//! crashed, timed out, or reports a compiler/environment mismatch, returns
//! `None` so the CLI falls back seamlessly to standalone one-shot execution.

use std::collections::BTreeMap;
use std::env;
use std::ffi::OsString;
use std::path::Path;
#[cfg(all(test, unix))]
use std::path::PathBuf;
use std::process::ExitCode;

use super::{SessionRequest, SessionResponse, SessionStatus, capture_isolation_env};
use crate::toolchain;

#[cfg(unix)]
mod unix_io {
    use std::io::{BufRead, BufReader, Write};
    use std::os::unix::net::UnixStream;
    use std::path::Path;
    use std::time::Duration;

    use super::{SessionRequest, SessionResponse};

    const IO_TIMEOUT: Duration = Duration::from_secs(120);

    pub(super) fn round_trip(
        socket: &Path,
        request: &SessionRequest,
    ) -> Result<SessionResponse, String> {
        let mut stream = UnixStream::connect(socket).map_err(|e| e.to_string())?;
        let _ = stream.set_read_timeout(Some(IO_TIMEOUT));
        let _ = stream.set_write_timeout(Some(IO_TIMEOUT));
        let mut line = serde_json::to_string(request).map_err(|e| e.to_string())?;
        line.push('\n');
        stream
            .write_all(line.as_bytes())
            .map_err(|e| e.to_string())?;
        stream.flush().map_err(|e| e.to_string())?;
        let mut reader = BufReader::new(stream);
        let mut reply = String::new();
        let n = reader.read_line(&mut reply).map_err(|e| e.to_string())?;
        if n == 0 {
            return Err("session closed connection before replying".to_owned());
        }
        serde_json::from_str(&reply).map_err(|e| e.to_string())
    }
}

#[cfg(not(unix))]
mod unix_io {
    use std::path::Path;

    use super::{SessionRequest, SessionResponse};

    pub(super) fn round_trip(
        _socket: &Path,
        _request: &SessionRequest,
    ) -> Result<SessionResponse, String> {
        Err("local compiler sessions require Unix domain sockets".to_owned())
    }
}

/// Strips `--session <path>` / `--session=<path>` from `raw_argv` before
/// forwarding so the session server never recurses into client dispatch.
fn strip_session_flag(raw_argv: &[OsString]) -> Vec<String> {
    let mut out = Vec::with_capacity(raw_argv.len());
    let mut skip_next = false;
    for arg in raw_argv {
        let text = arg.to_string_lossy();
        if skip_next {
            skip_next = false;
            continue;
        }
        if text == "--session" {
            skip_next = true;
            continue;
        }
        if text.starts_with("--session=") {
            continue;
        }
        out.push(text.into_owned());
    }
    out
}

/// Attempts to run `raw_argv` on the local compiler session at `socket`.
/// Returns `Some(exit_code)` when handled by the session, or `None` to fall
/// back cleanly to standalone one-shot CLI execution.
pub(crate) fn try_execute(socket: &Path, raw_argv: &[OsString]) -> Option<ExitCode> {
    let fingerprint = toolchain::fingerprint()?;
    let cwd = env::current_dir().ok()?;
    let request = SessionRequest::Run {
        fingerprint,
        cwd,
        argv: strip_session_flag(raw_argv),
        env: capture_isolation_env(),
        overlays: BTreeMap::new(),
    };
    let response = unix_io::round_trip(socket, &request).ok()?;
    match response {
        SessionResponse::Completed {
            exit_code,
            stdout,
            stderr,
            ..
        } => {
            if !stdout.is_empty() {
                print!("{stdout}");
            }
            if !stderr.is_empty() {
                eprint!("{stderr}");
            }
            Some(ExitCode::from(exit_code))
        }
        SessionResponse::Incompatible { .. }
        | SessionResponse::Status(_)
        | SessionResponse::Stopped => None,
    }
}

/// Runs a `check` or `build` request with explicit `cwd`, `argv`, and optional
/// unsaved editor `overlays`, returning the raw [`SessionResponse`].
#[cfg(all(test, unix))]
pub(crate) fn run_with_overlays(
    socket: &Path,
    cwd: PathBuf,
    argv: Vec<String>,
    overlays: BTreeMap<PathBuf, String>,
) -> Result<SessionResponse, String> {
    let fingerprint = toolchain::fingerprint().ok_or("missing toolchain fingerprint")?;
    let request = SessionRequest::Run {
        fingerprint,
        cwd,
        argv,
        env: capture_isolation_env(),
        overlays,
    };
    unix_io::round_trip(socket, &request)
}

/// Queries status telemetry from a running local compiler session.
pub(crate) fn status(socket: &Path) -> Result<SessionStatus, String> {
    let fingerprint = toolchain::fingerprint().ok_or("missing toolchain fingerprint")?;
    match unix_io::round_trip(socket, &SessionRequest::Status { fingerprint })? {
        SessionResponse::Status(s) => Ok(s),
        SessionResponse::Incompatible { reason } => Err(reason),
        _ => Err("unexpected response from compiler session".to_owned()),
    }
}

/// Requests a graceful shutdown of a running local compiler session.
pub(crate) fn stop(socket: &Path) -> Result<(), String> {
    let fingerprint = toolchain::fingerprint().ok_or("missing toolchain fingerprint")?;
    match unix_io::round_trip(socket, &SessionRequest::Stop { fingerprint })? {
        SessionResponse::Stopped => Ok(()),
        SessionResponse::Incompatible { reason } => Err(reason),
        _ => Err("unexpected response from compiler session".to_owned()),
    }
}
