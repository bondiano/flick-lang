//! Optional bounded local compiler session (`#2553`) reusing warm built-ins,
//! compiled backend component images, and per-project disk `ModuleCache`s
//! across `build` and `check` CLI / editor / test clients while keeping
//! standalone one-shot CLI semantics intact when absent or incompatible.

pub(crate) mod client;
pub(crate) mod server;
#[cfg(all(test, unix))]
mod tests;

use std::collections::BTreeMap;
use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use serde::{Deserialize, Serialize};

use crate::args::SessionCommand;

/// Environment variables that affect compiler/backend/cache isolation.
/// A session rejects clients whose isolation environment differs from its own
/// so separate caches, checkouts, or toolchains never bleed across clients.
pub(crate) const ISOLATION_ENV_VARS: &[&str] = &[
    "FLICK_STD_PATH",
    "FLICK_BACKENDS_PATH",
    "FLICK_BACKENDS_INDEX",
    "XDG_CACHE_HOME",
    "FLICK_WASMTIME_CACHE_DIR",
    "FLICK_STORE_DIR",
    "FLICK_MAX_JOBS",
    "CI",
];

/// Captures the current process's isolation-relevant environment variables.
pub(crate) fn capture_isolation_env() -> BTreeMap<String, String> {
    ISOLATION_ENV_VARS
        .iter()
        .filter_map(|&key| env::var(key).ok().map(|val| (key.to_owned(), val)))
        .collect()
}

/// Wire request sent as one JSON line over the local Unix domain socket.
#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "kebab-case")]
pub(crate) enum SessionRequest {
    /// Execute a `build` or `check` CLI invocation in the warm session.
    Run {
        fingerprint: String,
        cwd: PathBuf,
        argv: Vec<String>,
        env: BTreeMap<String, String>,
        #[serde(default)]
        overlays: BTreeMap<PathBuf, String>,
    },
    /// Query live status and memory/cache metrics of the session.
    Status { fingerprint: String },
    /// Ask the session daemon to shut down cleanly.
    Stop { fingerprint: String },
}

/// Wire response returned as one JSON line over the local Unix domain socket.
#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub(crate) enum SessionResponse {
    /// Completed execution; client prints `stderr` (and `stdout`) and exits with `exit_code`.
    Completed {
        exit_code: u8,
        stdout: String,
        stderr: String,
        served_by_session: bool,
    },
    /// Session declined this request (e.g. version or environment mismatch);
    /// client falls back cleanly to standalone one-shot execution.
    Incompatible { reason: String },
    /// Live status snapshot returned for `SessionRequest::Status`.
    Status(SessionStatus),
    /// Graceful shutdown acknowledgement.
    Stopped,
}

/// Live telemetry snapshot of a running local compiler session.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct SessionStatus {
    pub(crate) pid: u32,
    pub(crate) fingerprint: String,
    pub(crate) requests_served: u64,
    pub(crate) cached_projects: usize,
    pub(crate) max_projects: usize,
    pub(crate) idle_secs: u64,
    pub(crate) uptime_ms: u64,
}

/// Dispatches `flick session <serve|status|stop>`.
pub(crate) fn dispatch(cmd: &SessionCommand) -> ExitCode {
    match cmd {
        SessionCommand::Serve {
            socket,
            idle_secs,
            max_projects,
        } => server::serve(socket, *idle_secs, *max_projects),
        SessionCommand::Status { socket } => match client::status(socket) {
            Ok(status) => {
                if let Ok(json) = serde_json::to_string_pretty(&status) {
                    println!("{json}");
                }
                ExitCode::SUCCESS
            }
            Err(why) => {
                eprintln!("flick session status: {why}");
                ExitCode::FAILURE
            }
        },
        SessionCommand::Stop { socket } => match client::stop(socket) {
            Ok(()) => ExitCode::SUCCESS,
            Err(why) => {
                eprintln!("flick session stop: {why}");
                ExitCode::FAILURE
            }
        },
    }
}
