//! Native Rust host services shared across all Flick VM tiers.
//!
//! Supports both [`HostMode::Deterministic`] (for `flick-model` reference
//! runs) and [`HostMode::LiveOs`] (real OS console, clock, randomness,
//! environment, arguments, files, filesystem, and child processes).

mod clock;
mod console;
mod env;
mod error_format;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
mod error_map;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
mod fs;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
mod fs_handle;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
mod fs_ops;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
mod fs_stat;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
mod http;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
mod http_net;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
pub(crate) mod http_parse;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
mod http_route;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
pub(crate) mod http_server;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
pub(crate) mod http_values;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
mod http_worker;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
mod process;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
mod process_cmd;
mod random;
#[cfg(all(feature = "sqlite", not(target_arch = "wasm32")))]
mod sqlite;
mod sqlite_error;
#[cfg(all(feature = "sqlite", not(target_arch = "wasm32")))]
mod sqlite_values;

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::collections::{BTreeMap, BTreeSet};
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::fs as std_fs;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::path::PathBuf;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::time::Instant;

use flick_core::ir::memory::{HostPrimitive, HostServiceIntrinsic};

#[cfg(all(
    feature = "native-host",
    not(feature = "http"),
    not(target_arch = "wasm32")
))]
use crate::reference::ClosureParts;
use crate::reference::{Error, Heap, Value};
use crate::sandbox::{
    required_capability_for_host_primitive, required_capability_for_host_service,
};

use super::hooks::VmHooks;
use super::primitives::IsaacRng;
pub use error_format::{format_uncaught_cause, format_uncaught_raised};
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use fs_handle::FsFileEntry;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
use std::sync::Arc;

#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
use http::{HttpConnEntry, HttpServerEntry};
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
use http_server::CallbackFactory;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use process::ProcessEntry;
#[cfg(all(feature = "sqlite", not(target_arch = "wasm32")))]
use sqlite::SqliteEntry;

/// The deterministic wall clock, in milliseconds since the epoch: 2025-06-15T17:46:40Z.
pub const MILLIS: f64 = 1_750_000_000_000.0;

/// The deterministic wall clock in nanoseconds, [`MILLIS`] exactly.
pub const NANOS: i64 = 1_750_000_000_000_000_000;

/// The deterministic monotonic clock, in nanoseconds.
pub const MONOTONIC_NANOS: i64 = 0;

/// Every deterministic draw of `Host.Random.next`, in [0, 1).
pub const DRAW: f64 = 0.5;

/// Selects how host services behave during VM execution.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum HostMode {
    /// Deterministic reference-model host: fixed clock/draw, empty env/vars/args.
    #[default]
    Deterministic,
    /// Live OS process environment, clocks, randomness, filesystem, and child processes.
    LiveOs,
}

/// Execution-owned table of live OS resources (open file handles, scoped temp
/// paths, child processes, monotonic clock anchor, and OS-seeded PRNG state).
///
/// Scoped resources are released deterministically by `Scope` finalizers; any
/// resources still present on abnormal termination (such as fuel exhaustion)
/// are cleaned up in [`Drop`].
#[derive(Debug)]
pub struct HostServices {
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    next_handle: i64,
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub(crate) files: BTreeMap<i64, std_fs::File>,
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub(crate) fs_files: BTreeMap<i64, FsFileEntry>,
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub(crate) scoped_temps: BTreeSet<PathBuf>,
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub(crate) processes: BTreeMap<i64, ProcessEntry>,
    #[cfg(all(feature = "http", not(target_arch = "wasm32")))]
    pub(crate) http_servers: BTreeMap<i64, HttpServerEntry>,
    #[cfg(all(feature = "http", not(target_arch = "wasm32")))]
    pub(crate) http_conns: BTreeMap<i64, HttpConnEntry>,
    /// The workers' callbacks of the server the next `HttpBind` starts.
    #[cfg(all(feature = "http", not(target_arch = "wasm32")))]
    pub(crate) http_callbacks: Option<Arc<dyn CallbackFactory>>,
    #[cfg(all(feature = "sqlite", not(target_arch = "wasm32")))]
    pub(crate) sqlite: BTreeMap<i64, SqliteEntry>,
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub(crate) monotonic_start: Instant,
    pub(crate) os_rng: Option<IsaacRng>,
}

impl Default for HostServices {
    fn default() -> Self {
        Self::new()
    }
}

impl HostServices {
    pub fn new() -> Self {
        Self {
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            next_handle: 1,
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            files: BTreeMap::new(),
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            fs_files: BTreeMap::new(),
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            scoped_temps: BTreeSet::new(),
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            processes: BTreeMap::new(),
            #[cfg(all(feature = "http", not(target_arch = "wasm32")))]
            http_servers: BTreeMap::new(),
            #[cfg(all(feature = "http", not(target_arch = "wasm32")))]
            http_conns: BTreeMap::new(),
            #[cfg(all(feature = "http", not(target_arch = "wasm32")))]
            http_callbacks: None,
            #[cfg(all(feature = "sqlite", not(target_arch = "wasm32")))]
            sqlite: BTreeMap::new(),
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            monotonic_start: Instant::now(),
            os_rng: None,
        }
    }

    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub(crate) fn alloc_handle(&mut self) -> i64 {
        let id = self.next_handle;
        self.next_handle = self.next_handle.wrapping_add(1);
        id
    }

    /// Returns the number of currently live native OS handles (open files,
    /// filesystem file handles, scoped temp paths, child processes, HTTP
    /// sockets, and SQLite connections).
    #[must_use]
    pub fn live_handle_count(&self) -> usize {
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        {
            let base = self.files.len()
                + self.fs_files.len()
                + self.scoped_temps.len()
                + self.processes.len();
            #[cfg(feature = "sqlite")]
            let base = base + self.sqlite.len();
            #[cfg(feature = "http")]
            {
                base + self.http_servers.len() + self.http_conns.len()
            }
            #[cfg(not(feature = "http"))]
            {
                base
            }
        }
        #[cfg(not(all(feature = "native-host", not(target_arch = "wasm32"))))]
        {
            0
        }
    }

    /// Summarizes currently open native OS resources as `(name, kind, reason)`
    /// tuples so `:image save` can report handles that are omitted from `.fvm`
    /// snapshots and reopened on restart.
    #[must_use]
    pub fn active_resource_summaries(&self) -> Vec<(String, String, String)> {
        #[cfg(not(all(
            any(feature = "http", feature = "native-host"),
            not(target_arch = "wasm32")
        )))]
        {
            let _ = self;
            Vec::new()
        }
        #[cfg(all(
            any(feature = "http", feature = "native-host"),
            not(target_arch = "wasm32")
        ))]
        {
            let mut out = Vec::new();
            #[cfg(feature = "http")]
            for entry in self.http_servers.values() {
                out.push((
                    format!("http://{}", entry.local_addr()),
                    "Http.Server.listener".to_owned(),
                    "active TCP listener is not serialized; reopens on restart".to_owned(),
                ));
            }
            #[cfg(feature = "native-host")]
            {
                for id in self.files.keys().chain(self.fs_files.keys()) {
                    out.push((
                        format!("file#{id}"),
                        "Host.File.handle".to_owned(),
                        "open OS file handle is not serialized".to_owned(),
                    ));
                }
                for id in self.processes.keys() {
                    out.push((
                        format!("process#{id}"),
                        "Host.Process.handle".to_owned(),
                        "live child process handle is not serialized".to_owned(),
                    ));
                }
                #[cfg(feature = "sqlite")]
                for id in self.sqlite.keys() {
                    out.push((
                        format!("sqlite#{id}"),
                        "Vm.Sqlite.Connection".to_owned(),
                        "open SQLite connection is not serialized".to_owned(),
                    ));
                }
            }
            out
        }
    }
}

/// Without the `http` feature no server holds a handler.
#[cfg(not(all(feature = "http", not(target_arch = "wasm32"))))]
impl HostServices {
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    #[expect(
        clippy::unused_self,
        clippy::unnecessary_wraps,
        reason = "the same signature as with the `http` feature"
    )]
    pub(crate) fn relink_http_handlers(
        &mut self,
        _heap: &mut Heap,
        _relinks: &[(ClosureParts, Value)],
    ) -> Result<(), Error> {
        Ok(())
    }

    #[expect(
        clippy::unused_self,
        reason = "the same signature as with the `http` feature"
    )]
    pub(crate) fn take_http_handlers(&mut self, _roots: &mut Vec<Value>) {}
}

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
impl Drop for HostServices {
    fn drop(&mut self) {
        self.files.clear();
        self.fs_files.clear();
        #[cfg(feature = "sqlite")]
        self.sqlite.clear();
        #[cfg(feature = "http")]
        {
            self.http_conns.clear();
            self.http_servers.clear();
        }
        for proc in self.processes.values_mut() {
            proc.force_terminate();
        }
        self.processes.clear();
        let temps: Vec<PathBuf> = self.scoped_temps.iter().cloned().collect();
        self.scoped_temps.clear();
        for path in temps {
            let _ = std_fs::remove_dir_all(&path).or_else(|_| std_fs::remove_file(&path));
        }
    }
}

pub(crate) fn run_with_hooks(
    heap: &mut Heap,
    primitive: HostPrimitive,
    value: &Value,
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    if let Some((capability, binding)) = required_capability_for_host_primitive(primitive)
        && !hooks.capabilities().contains(capability)
    {
        return Err(Error::CapabilityDenied {
            capability,
            binding: binding.to_owned(),
        });
    }
    match primitive {
        HostPrimitive::StderrLine => console::stderr_line(heap, value, hooks),
        HostPrimitive::StdoutWrite => console::stdout_write(heap, value, hooks),
        HostPrimitive::Env => env::get_env(heap, value, hooks),
        HostPrimitive::Vars => env::list_vars(heap, hooks),
        HostPrimitive::Args => env::list_args(heap, hooks),
        HostPrimitive::CurrentTimeMillis => Ok(clock::current_time_millis(hooks)),
        HostPrimitive::CurrentTimeNanos => clock::current_time_nanos(heap, hooks),
        HostPrimitive::MonotonicTimeNanos => clock::monotonic_time_nanos(heap, hooks),
        HostPrimitive::RandomNext => Ok(Value::Float(random::next(hooks))),
        HostPrimitive::ProcessSpawn => {
            if hooks.host_mode() == HostMode::Deterministic {
                Err(Error::UnsupportedOperation("a child process"))
            } else {
                #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
                {
                    process::spawn(heap, value, hooks)
                }
                #[cfg(not(all(feature = "native-host", not(target_arch = "wasm32"))))]
                {
                    Err(Error::UnsupportedOperation("a child process"))
                }
            }
        }
    }
}

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
pub(crate) fn run_service_with_hooks(
    heap: &mut Heap,
    op: HostServiceIntrinsic,
    args: &[Value],
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    use HostServiceIntrinsic as H;
    heap.admit_values(args)?;
    if let Some((capability, binding)) = required_capability_for_host_service(op)
        && !hooks.capabilities().contains(capability)
    {
        return Err(Error::CapabilityDenied {
            capability,
            binding,
        });
    }
    match op {
        H::ProcessMake
        | H::ProcessSetCwd
        | H::ProcessSetEnv
        | H::ProcessPrefix
        | H::ProcessPipeTo
        | H::ProcessSetStdin
        | H::ProcessInheritOutput
        | H::ProcessSpawn
        | H::ProcessClose
        | H::ProcessPid
        | H::ProcessWait
        | H::ProcessIsRunning
        | H::ProcessKill
        | H::ProcessKillWith
        | H::ProcessReadStdout
        | H::ProcessReadStderr
        | H::ProcessOutputString
        | H::ProcessOutputLines => process::run(heap, op, args, hooks),

        H::FileOpen
        | H::FileClose
        | H::FileReadHandle
        | H::FileRead
        | H::FileWrite
        | H::FsOpen
        | H::FsClose
        | H::FsFileStat
        | H::FsSeek
        | H::FsSync
        | H::FsReadAlloc
        | H::FsFileTruncate
        | H::FsWrite
        | H::FsWriteAll => fs_handle::run(heap, op, args, hooks),

        H::FsCopy
        | H::FsCopyFile
        | H::FsGlob
        | H::FsMakeTempDirectory
        | H::FsMakeTempDirectoryScoped
        | H::FsMakeTempFile
        | H::FsMakeTempFileScoped
        | H::FsRemoveTemp
        | H::FsRemoveTempParent => fs_ops::run(heap, op, args, hooks),

        H::FsAccess
        | H::FsChmod
        | H::FsChown
        | H::FsExists
        | H::FsLink
        | H::FsMakeDirectory
        | H::FsReadDirectory
        | H::FsReadFile
        | H::FsReadFileString
        | H::FsReadLink
        | H::FsRealPath
        | H::FsRemove
        | H::FsRename
        | H::FsStat
        | H::FsSymlink
        | H::FsTruncate
        | H::FsUtimes
        | H::FsWriteFile
        | H::FsWriteFileString => fs::run(heap, op, args, hooks),

        H::HttpBind
        | H::HttpClose
        | H::HttpAccept
        | H::HttpRespond
        | H::HttpRouteMatch
        | H::HttpHandler => {
            #[cfg(feature = "http")]
            {
                http::run(heap, op, args, hooks)
            }
            #[cfg(not(feature = "http"))]
            {
                Err(Error::UnsupportedOperation(
                    "HTTP server support requires building flick-vm with the `http` feature",
                ))
            }
        }

        H::SqliteOpen | H::SqliteClose | H::SqliteQuery | H::SqliteExecute => {
            #[cfg(feature = "sqlite")]
            {
                sqlite::run(heap, op, args, hooks)
            }
            #[cfg(not(feature = "sqlite"))]
            {
                sqlite_unavailable(heap, op)
            }
        }
    }
}

/// A runtime without SQLite fails an open with a typed `Unavailable`, so a
/// program learns why; no other operation can be reached without a handle.
#[cfg(not(all(feature = "sqlite", not(target_arch = "wasm32"))))]
fn sqlite_unavailable(heap: &mut Heap, op: HostServiceIntrinsic) -> Result<Value, Error> {
    if op == HostServiceIntrinsic::SqliteOpen {
        sqlite_error::unavailable(heap, sqlite_error::NOT_BUILT)
    } else {
        Err(Error::UnsupportedOperation(
            "SQLite requires building flick-vm with the `sqlite` feature",
        ))
    }
}

#[cfg(not(all(feature = "native-host", not(target_arch = "wasm32"))))]
pub(crate) fn run_service_with_hooks(
    heap: &mut Heap,
    op: HostServiceIntrinsic,
    args: &[Value],
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    heap.admit_values(args)?;
    if let Some((capability, binding)) = required_capability_for_host_service(op)
        && !hooks.capabilities().contains(capability)
    {
        return Err(Error::CapabilityDenied {
            capability,
            binding,
        });
    }
    if matches!(
        op,
        HostServiceIntrinsic::SqliteOpen
            | HostServiceIntrinsic::SqliteClose
            | HostServiceIntrinsic::SqliteQuery
            | HostServiceIntrinsic::SqliteExecute
    ) {
        return sqlite_unavailable(heap, op);
    }
    Err(Error::UnsupportedOperation(
        "host filesystem and process services require native-host",
    ))
}
