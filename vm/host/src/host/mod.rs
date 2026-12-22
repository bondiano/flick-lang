//! Native OS host services for the Flick VM (`console`, `clock`, `env`,
//! `random`, `fs`, `process`, optional `http`, optional `sqlite`).

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
mod clock;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
mod console;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
mod env;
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
#[cfg(all(feature = "graphics", not(target_arch = "wasm32")))]
mod gpu;
#[cfg(all(feature = "graphics", not(target_arch = "wasm32")))]
use flick_vm_stdlib::host::graphics_error;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
mod http;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
mod http_net;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
pub(crate) mod http_parse;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
mod http_route;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
pub mod http_server;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
pub(crate) mod http_values;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
mod http_worker;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
mod process;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
mod process_cmd;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
mod random;
#[cfg(all(feature = "sqlite", not(target_arch = "wasm32")))]
mod sqlite;
#[cfg(all(feature = "sqlite", not(target_arch = "wasm32")))]
mod sqlite_values;
#[cfg(all(feature = "window", not(target_arch = "wasm32")))]
pub mod window;

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::any::Any;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::collections::{BTreeMap, BTreeSet};
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::fs as std_fs;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::path::PathBuf;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
use std::sync::Arc;

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use flick_core::ir::memory::{HostPrimitive, HostServiceIntrinsic};
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use flick_vm_core::ClosureParts;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use flick_vm_core::sandbox::required_capability_for_host_primitive;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use flick_vm_core::{Error, Heap, Value};
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
use flick_vm_stdlib::HostServices;
#[cfg(all(
    feature = "native-host",
    not(feature = "window"),
    not(target_arch = "wasm32")
))]
use flick_vm_stdlib::host::run_service_pure;
#[cfg(all(
    feature = "native-host",
    not(feature = "sqlite"),
    not(target_arch = "wasm32")
))]
use flick_vm_stdlib::host::sqlite_error;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use flick_vm_stdlib::host::{NativeHostOps, NativeHostState, validate_service};
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use flick_vm_stdlib::{HostMode, VmHooks};

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use fs_handle::FsFileEntry;
#[cfg(all(feature = "graphics", not(target_arch = "wasm32")))]
use gpu::run as run_gpu;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
use http::{HttpConnEntry, HttpServerEntry};
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
use http_server::CallbackFactory;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use process::ProcessEntry;
#[cfg(all(feature = "sqlite", not(target_arch = "wasm32")))]
use sqlite::SqliteEntry;
#[cfg(all(
    feature = "native-host",
    not(feature = "graphics"),
    not(target_arch = "wasm32")
))]
use unavailable as run_gpu;
#[cfg(all(
    feature = "native-host",
    not(feature = "window"),
    not(target_arch = "wasm32")
))]
use unavailable as run_window;
#[cfg(all(feature = "window", not(target_arch = "wasm32")))]
use window::run as run_window;

pub use flick_vm_stdlib::host::{DRAW, MILLIS, MONOTONIC_NANOS, NANOS};

/// Execution-owned table of live OS resources stored inside [`HostServices`].
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
#[derive(Debug)]
pub(crate) struct NativeHostTable {
    #[cfg(feature = "window")]
    window: Option<window::SessionWindow>,
    #[cfg(feature = "graphics")]
    gpu: gpu::Devices,
    next_handle: i64,
    pub(crate) files: BTreeMap<i64, std_fs::File>,
    pub(crate) fs_files: BTreeMap<i64, FsFileEntry>,
    pub(crate) scoped_temps: BTreeSet<PathBuf>,
    pub(crate) processes: BTreeMap<i64, ProcessEntry>,
    #[cfg(feature = "http")]
    pub(crate) http_servers: BTreeMap<i64, HttpServerEntry>,
    #[cfg(feature = "http")]
    pub(crate) http_conns: BTreeMap<i64, HttpConnEntry>,
    /// The workers' callbacks of the server the next `HttpBind` starts.
    #[cfg(feature = "http")]
    pub(crate) http_callbacks: Option<Arc<dyn CallbackFactory>>,
    #[cfg(feature = "sqlite")]
    pub(crate) sqlite: BTreeMap<i64, SqliteEntry>,
}

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
impl NativeHostTable {
    pub(crate) fn new() -> Self {
        Self {
            #[cfg(feature = "window")]
            window: None,
            #[cfg(feature = "graphics")]
            gpu: gpu::Devices::default(),
            next_handle: 1,
            files: BTreeMap::new(),
            fs_files: BTreeMap::new(),
            scoped_temps: BTreeSet::new(),
            processes: BTreeMap::new(),
            #[cfg(feature = "http")]
            http_servers: BTreeMap::new(),
            #[cfg(feature = "http")]
            http_conns: BTreeMap::new(),
            #[cfg(feature = "http")]
            http_callbacks: None,
            #[cfg(feature = "sqlite")]
            sqlite: BTreeMap::new(),
        }
    }

    pub(crate) fn alloc_handle(&mut self) -> i64 {
        let id = self.next_handle;
        self.next_handle = self.next_handle.wrapping_add(1);
        id
    }
}

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
impl Drop for NativeHostTable {
    fn drop(&mut self) {
        #[cfg(feature = "window")]
        drop(self.window.take());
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

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
impl NativeHostState for NativeHostTable {
    fn live_handle_count(&self) -> usize {
        let base =
            self.files.len() + self.fs_files.len() + self.scoped_temps.len() + self.processes.len();
        #[cfg(feature = "sqlite")]
        let base = base + self.sqlite.len();
        #[cfg(feature = "graphics")]
        let base = base + self.gpu.live_handle_count();
        #[cfg(feature = "window")]
        let base = base
            + self
                .window
                .as_ref()
                .map_or(0, window::SessionWindow::live_handle_count);
        #[cfg(feature = "http")]
        {
            base + self.http_servers.len() + self.http_conns.len()
        }
        #[cfg(not(feature = "http"))]
        {
            base
        }
    }

    fn active_resource_summaries(&self) -> Vec<(String, String, String)> {
        let mut out = Vec::new();
        #[cfg(feature = "graphics")]
        out.extend(self.gpu.active_resource_summaries());
        #[cfg(feature = "window")]
        if let Some(window) = &self.window {
            window.summarize(&mut out);
        }
        #[cfg(feature = "http")]
        for entry in self.http_servers.values() {
            out.push((
                format!("http://{}", entry.local_addr()),
                "Http.Server.listener".to_owned(),
                "active TCP listener is not serialized; reopens on restart".to_owned(),
            ));
        }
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
        out
    }

    fn relink_http_handlers(
        &mut self,
        heap: &mut Heap,
        relinks: &[(ClosureParts, Value)],
    ) -> Result<(), Error> {
        #[cfg(feature = "http")]
        {
            self.relink_http_handlers_inner(heap, relinks)
        }
        #[cfg(not(feature = "http"))]
        {
            let _ = (heap, relinks);
            Ok(())
        }
    }

    fn take_http_handlers(&mut self, roots: &mut Vec<Value>) {
        #[cfg(feature = "http")]
        self.take_http_handlers_inner(roots);
        #[cfg(not(feature = "http"))]
        let _ = roots;
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn as_any_mut(&mut self) -> &mut dyn Any {
        self
    }

    fn enable_gpu_timestamps(&mut self) {
        #[cfg(feature = "graphics")]
        self.gpu.enable_timestamps();
    }

    fn gpu_stats(&self) -> Option<flick_vm_core::GpuRunStats> {
        #[cfg(feature = "graphics")]
        {
            self.gpu.stats_snapshot()
        }
        #[cfg(not(feature = "graphics"))]
        {
            None
        }
    }
}

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
pub(crate) fn table_mut(hooks: &mut dyn VmHooks) -> Option<&mut NativeHostTable> {
    hooks.host_services()?.state_mut::<NativeHostTable>()
}

#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
pub(crate) fn offer_http_callbacks(svc: &mut HostServices, callbacks: Arc<dyn CallbackFactory>) {
    if let Some(table) = svc.state_mut::<NativeHostTable>() {
        table.offer_http_callbacks(callbacks);
    }
}

/// Process-wide native OS host operations dispatcher registered via `flick_vm_host::install`.
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
#[derive(Debug)]
pub(crate) struct NativeHostOpsImpl;

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
pub(crate) static NATIVE_HOST_OPS: NativeHostOpsImpl = NativeHostOpsImpl;

/// Returns the process-wide native host operations dispatcher (used by
/// integration tests that switch between recording and live native hosts).
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
pub fn native_host_ops() -> &'static dyn NativeHostOps {
    &NATIVE_HOST_OPS
}

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
impl NativeHostOps for NativeHostOpsImpl {
    fn new_state(&self) -> Box<dyn NativeHostState> {
        Box::new(NativeHostTable::new())
    }

    fn run_host_primitive(
        &self,
        heap: &mut Heap,
        primitive: HostPrimitive,
        value: &Value,
        hooks: &mut dyn VmHooks,
    ) -> Result<Value, Error> {
        run_with_hooks(heap, primitive, value, hooks)
    }

    fn run_host_service(
        &self,
        heap: &mut Heap,
        op: HostServiceIntrinsic,
        args: &[Value],
        hooks: &mut dyn VmHooks,
    ) -> Result<Value, Error> {
        run_service_with_hooks(heap, op, args, hooks)
    }
}

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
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
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive dispatch table over HostServiceIntrinsic"
)]
pub(crate) fn run_service_with_hooks(
    heap: &mut Heap,
    op: HostServiceIntrinsic,
    args: &[Value],
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    use HostServiceIntrinsic as H;
    validate_service(heap, op, args, hooks.capabilities())?;
    match op {
        H::GraphicsOpen
        | H::GraphicsReady
        | H::GraphicsClose
        | H::GraphicsInfo
        | H::GraphicsQueue
        | H::GraphicsBufferCreate
        | H::GraphicsBufferDestroy
        | H::GraphicsBufferWrite
        | H::GraphicsBufferCopy
        | H::GraphicsBufferRead
        | H::GraphicsTextureCreate
        | H::GraphicsTextureDestroy
        | H::GraphicsTextureWrite
        | H::GraphicsTextureRead
        | H::GraphicsBufferToTexture
        | H::GraphicsTextureToBuffer
        | H::GraphicsTextureViewCreate
        | H::GraphicsTextureViewDestroy
        | H::GraphicsSamplerCreate
        | H::GraphicsSamplerDestroy
        | H::GraphicsReadbackPoll
        | H::GraphicsReadbackCancel
        | H::GraphicsShaderModuleCreate
        | H::GraphicsShaderModuleDestroy
        | H::GraphicsBindGroupLayoutCreate
        | H::GraphicsBindGroupLayoutDestroy
        | H::GraphicsPipelineLayoutCreate
        | H::GraphicsPipelineLayoutDestroy
        | H::GraphicsBindGroupCreate
        | H::GraphicsBindGroupDestroy
        | H::GraphicsRenderPipelineCreate
        | H::GraphicsRenderPipelineDestroy
        | H::GraphicsQueueSubmit
        | H::GraphicsSubmissionPoll
        | H::GraphicsQueueLastSubmission => run_gpu(heap, op, args, hooks),
        H::GraphicsClear
        | H::WindowOpen
        | H::WindowReady
        | H::WindowClose
        | H::WindowSurfaceFormat
        | H::WindowAcquire
        | H::WindowFinish
        | H::WindowAbandon
        | H::InputPoll => run_window(heap, op, args, hooks),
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
        | H::HttpHandler => run_http(heap, op, args, hooks),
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

#[cfg(all(
    feature = "native-host",
    not(feature = "window"),
    not(target_arch = "wasm32")
))]
fn unavailable(
    heap: &mut Heap,
    op: HostServiceIntrinsic,
    _: &[Value],
    _: &mut dyn VmHooks,
) -> Result<Value, Error> {
    run_service_pure(heap, op)
}

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
fn run_http(
    heap: &mut Heap,
    op: HostServiceIntrinsic,
    args: &[Value],
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    #[cfg(feature = "http")]
    {
        http::run(heap, op, args, hooks)
    }
    #[cfg(not(feature = "http"))]
    {
        let _ = (heap, op, args, hooks);
        Err(Error::UnsupportedOperation(
            "HTTP server support requires building flick-vm with the `http` feature",
        ))
    }
}

#[cfg(all(
    feature = "native-host",
    not(feature = "sqlite"),
    not(target_arch = "wasm32")
))]
fn sqlite_unavailable(heap: &mut Heap, op: HostServiceIntrinsic) -> Result<Value, Error> {
    if op == HostServiceIntrinsic::SqliteOpen {
        sqlite_error::unavailable(heap, sqlite_error::NOT_BUILT)
    } else {
        Err(Error::UnsupportedOperation(
            "SQLite requires building flick-vm with the `sqlite` feature",
        ))
    }
}
