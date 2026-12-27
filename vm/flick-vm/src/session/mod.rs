//! Persistent in-process VM session for interactive REPL execution.
//!
//! Holds one long-lived [`Heap`], accumulated memory-IR program with monotonic
//! `CodeId` remapping, persistent initialized globals/cells/lazies, `Host.live`
//! root services (`Σ₀`), session-wide `:handle` handlers, `:provide` layers,
//! and background jobs (`:bg`, `:jobs`, `:kill`).

mod debug;
mod debug_frame;
mod eval;
pub use flick_vm_stdlib::format;
mod hotswap;
mod hotswap_init;
#[cfg(test)]
mod hotswap_tests;
mod hotswap_types;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
mod jobs;
#[cfg(not(all(feature = "native-host", not(target_arch = "wasm32"))))]
#[path = "jobs_stub.rs"]
mod jobs;
mod let_bang;
mod measure;
mod migrate;
mod migrate_purity;
#[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
mod plugins;
pub(crate) mod program;
pub(crate) mod program_swap;
mod remap;
mod repl_step;
mod step;
mod stepper;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use flick_core::iface::Interface;
use flick_core::ir::memory::{MemorySpan, Name, Program};
use flick_core::repl::PrintableValue;
use flick_core::types::Type;

pub use crate::debug::{DebugFrame, DebugSnapshot};
pub use crate::engine::{DEFAULT_SAMPLE_INTERVAL, EngineMetrics, ProfileData, ProfileFrame};
pub use debug::DebugOutcome;
use debug::Debugger;
pub use format::{extract_value, render_value};
pub use hotswap_types::{
    AddedBinding, ExecutionTier, HotSwapError, MigratedCellReport, MigrationBatchRequest,
    RegionInvalidator, StateCellSpec, StateMigration, StepEvalOutcome, StepTaskId, SwapBinding,
    SwapDefinitionsRequest, SwapReport,
};
pub use jobs::{JobId, JobInfo, JobStatus, KillOutcome};
pub use measure::{AllocReport, AllocStats, CodeInventory, ProfileReport, TimeReport};
pub use repl_step::ReplStepOutcome;
pub use step::StepOutcome;

use jobs::JobTable;
use migrate::StateCellRecord;
pub(crate) use program::SessionProgram;
use stepper::{CachedPrepared, SuspendedTask};

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use crate::attach::ActiveMainTask;
use crate::engine::native::{ExecutionCounters, NativeRegionCache};

use crate::image::{
    self, HeapInventory, ImageError, LoadReport, SaveSelection, UnloadReport, VmImage,
};
use crate::reference::{
    Error, Heap, HostMode, SessionHandlerKind, SessionPersistentState, Value,
    allocate_execution_id, shutdown_persistent_state,
};
use crate::runtime::Runtime;
use crate::sandbox::{
    Capability, CapabilitySet, LimitKind, ResourceLimits, SandboxConfig, verify_image_bytes,
};
use crate::stdlib::{HostCallbacks, HostFetchRequest, HostFetchResponse};
use step::ActiveEval;

/// Calling convention of a `:handle` closure installed on [`VmSession`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HandlerKind {
    Thunk { returns_task: bool },
    Task { returns_task: bool },
}

impl From<HandlerKind> for SessionHandlerKind {
    fn from(kind: HandlerKind) -> Self {
        match kind {
            HandlerKind::Thunk { returns_task } => Self::Thunk { returns_task },
            HandlerKind::Task { returns_task } => Self::Task { returns_task },
        }
    }
}

/// Structured outcome of evaluating a REPL expression into an
/// engine-independent [`flick_core::repl::PrintableValue`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrintableEvalOutcome {
    Value {
        value: PrintableValue,
        stdout: String,
    },
    Other(EvalOutcome),
}

/// Structured outcome of evaluating a REPL phrase or session command.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvalOutcome {
    Value {
        rendered: String,
        stdout: String,
    },
    Declaration {
        stdout: String,
    },
    TypedError {
        rendered: String,
        stdout: String,
    },
    UnhandledEffect {
        effect: String,
        op: String,
        stdout: String,
    },
    Interrupted {
        stdout: String,
    },
    CapabilityDenied {
        capability: Capability,
        binding: String,
        span: Option<MemorySpan>,
        stdout: String,
    },
    LimitExceeded {
        kind: LimitKind,
        message: String,
        stdout: String,
    },
    Fault {
        message: String,
        stdout: String,
    },
}

pub(crate) struct InstalledHandler {
    pub(crate) global: Name,
    pub(crate) closure: Value,
    pub(crate) kind: HandlerKind,
    pub(crate) handled_effects: Vec<String>,
}

pub(crate) struct InstalledLayer {
    pub(crate) global: Name,
    pub(crate) value: Value,
    pub(crate) provided_services: Vec<String>,
}

/// One live VM REPL session sharing a single counted [`Heap`] across phrases.
pub struct VmSession {
    pub(crate) heap: Heap,
    pub(crate) execution: usize,
    pub(crate) program: SessionProgram,
    pub(crate) persistent: SessionPersistentState,
    pub(crate) modules: BTreeMap<String, Interface>,
    pub(crate) module_declarations: BTreeMap<String, Interface>,
    pub(crate) module_packages: BTreeMap<String, Option<String>>,
    pub(crate) retired_cells: Vec<(String, Value)>,
    pub(crate) retired_lazies: Vec<(String, Value)>,
    pub(crate) root_layer: Option<Value>,
    pub(crate) root_layer_name: Option<Name>,
    pub(crate) layers: Vec<InstalledLayer>,
    pub(crate) handlers: Vec<InstalledHandler>,
    pub(crate) tier: ExecutionTier,
    pub(crate) binding_schemes: BTreeMap<Name, Type>,
    pub(crate) state_cells: BTreeMap<Name, StateCellRecord>,
    pub(crate) engine_cache: BTreeMap<(Name, Option<Name>), CachedPrepared>,
    pub(crate) native_cache: NativeRegionCache,
    pub(crate) last_native_counters: Option<ExecutionCounters>,
    pub(crate) force_region_guard_fail: bool,
    pub(crate) region_invalidators: Vec<Box<dyn RegionInvalidator>>,
    pub(crate) step_tasks: BTreeMap<StepTaskId, SuspendedTask>,
    pub(crate) next_step_task: StepTaskId,
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub(crate) active_main: Option<ActiveMainTask>,
    jobs: JobTable,
    pub(crate) host_mode: HostMode,
    pub(crate) program_args: Vec<String>,
    pub(crate) host_callbacks: Option<Box<dyn HostCallbacks>>,
    active_eval: Option<ActiveEval>,
    debugger: Debugger,
    pub(crate) fuel: u64,
    runtime: Runtime,
    pub(crate) sandbox: SandboxConfig,
    #[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
    pub(crate) vm_plugins: Option<plugins::SessionVmPlugins>,
    shutdown_done: bool,
}

impl Default for VmSession {
    fn default() -> Self {
        Self::new()
    }
}

impl VmSession {
    /// Creates a new live VM session using [`HostMode::LiveOs`] and unrestricted capabilities.
    pub fn new() -> Self {
        Self::with_host_mode(HostMode::LiveOs)
    }

    /// Creates a new live VM session with an explicit [`HostMode`] and unrestricted capabilities.
    pub fn with_host_mode(host_mode: HostMode) -> Self {
        Self::with_sandbox(host_mode, SandboxConfig::unrestricted())
    }

    /// Creates a sandboxed VM session using [`HostMode::LiveOs`] and `sandbox`.
    pub fn sandboxed(sandbox: SandboxConfig) -> Self {
        Self::with_sandbox(HostMode::LiveOs, sandbox)
    }

    /// Creates a live VM session with an explicit [`HostMode`] and [`SandboxConfig`].
    pub fn with_sandbox(host_mode: HostMode, sandbox: SandboxConfig) -> Self {
        crate::ensure_host_installed();
        let fuel = sandbox.limits.fuel.unwrap_or(u64::MAX);
        let native_cache = NativeRegionCache::new();
        let region_invalidators: Vec<Box<dyn RegionInvalidator>> =
            vec![Box::new(native_cache.clone())];
        Self {
            heap: Heap::new(),
            execution: allocate_execution_id(),
            program: SessionProgram::new(),
            persistent: SessionPersistentState::default(),
            modules: BTreeMap::new(),
            module_declarations: BTreeMap::new(),
            module_packages: BTreeMap::new(),
            retired_cells: Vec::new(),
            retired_lazies: Vec::new(),
            root_layer: None,
            root_layer_name: None,
            layers: Vec::new(),
            handlers: Vec::new(),
            tier: ExecutionTier::Reference,
            binding_schemes: BTreeMap::new(),
            state_cells: BTreeMap::new(),
            engine_cache: BTreeMap::new(),
            native_cache,
            last_native_counters: None,
            force_region_guard_fail: false,
            region_invalidators,
            step_tasks: BTreeMap::new(),
            next_step_task: 1,
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            active_main: None,
            jobs: JobTable::new(),
            host_mode,
            program_args: Vec::new(),
            host_callbacks: None,
            active_eval: None,
            debugger: Debugger::default(),
            fuel,
            sandbox,
            runtime: Runtime::compiled(),
            #[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
            vm_plugins: None,
            shutdown_done: false,
        }
    }

    /// Enables or disables forced Wasm guard bailouts in native pure regions
    /// (test hook for verifying transparent bytecode fallback).
    pub fn set_force_region_guard_fail(&mut self, enabled: bool) {
        self.force_region_guard_fail = enabled;
    }

    /// Returns whether native pure regions currently force Wasm guard bailouts.
    #[must_use]
    pub const fn force_region_guard_fail(&self) -> bool {
        self.force_region_guard_fail
    }

    /// Effective service inventory, independent of sandbox grants.
    #[must_use]
    pub const fn runtime(&self) -> Runtime {
        self.runtime
    }

    /// Selects the available runtime services before loading session code.
    pub fn set_runtime(&mut self, runtime: Runtime) {
        self.runtime = runtime;
    }

    /// Links `incoming` into this session's accumulated program without running `main`.
    pub fn load_program(&mut self, incoming: &Program) {
        self.program.load(incoming);
    }

    /// Sets the optional root service layer global (e.g. `Host.live`).
    pub fn set_root_layer_name(&mut self, root: Option<Name>) {
        if self.root_layer_name != root
            && let Some(prev) = self.root_layer.take()
        {
            let _ = self.heap.drop_value(prev);
        }
        self.root_layer_name = root;
    }

    /// Installs or clears embedder-supplied [`HostCallbacks`] (console, clock,
    /// random, env, and optional `fetch`).
    pub fn set_host_callbacks(&mut self, callbacks: Option<Box<dyn HostCallbacks>>) {
        self.host_callbacks = callbacks;
    }

    /// Sets forwarded program arguments (`Host.Arguments.args`).
    pub fn set_program_args(&mut self, args: Vec<String>) {
        self.program_args = args;
    }

    /// Executes a host-provided HTTP fetch through [`HostCallbacks::fetch`],
    /// enforcing [`Capability::Net`] first.
    pub fn host_fetch(&mut self, request: &HostFetchRequest) -> Result<HostFetchResponse, Error> {
        if !self.sandbox.capabilities.contains(Capability::Net) {
            return Err(Error::CapabilityDenied {
                capability: Capability::Net,
                binding: "Host.Net.fetch".to_owned(),
            });
        }
        let Some(cb) = self.host_callbacks.as_deref_mut() else {
            return Err(Error::UnsupportedOperation(
                "host fetch callback not configured",
            ));
        };
        cb.fetch(request).map_err(Error::HostBridge)
    }

    /// Saves the live session directly into encoded `.fvm` image bytes.
    pub fn save_image_bytes(&self, entry: Option<Name>) -> Result<Vec<u8>, ImageError> {
        self.save_image(entry)?.encode()
    }

    /// Verifies, decodes, and links `.fvm` image bytes into this session.
    pub fn load_image_bytes(&mut self, bytes: &[u8]) -> Result<LoadReport, ImageError> {
        let image = verify_image_bytes(bytes)?;
        self.load_image(&image)
    }

    /// Returns the active [`SandboxConfig`] for this session.
    #[must_use]
    pub const fn sandbox(&self) -> &SandboxConfig {
        &self.sandbox
    }

    /// Replaces the active [`SandboxConfig`] for subsequent evaluations and loads.
    pub fn set_sandbox(&mut self, sandbox: SandboxConfig) {
        self.fuel = sandbox.limits.fuel.unwrap_or(u64::MAX);
        self.sandbox = sandbox;
    }

    /// Returns the granted [`CapabilitySet`] for this session.
    #[must_use]
    pub const fn capabilities(&self) -> CapabilitySet {
        self.sandbox.capabilities
    }

    /// Updates the granted [`CapabilitySet`] for subsequent link and runtime checks.
    pub fn set_capabilities(&mut self, capabilities: CapabilitySet) {
        self.sandbox.capabilities = capabilities;
    }

    /// Returns the active [`ResourceLimits`] for this session.
    #[must_use]
    pub const fn limits(&self) -> &ResourceLimits {
        &self.sandbox.limits
    }

    /// Updates the active [`ResourceLimits`] for subsequent evaluations.
    pub fn set_limits(&mut self, limits: ResourceLimits) {
        self.fuel = limits.fuel.unwrap_or(u64::MAX);
        self.sandbox.limits = limits;
    }

    /// Returns the live accounted heap bytes in this session.
    #[must_use]
    pub const fn heap_live_bytes(&self) -> usize {
        self.heap.live_bytes()
    }

    /// Registers the closed type [`Interface`] for a loaded module.
    pub fn register_module_interface(&mut self, interface: Interface) {
        self.modules.insert(interface.module.clone(), interface);
    }

    /// Registers a module's public [`Interface`], full top-level `declarations`
    /// (including private bindings), and optional owning `package` for REPL attach.
    pub fn register_compiled_module(
        &mut self,
        interface: Interface,
        declarations: Interface,
        package: Option<String>,
    ) {
        let name = interface.module.clone();
        self.modules.insert(name.clone(), interface);
        self.module_declarations.insert(name.clone(), declarations);
        self.module_packages.insert(name, package);
    }

    /// Returns the registered [`Interface`] for `module`, if loaded.
    #[must_use]
    pub fn module_interface(&self, module: &str) -> Option<&Interface> {
        self.modules.get(module)
    }

    /// Returns the names of all modules currently present in this session
    /// (registered interfaces and modules with live globals).
    #[must_use]
    pub fn loaded_modules(&self) -> BTreeSet<String> {
        let mut names: BTreeSet<String> = self.modules.keys().cloned().collect();
        for g in &self.program.program().globals {
            names.insert(g.name.module.clone());
        }
        names
    }

    /// Saves the entire live session into a binary-encodable [`VmImage`].
    pub fn save_image(&self, entry: Option<Name>) -> Result<VmImage, ImageError> {
        image::save_session_image(self, entry)
    }

    /// Saves the live session for REPL `:image save`, returning skipped host-resource
    /// globals and their resource kinds so they reload as lost per `#1016`.
    pub fn save_image_lossy(
        &self,
        entry: Option<Name>,
    ) -> Result<(VmImage, BTreeMap<Name, String>), ImageError> {
        image::save_session_image_lossy(self, entry)
    }

    #[doc(hidden)]
    pub fn inject_host_handle_global_for_test(&mut self, module: &str, name: &str, tag: &str) {
        let handle = self
            .heap
            .construct(tag, vec![Value::Int64(99)])
            .expect("construct test host handle");
        self.persistent
            .globals
            .insert(Name::new(module, name), handle);
    }

    /// Saves selected modules (or the whole session) into a [`VmImage`].
    pub fn save_modules(
        &self,
        selection: SaveSelection<'_>,
        entry: Option<Name>,
    ) -> Result<VmImage, ImageError> {
        image::save_session_modules(self, selection, entry)
    }

    /// Loads and links a decoded [`VmImage`] into this session.
    pub fn load_image(&mut self, image: &VmImage) -> Result<LoadReport, ImageError> {
        image::load_image_into_session(self, image)
    }

    /// Unloads `module` from this live session, returning a report of dependents
    /// and remaining live heap slots still referenced by surviving closures.
    pub fn unload_module(&mut self, module: &str) -> Result<UnloadReport, ImageError> {
        image::unload_module(self, module)
    }

    /// Reclaims retired cells, lazies, and code bodies of previously unloaded
    /// modules once no live session root or closure references them.
    pub fn reclaim_unloaded(&mut self) -> Result<(), ImageError> {
        image::reclaim_unloaded(self)
    }

    /// Returns the per-module live heap-slot inventory for this session.
    #[must_use]
    pub fn heap_inventory(&self) -> HeapInventory {
        image::session_heap_inventory(self)
    }

    /// Lists effect names currently handled by installed `:handle` wrappers.
    pub fn handled_effects(&self) -> Vec<String> {
        self.handlers
            .iter()
            .flat_map(|h| h.handled_effects.iter().cloned())
            .collect()
    }

    /// Lists service names currently provided by installed `:provide` layers.
    pub fn provided_services(&self) -> Vec<String> {
        self.layers
            .iter()
            .flat_map(|l| l.provided_services.iter().cloned())
            .collect()
    }

    /// Stops all running background jobs, releases all persistent heap roots,
    /// and verifies zero leaked heap slots.
    pub fn shutdown(&mut self) -> Result<(), String> {
        if self.shutdown_done {
            return Ok(());
        }
        if self.active_eval.is_some() {
            let _ = self.abandon();
        }
        self.engine_cache.clear();
        self.native_cache.clear();
        self.shutdown_done = true;
        let bg_res = self.jobs.kill_all();
        let mut heap_err: Option<Error> = None;
        if let Err(err) = self.abort_all_step_tasks() {
            heap_err.get_or_insert(err);
        }
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        if let Some(active_main) = self.active_main.take()
            && let Err(err) = active_main.abort(&mut self.heap, self.program.program(), None)
        {
            heap_err.get_or_insert(err);
        }
        for handler in mem::take(&mut self.handlers) {
            if let Err(err) = self.heap.drop_value(handler.closure) {
                heap_err.get_or_insert(err);
            }
        }
        for layer in mem::take(&mut self.layers) {
            if let Err(err) = self.heap.drop_value(layer.value) {
                heap_err.get_or_insert(err);
            }
        }
        if let Some(root) = self.root_layer.take()
            && let Err(err) = self.heap.drop_value(root)
        {
            heap_err.get_or_insert(err);
        }
        // Move any still-retired cells/lazies back into persistent state so
        // `shutdown_persistent_state` detaches and releases them cleanly.
        for (_, cell) in mem::take(&mut self.retired_cells) {
            self.persistent.cells.push(cell);
        }
        for (_, lazy) in mem::take(&mut self.retired_lazies) {
            self.persistent.lazies.push(lazy);
        }
        if let Err(err) = shutdown_persistent_state(&mut self.heap, &mut self.persistent) {
            heap_err.get_or_insert(err);
        }
        if let Err(err) = self.heap.drain_all_drops() {
            heap_err.get_or_insert(err);
        }
        let finish_res = self.heap.finish().map(|_| ());
        bg_res?;
        if let Some(err) = heap_err {
            return Err(err.to_string());
        }
        finish_res.map_err(|err| err.to_string())
    }
}

impl Drop for VmSession {
    fn drop(&mut self) {
        let _ = self.shutdown();
    }
}
