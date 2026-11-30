//! `:backend <name>` switching engine and CLI backend component resolver.

use std::path::PathBuf;
use std::sync::atomic::AtomicBool;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use flick_core::repl::{PrintOptions, ReplCompletion, SearchLimit};

use super::backend_engine::{BackendReplEngine, capability_label};
use super::compare::{CompareConfig, ComparePlan, run_compare};
use super::config::{RedefMode, ReplayEffectsPolicy};
use super::engine::{
    CompletionHandle, EngineResponse, FixPreview, PhraseTiming, ReloadMode, ReloadOutcome,
    ReplEngine, WatchReloadHandle,
};
use super::output::DEFAULT_MAX_VALUE_BYTES;
use super::view::{CodeViewKind, CodeViewOptions};
#[cfg(feature = "vm")]
use super::vm_engine::VmReplEngine;
#[cfg(feature = "vm")]
use super::vm_project::ProjectContext;
#[cfg(feature = "vm")]
use super::worker::SessionWorker;

/// Callback that opens a [`BackendReplEngine`] by user-facing backend name.
pub type BackendResolver =
    Box<dyn FnMut(&str, PrintOptions) -> Result<Box<BackendReplEngine>, String>>;

#[cfg(feature = "vm")]
type VmWorker = SessionWorker<VmReplEngine, Box<dyn Fn() -> VmReplEngine + Send + Sync>>;

enum ActiveEngine {
    #[cfg(feature = "vm")]
    Vm(Box<VmWorker>),
    Backend(Box<BackendReplEngine>),
}

/// REPL host engine that delegates to the active engine and supports `:backend <name>`.
pub struct SwitchingReplEngine {
    active: ActiveEngine,
    print_options: PrintOptions,
    max_value_bytes: usize,
    timeout: Option<Duration>,
    replay_effects: ReplayEffectsPolicy,
    resolver: BackendResolver,
    completion_slot: Arc<Mutex<Option<CompletionHandle>>>,
    watch_slot: Arc<Mutex<Option<WatchReloadHandle>>>,
    #[cfg(feature = "vm")]
    project_context: Option<ProjectContext>,
}

impl SwitchingReplEngine {
    #[cfg(all(feature = "vm", test))]
    pub fn new_vm(print_options: PrintOptions, resolver: BackendResolver) -> Self {
        Self::new_vm_inner(print_options, resolver, None)
    }

    #[cfg(feature = "vm")]
    pub fn new_vm_with_project(
        print_options: PrintOptions,
        resolver: BackendResolver,
        project_context: ProjectContext,
    ) -> Self {
        Self::new_vm_inner(print_options, resolver, Some(project_context))
    }

    #[cfg(feature = "vm")]
    fn new_vm_inner(
        print_options: PrintOptions,
        resolver: BackendResolver,
        project_context: Option<ProjectContext>,
    ) -> Self {
        let max_value_bytes = DEFAULT_MAX_VALUE_BYTES;
        let worker = spawn_vm_worker(
            print_options,
            max_value_bytes,
            None,
            project_context.clone(),
        );
        let handle = worker.completion_handle();
        let watch_handle = worker.watch_reload_handle();
        Self {
            active: ActiveEngine::Vm(Box::new(worker)),
            print_options,
            max_value_bytes,
            timeout: None,
            replay_effects: ReplayEffectsPolicy::Warn,
            resolver,
            completion_slot: Arc::new(Mutex::new(handle)),
            watch_slot: Arc::new(Mutex::new(watch_handle)),
            project_context,
        }
    }

    pub fn new_backend(
        mut engine: Box<BackendReplEngine>,
        print_options: PrintOptions,
        resolver: BackendResolver,
    ) -> Self {
        let max_value_bytes = DEFAULT_MAX_VALUE_BYTES;
        engine.set_print_options(print_options);
        engine.set_max_value_bytes(max_value_bytes);
        let handle = engine.completion_handle();
        Self {
            active: ActiveEngine::Backend(engine),
            print_options,
            max_value_bytes,
            timeout: None,
            replay_effects: ReplayEffectsPolicy::Warn,
            resolver,
            completion_slot: Arc::new(Mutex::new(handle)),
            watch_slot: Arc::new(Mutex::new(None)),
            #[cfg(feature = "vm")]
            project_context: None,
        }
    }

    fn update_handles(
        &self,
        completion: Option<CompletionHandle>,
        watch: Option<WatchReloadHandle>,
    ) {
        if let Ok(mut slot) = self.completion_slot.lock() {
            *slot = completion;
        }
        if let Ok(mut slot) = self.watch_slot.lock() {
            *slot = watch;
        }
    }

    fn active_mut(&mut self) -> &mut dyn ReplEngine {
        match &mut self.active {
            #[cfg(feature = "vm")]
            ActiveEngine::Vm(vm) => vm.as_mut(),
            ActiveEngine::Backend(backend) => backend.as_mut(),
        }
    }

    fn active_ref(&self) -> &dyn ReplEngine {
        match &self.active {
            #[cfg(feature = "vm")]
            ActiveEngine::Vm(vm) => vm.as_ref(),
            ActiveEngine::Backend(backend) => backend.as_ref(),
        }
    }
}

#[cfg(feature = "vm")]
fn spawn_vm_worker(
    print_options: PrintOptions,
    max_value_bytes: usize,
    timeout: Option<Duration>,
    project_context: Option<ProjectContext>,
) -> VmWorker {
    let factory: Box<dyn Fn() -> VmReplEngine + Send + Sync> =
        Box::new(move || match project_context.clone() {
            Some(ctx) => VmReplEngine::with_project(print_options, ctx),
            None => VmReplEngine::with_print_options(print_options),
        });
    let mut worker = SessionWorker::new(factory, print_options, max_value_bytes);
    worker.set_timeout(timeout);
    worker
}

impl ReplEngine for SwitchingReplEngine {
    fn eval(&mut self, input: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.active_mut().eval(input, interrupt)
    }

    fn handle(&mut self, expr: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.active_mut().handle(expr, interrupt)
    }

    fn provide(&mut self, expr: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.active_mut().provide(expr, interrupt)
    }

    fn spawn_bg(&mut self, expr: &str) -> EngineResponse {
        self.active_mut().spawn_bg(expr)
    }

    fn list_jobs(&self) -> Vec<String> {
        self.active_ref().list_jobs()
    }

    fn kill_job(&mut self, id: u64) -> EngineResponse {
        self.active_mut().kill_job(id)
    }

    fn type_of(&mut self, expr: &str) -> EngineResponse {
        self.active_mut().type_of(expr)
    }

    fn kind_of(&mut self, ty: &str) -> EngineResponse {
        self.active_mut().kind_of(ty)
    }

    fn info_of(&mut self, name: &str) -> EngineResponse {
        self.active_mut().info_of(name)
    }

    fn browse(&mut self, module: &str) -> EngineResponse {
        self.active_mut().browse(module)
    }

    fn doc_of(&mut self, name: &str) -> EngineResponse {
        self.active_mut().doc_of(name)
    }

    fn search(&mut self, query: &str, limit: SearchLimit) -> EngineResponse {
        self.active_mut().search(query, limit)
    }

    fn code_view(
        &mut self,
        kind: CodeViewKind,
        expr: &str,
        options: CodeViewOptions,
    ) -> EngineResponse {
        self.active_mut().code_view(kind, expr, options)
    }

    fn prepare_fix(&self) -> FixPreview {
        self.active_ref().prepare_fix()
    }

    fn set_print_options(&mut self, options: PrintOptions) {
        self.print_options = options;
        self.active_mut().set_print_options(options);
    }

    fn set_max_value_bytes(&mut self, max_bytes: usize) {
        self.max_value_bytes = max_bytes;
        self.active_mut().set_max_value_bytes(max_bytes);
    }

    fn set_timeout(&mut self, timeout: Option<Duration>) {
        self.timeout = timeout;
        self.active_mut().set_timeout(timeout);
    }

    fn set_replay_effects(&mut self, policy: ReplayEffectsPolicy) {
        self.replay_effects = policy;
        self.active_mut().set_replay_effects(policy);
    }

    fn set_redef_mode(&mut self, mode: RedefMode) {
        self.active_mut().set_redef_mode(mode);
    }

    fn redef_mode(&self) -> RedefMode {
        self.active_ref().redef_mode()
    }

    fn replay_notices(&self) -> &[String] {
        self.active_ref().replay_notices()
    }

    fn last_timing(&self) -> Option<PhraseTiming> {
        self.active_ref().last_timing()
    }

    fn backend_name(&self) -> &str {
        self.active_ref().backend_name()
    }

    fn interrupt_note(&self) -> Option<&str> {
        self.active_ref().interrupt_note()
    }

    fn prepare_compare(&mut self, expr: &str) -> Result<ComparePlan, String> {
        self.active_mut().prepare_compare(expr)
    }

    fn compare(&mut self, args: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        let config = CompareConfig {
            print_options: self.print_options,
            max_value_bytes: self.max_value_bytes,
            timeout: self.timeout,
        };
        let active: &mut dyn ReplEngine = match &mut self.active {
            #[cfg(feature = "vm")]
            ActiveEngine::Vm(vm) => vm.as_mut(),
            ActiveEngine::Backend(backend) => backend.as_mut(),
        };
        run_compare(active, &mut self.resolver, args, &config, &interrupt)
    }

    fn switch_backend(&mut self, name: &str) -> EngineResponse {
        let name = name.trim();
        if name == "vm" {
            #[cfg(feature = "vm")]
            {
                let _ = self.active_mut().shutdown();
                let worker = spawn_vm_worker(
                    self.print_options,
                    self.max_value_bytes,
                    self.timeout,
                    self.project_context.clone(),
                );
                let handle = worker.completion_handle();
                let watch = worker.watch_reload_handle();
                self.active = ActiveEngine::Vm(Box::new(worker));
                self.update_handles(handle, watch);
                return EngineResponse::Output {
                    stdout: String::new(),
                    result: Some("switched backend to vm".to_owned()),
                };
            }
            #[cfg(not(feature = "vm"))]
            {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: "this compiler was built without VM support".to_owned(),
                };
            }
        }
        match (self.resolver)(name, self.print_options) {
            Ok(mut engine) => {
                let cap = capability_label(engine.capability());
                engine.set_print_options(self.print_options);
                engine.set_max_value_bytes(self.max_value_bytes);
                engine.set_timeout(self.timeout);
                engine.set_replay_effects(self.replay_effects);
                let handle = engine.completion_handle();
                let _ = self.active_mut().shutdown();
                self.active = ActiveEngine::Backend(engine);
                self.update_handles(handle, None);
                EngineResponse::Output {
                    stdout: String::new(),
                    result: Some(format!("switched backend to {name} ({cap})")),
                }
            }
            Err(message) => EngineResponse::Error {
                stdout: String::new(),
                message,
            },
        }
    }

    fn complete(&self, input: &str, at: u32, dotted: bool) -> Vec<ReplCompletion> {
        self.active_ref().complete(input, at, dotted)
    }

    fn completion_handle(&self) -> Option<CompletionHandle> {
        let slot = Arc::clone(&self.completion_slot);
        Some(Arc::new(move |input, at, dotted| {
            let handle = slot.lock().ok().and_then(|g| g.clone());
            match handle {
                Some(h) => h(input, at, dotted),
                None => Vec::new(),
            }
        }))
    }

    fn load_file(&mut self, path: &str) -> EngineResponse {
        self.active_mut().load_file(path)
    }

    fn reload(&mut self, mode: ReloadMode) -> ReloadOutcome {
        self.active_mut().reload(mode)
    }

    fn set_module(&mut self, module: &str) -> EngineResponse {
        self.active_mut().set_module(module)
    }

    fn active_module(&self) -> Option<String> {
        self.active_ref().active_module()
    }

    fn tracked_watch_paths(&self) -> Vec<PathBuf> {
        self.active_ref().tracked_watch_paths()
    }

    fn watch_reload_handle(&self) -> Option<WatchReloadHandle> {
        let slot = Arc::clone(&self.watch_slot);
        Some(Arc::new(move |mode| {
            let handle = slot.lock().ok().and_then(|g| g.clone());
            match handle {
                Some(h) => h(mode),
                None => ReloadOutcome::Error {
                    message: "`:reload` is not supported by the active backend".to_owned(),
                    already_reported: false,
                },
            }
        }))
    }

    fn redef(&mut self, decl: &str) -> EngineResponse {
        self.active_mut().redef(decl)
    }

    fn migrate(&mut self, cell: &str, expr: &str) -> EngineResponse {
        self.active_mut().migrate(cell, expr)
    }

    fn take_startup_notice(&mut self) -> Option<String> {
        self.active_mut().take_startup_notice()
    }

    fn shutdown(&mut self) -> Result<(), String> {
        self.active_mut().shutdown()
    }
}

/// Resolves a CLI target name (`js`, `go`, `lua`, or project-pinned target) into
/// an open [`BackendReplEngine`] when its component exports `flick:backend/session@0.1.0`.
pub fn resolve_cli_backend(
    name: &str,
    print_options: PrintOptions,
) -> Result<Box<BackendReplEngine>, String> {
    #[cfg(not(feature = "wasm-backends"))]
    {
        let _ = (name, print_options);
        Err("this compiler was built without WebAssembly backend support".to_owned())
    }
    #[cfg(feature = "wasm-backends")]
    {
        use flick_backend::Environment;
        use flick_core::project;
        use flick_core::source::SourceMap;

        use super::backend_session::DEFAULT_INTERRUPT_GRACE;
        use crate::backends::Selected;
        use crate::sources::FsHost;

        let host = FsHost::new();
        let mut sources = SourceMap::default();
        let found = project::discover(&host, &mut sources, &host.cwd, None)
            .ok()
            .flatten();
        let selected = match Selected::load_target(&host, found.as_ref(), Some(name)) {
            Ok((selected, _, _)) => selected,
            Err(_) if found.is_none() && (name == "lua" || name == "flick/lua") => {
                Selected::load_checkout_lua(&host).map_err(|diag| diag.message)?
            }
            Err(diag) => return Err(diag.message),
        };
        let Some(wasm) = selected.wasm_backend() else {
            return Err(format!(
                "backend `{name}` is not a WebAssembly backend component"
            ));
        };
        let pin = selected
            .pin()
            .ok_or_else(|| format!("backend `{name}` has no component pin"))?;
        let descriptor = selected
            .descriptor()
            .ok_or_else(|| format!("backend `{name}` descriptor unavailable"))?;
        let environment = if descriptor.identity.id == "flick/lua" {
            Environment {
                backend: "lua".to_owned(),
                platform: "repl".to_owned(),
            }
        } else {
            descriptor
                .environments
                .into_iter()
                .next()
                .unwrap_or(Environment {
                    backend: name.to_owned(),
                    platform: "node".to_owned(),
                })
        };
        let project_root = found.as_ref().map(|p| p.root.as_path());
        let engine = BackendReplEngine::open_with_project(
            name,
            wasm,
            pin,
            environment,
            Vec::new(),
            print_options,
            DEFAULT_INTERRUPT_GRACE,
            project_root,
        )?;
        Ok(Box::new(engine))
    }
}
