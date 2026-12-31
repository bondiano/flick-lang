//! Project auto-loading, `:load <file>`, and `:module <M>` on [`VmReplEngine`].

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::slice;
use std::sync::Arc;

use flick_core::diagnostics::Diagnostic;
use flick_core::iface::{Interface, Namespace};
use flick_core::ir::ItemKind;
use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::{self, Compilation, Compiled, normalize};
use flick_core::repl::{PrintOptions, Session, render_diagnostics};
use flick_core::source::SourceMap;
use flick_core::types::Type;
use flick_vm::repl_host::{ReplHost, ReplHostConfig};
use flick_vm::runtime::Service;
use flick_vm::session::{AddedBinding, EvalOutcome, SwapDefinitionsRequest};

pub use super::backend_prepare::discover_project_roots;
pub use super::config::ProjectContext;
use super::config::{RedefMode, ReplayEffectsPolicy};
use super::engine::{EngineResponse, ReloadMode, ReloadOutcome};
use super::output::accelerate_list_range;
use super::vm_engine::VmReplEngine;
use super::vm_errors;
use crate::sources::{self, FsHost};
use crate::vm::{extensions, lower};

/// Project, reload, and `let!` replay state owned by [`VmReplEngine`].
#[derive(Default)]
pub(super) struct VmProjectState {
    pub(super) context: Option<ProjectContext>,
    pub(super) replay_effects: ReplayEffectsPolicy,
    pub(super) redef_mode: RedefMode,
    pub(super) replay_notices: Vec<String>,
    pub(super) startup_notice: Option<String>,
    pub(super) startup_error: Option<String>,
    pub(super) startup_fatal: bool,
    pub(super) startup_diagnostics: Vec<Diagnostic>,
    pub(super) loaded_files: Vec<PathBuf>,
    pub(super) let_bang_sources: BTreeMap<String, String>,
    /// The globals of the pinned base, which phrases reference without their code.
    pub(super) pinned_globals: Option<BTreeSet<MemoryName>>,
}

impl VmReplEngine {
    /// Creates a VM REPL engine rooted in `context`, automatically discovering
    /// and loading a Flick project if one exists at or above `context.start_dir`
    /// (or at `context.explicit_project`). Outside a project, starts an empty
    /// session with std ready for `:load <file>`.
    pub fn with_project(print_options: PrintOptions, context: ProjectContext) -> Self {
        Self::with_project_and_config(print_options, context, ReplHostConfig::default())
    }

    pub fn with_project_and_config(
        print_options: PrintOptions,
        context: ProjectContext,
        mut config: ReplHostConfig,
    ) -> Self {
        if context.pinning.capabilities.is_some() {
            config.sandbox.capabilities = context.pinning.capability_set();
        }
        let mut engine = Self::with_host_config(print_options, config);
        engine.host.session_mut().set_runtime(context.runtime);
        let host = FsHost::without_backends_in(context.start_dir.clone());
        if !context.pinning.codes.is_empty() {
            let pinning = context.pinning.clone();
            engine.project_state.context = Some(context);
            engine.start_pinned(&pinning, host, print_options.color);
            return engine;
        }
        let mut sources = SourceMap::default();
        let discovered = project::discover(
            &host,
            &mut sources,
            &context.start_dir,
            context.explicit_project.as_deref(),
        );
        let explicit_requested = context.explicit_project.is_some();
        let runtime = context.runtime;
        engine.project_state.context = Some(context);
        match discovered {
            Ok(Some(project)) => {
                let roots = discover_project_roots(&project);
                let tests = sources::test_files(&project);
                let plugin_load = if runtime.has(Service::VmPlugins) {
                    extensions::load_for_project(
                        &project,
                        engine.host.config().sandbox.capabilities,
                    )
                } else {
                    Ok(None)
                };
                let host_arc = Arc::new(host);
                engine.session = Session::with_project(project, sources, host_arc, "vm");
                engine.session.set_test_roots(&tests);
                if !engine.apply_project_vm_plugins(plugin_load, print_options.color) {
                    return engine;
                }
                match engine.session.prepare_project_files(&roots) {
                    Ok(prepared) => {
                        if let Err(err) =
                            load_compilation_into_vm(&mut engine.host, &prepared.compilation, None)
                        {
                            engine.host.reset();
                            engine.session.set_project_roots(&roots);
                            engine.project_state.startup_error = Some(err.clone());
                            engine.project_state.startup_notice = Some(format!(
                                "warning: failed to initialize project in VM: {err}"
                            ));
                        } else {
                            let loaded = engine.session.commit_prepared_project(prepared);
                            if !loaded.module_names.is_empty() {
                                engine.project_state.startup_notice = Some(format!(
                                    "loaded {} project module(s) ({}): {}",
                                    loaded.module_names.len(),
                                    loaded.revision,
                                    format_module_list(&loaded.module_names)
                                ));
                            }
                        }
                    }
                    Err(diagnostics) => {
                        let rendered = vm_errors::render_diagnostics(
                            &engine.session,
                            &diagnostics,
                            print_options.color,
                        );
                        engine.project_state.startup_diagnostics = diagnostics;
                        engine.project_state.startup_error = Some(rendered.clone());
                        engine.project_state.startup_notice = Some(rendered);
                    }
                }
            }
            Ok(None) => {
                engine.session = Session::with_host(Arc::new(host), "vm");
            }
            Err(diagnostic) => {
                let rendered = render_diagnostics(&sources, &[diagnostic], print_options.color);
                engine.project_state.startup_error = Some(rendered.clone());
                engine.project_state.startup_fatal = explicit_requested;
                engine.project_state.startup_notice = Some(rendered);
                engine.session = Session::with_host(Arc::new(host), "vm");
            }
        }
        engine
    }

    fn apply_project_vm_plugins(
        &mut self,
        plugin_load: Result<Option<extensions::LoadedProjectPlugins>, Diagnostic>,
        color: bool,
    ) -> bool {
        match plugin_load {
            Ok(Some(loaded)) => {
                self.host.session_mut().install_vm_plugins(
                    loaded.plugins,
                    loaded.packages,
                    loaded.bundled,
                );
                true
            }
            Ok(None) => true,
            Err(diagnostic) => {
                let rendered = vm_errors::render_diagnostics(
                    &self.session,
                    slice::from_ref(&diagnostic),
                    color,
                );
                self.project_state.startup_diagnostics = vec![diagnostic];
                self.project_state.startup_error = Some(rendered.clone());
                self.project_state.startup_notice = Some(rendered);
                false
            }
        }
    }

    pub(super) fn load_file_impl(&mut self, raw_path: &str) -> EngineResponse {
        let trimmed = raw_path.trim();
        if trimmed.is_empty() {
            return EngineResponse::Error {
                stdout: String::new(),
                message: "usage: :load <file.fl>".to_owned(),
            };
        }
        let resolved = self.resolve_load_path(trimmed);
        if self.session.tracked_file_paths().contains(&resolved) {
            return match self.reload_impl(ReloadMode::HotSwap) {
                ReloadOutcome::Unchanged => EngineResponse::Output {
                    stdout: String::new(),
                    result: Some(format!("`{trimmed}` is already up to date")),
                },
                ReloadOutcome::HotSwapped { summary, .. }
                | ReloadOutcome::FullReloaded { summary, .. } => EngineResponse::Output {
                    stdout: String::new(),
                    result: Some(summary),
                },
                ReloadOutcome::NeedsConfirmation { report, .. } => EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("{report}\nRun `:reload!` to confirm a full reload."),
                },
                ReloadOutcome::Error { message, .. } => EngineResponse::Error {
                    stdout: String::new(),
                    message,
                },
            };
        }
        match self.session.prepare_load_file(&resolved) {
            Ok(prepared) => {
                let target_set: BTreeSet<&str> = [prepared.module.as_str()].into_iter().collect();
                if let Err(err) = load_compilation_into_vm_atomic(
                    &mut self.host,
                    &prepared.compilation,
                    Some(&target_set),
                ) {
                    return EngineResponse::Error {
                        stdout: String::new(),
                        message: format!("failed to load `{}` into VM: {err}", prepared.module),
                    };
                }
                let loaded = self.session.commit_prepared_file(prepared);
                if !self.project_state.loaded_files.contains(&loaded.path) {
                    self.project_state.loaded_files.push(loaded.path.clone());
                }
                EngineResponse::Output {
                    stdout: String::new(),
                    result: Some(format!("loaded {} ({})", loaded.module, loaded.revision)),
                }
            }
            Err(diagnostics) => EngineResponse::Error {
                stdout: String::new(),
                message: vm_errors::render_diagnostics(
                    &self.session,
                    &diagnostics,
                    self.print_options.color,
                ),
            },
        }
    }

    pub(super) fn set_module_impl(&mut self, module: &str) -> EngineResponse {
        let arg = module.trim();
        if arg.is_empty() {
            return EngineResponse::Output {
                stdout: String::new(),
                result: Some(
                    self.session
                        .active_module()
                        .map_or_else(|| "Repl (no module focused)".to_owned(), str::to_owned),
                ),
            };
        }
        match self.session.set_active_module(Some(arg)) {
            Ok(Some(focused)) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(format!(
                    "focused module {focused} (private names in scope, read-only)"
                )),
            },
            Ok(None) => EngineResponse::Output {
                stdout: String::new(),
                result: Some("returned to Repl scope".to_owned()),
            },
            Err(message) => EngineResponse::Error {
                stdout: String::new(),
                message,
            },
        }
    }

    pub(super) fn resolve_load_path_buf(&self, p: &Path) -> PathBuf {
        if p.is_absolute() {
            return normalize(p);
        }
        let discovered = self
            .session
            .has_external_project()
            .then(|| self.session.project().root.as_path());
        if let Some(ctx) = self.project_state.context.as_ref() {
            ctx.resolve_relative_path(p, discovered)
        } else if let Some(root) = discovered {
            let candidate = normalize(&root.join(p));
            if candidate.exists() {
                candidate
            } else {
                normalize(p)
            }
        } else {
            normalize(p)
        }
    }

    fn resolve_load_path(&self, raw: &str) -> PathBuf {
        self.resolve_load_path_buf(Path::new(raw))
    }
}

pub(super) fn collect_compilation_value_entries(
    compilation: &Compilation,
    filter_modules: Option<&BTreeSet<&str>>,
) -> Vec<MemoryName> {
    let mut entries = Vec::new();
    for m in &compilation.modules {
        if m.name.starts_with("Repl.") || m.test || m.interface.parameterized.is_some() {
            continue;
        }
        if let Some(filter) = filter_modules
            && !filter.contains(m.name.as_str())
        {
            continue;
        }
        for item in &m.ir.items {
            match &item.kind {
                ItemKind::Value { name, .. } => {
                    entries.push(MemoryName::new(&m.name, name));
                }
                ItemKind::Destructure { pattern, .. } => {
                    let mut binders = Vec::new();
                    pattern.binders(&mut binders);
                    for binder in binders {
                        entries.push(MemoryName::new(&m.name, binder));
                    }
                }
                _ => {}
            }
        }
    }
    entries
}

pub(super) fn load_compilation_into_vm(
    host: &mut ReplHost,
    compilation: &Compilation,
    filter_modules: Option<&BTreeSet<&str>>,
) -> Result<(), String> {
    let entries = collect_compilation_value_entries(compilation, filter_modules);
    for m in &compilation.modules {
        if m.name.starts_with("Repl.") || m.test {
            continue;
        }
        if let Some(filter) = filter_modules
            && !filter.contains(m.name.as_str())
        {
            continue;
        }
        register_compiled_module_types(host, m);
    }
    if entries.is_empty() {
        return Ok(());
    }
    let mut lowered = lower::lower(compilation, &entries, false)
        .map_err(|err| format!("VM lowering failed: {err}"))?;
    accelerate_list_range(&mut lowered.program);
    let present: Vec<MemoryName> = entries
        .into_iter()
        .filter(|e| lowered.program.globals.iter().any(|g| &g.name == e))
        .collect();
    let outcome = host.eval_declarations(
        &lowered.program,
        "<project>",
        &present,
        lowered.root.as_ref(),
        None,
    );
    match outcome {
        EvalOutcome::Declaration { .. } => Ok(()),
        other => Err(format!("project initialization failed: {other:?}")),
    }
}

fn load_compilation_into_vm_atomic(
    host: &mut ReplHost,
    compilation: &Compilation,
    filter_modules: Option<&BTreeSet<&str>>,
) -> Result<(), String> {
    let entries = collect_compilation_value_entries(compilation, filter_modules);
    let mut interfaces: Vec<Interface> = Vec::new();
    let mut schemes: BTreeMap<MemoryName, Type> = BTreeMap::new();
    for m in &compilation.modules {
        if m.name.starts_with("Repl.") || m.test {
            continue;
        }
        if let Some(filter) = filter_modules
            && !filter.contains(m.name.as_str())
        {
            continue;
        }
        let (view, mod_schemes) = build_compiled_module_types(m);
        interfaces.push(view);
        schemes.extend(mod_schemes);
    }
    if entries.is_empty() {
        for iface in interfaces {
            host.register_module_interface(iface);
        }
        return Ok(());
    }
    let mut lowered = lower::lower(compilation, &entries, false)
        .map_err(|err| format!("VM lowering failed: {err}"))?;
    accelerate_list_range(&mut lowered.program);
    let mut added_bindings = Vec::new();
    for entry in entries {
        if lowered.program.globals.iter().any(|g| g.name == entry) && !host.has_global(&entry) {
            let scheme = schemes.remove(&entry);
            added_bindings.push(AddedBinding {
                name: entry,
                scheme,
            });
        }
    }
    if added_bindings.is_empty() {
        for iface in interfaces {
            host.register_module_interface(iface);
        }
        return Ok(());
    }
    let request = SwapDefinitionsRequest::new(lowered.program, Vec::new())
        .with_added_bindings(added_bindings)
        .with_interfaces(interfaces)
        .with_root_layer(lowered.root);
    host.swap_definitions(request)
        .map(|_| ())
        .map_err(|err| err.to_string())
}

fn build_compiled_module_types(compiled: &Compiled) -> (Interface, Vec<(MemoryName, Type)>) {
    let mut view = compiled.interface.as_ref().clone();
    let mut schemes = Vec::new();
    for export in &compiled.declarations.exports {
        if !view.exports.iter().any(|e| e.entity == export.entity) {
            view.exports.push(export.clone());
        }
        if export.entity.namespace == Namespace::Value
            && let Some(scheme) = &export.scheme
        {
            schemes.push((
                MemoryName::new(&compiled.name, &export.entity.name),
                scheme.clone(),
            ));
        }
    }
    view.hidden.clear();
    (view, schemes)
}

pub(super) fn register_compiled_module_types(host: &mut ReplHost, compiled: &Compiled) {
    let (view, schemes) = build_compiled_module_types(compiled);
    for (name, scheme) in schemes {
        host.register_binding_scheme(name, scheme);
    }
    host.register_module_interface(view);
}

pub(super) fn format_module_list(names: &[String]) -> String {
    if names.len() <= 5 {
        names.join(", ")
    } else {
        format!("{}, +{} more", names[..5].join(", "), names.len() - 5)
    }
}
