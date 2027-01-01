//! Authenticated REPL attach session host for `flick run --target vm --attach`.

use std::io::{self, Write as _};
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::{iter, slice};

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::iface::Namespace;
use flick_core::ir::memory::{Name as MemoryName, Program};
use flick_core::project::{Compiled, Project};
use flick_core::repl::Session as ReplSession;
use flick_core::source::{FileId, SourceMap, Span};
use flick_vm::attach::{AttachAddress, AttachConfig, AttachServer, AttachSource};
use flick_vm::ffi::FfiLinkError;
use flick_vm::image::VmImage;
use flick_vm::runtime::{Service, requirements::requirements};
use flick_vm::sandbox::CapabilitySet;
use flick_vm::session::{ExecutionTier, StateCellSpec, VmSession};
use flick_vm::stdlib::HostBridge;
use sha2::{Digest as _, Sha256};
use signal_hook::consts::{SIGINT, SIGTERM};
use signal_hook::{flag, low_level};

use super::extensions::{self, LoadedProjectPlugins};
use super::run_image::StdioConsoleSink;
use super::{VmTier, lower};
use crate::args::{GlobalArguments, RunArguments};
use crate::report;

pub(super) fn needs_bridge(
    program: &Program,
    entry: &MemoryName,
    root: Option<&MemoryName>,
) -> bool {
    let roots: Vec<_> = iter::once(entry).chain(root).cloned().collect();
    requirements(program, Some(&roots))
        .iter()
        .any(|requirement| requirement.service == Service::HostBridge)
}

fn attach_tier(
    execution: super::Execution,
    bridge: bool,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> Result<(ExecutionTier, Option<HostBridge>), ExitCode> {
    if !bridge {
        return Ok((
            match execution.tier {
                VmTier::Reference => ExecutionTier::Reference,
                VmTier::Engine | VmTier::EngineNative => ExecutionTier::Engine,
            },
            None,
        ));
    }
    let fail = |diagnostic| {
        report::render(global, sources, &[diagnostic]);
        ExitCode::from(1)
    };
    if execution.explicit_tier && execution.tier != VmTier::Reference {
        return Err(fail(Diagnostic::new(
            codes::P012,
            Severity::Error,
            "the Engine cannot run foreign calls through the JS host bridge. Use `--tier reference`",
        )));
    }
    HostBridge::new()
        .map(|bridge| (ExecutionTier::Reference, Some(bridge)))
        .map_err(|err| {
            fail(Diagnostic::new(
                codes::P015,
                Severity::Error,
                err.to_string(),
            ))
        })
}

pub(super) fn render_ffi_link_error(
    err: &FfiLinkError,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    report::render(global, sources, &[ffi_link_diagnostic(err, sources)]);
    ExitCode::from(1)
}

/// `err` placed at the foreign declaration it names, when that is in `sources`.
pub(super) fn ffi_link_diagnostic(err: &FfiLinkError, sources: &SourceMap) -> Diagnostic {
    match err.decl_span {
        Some(s) if (s.file as usize) < sources.files().count() => Diagnostic::error(
            codes::P012,
            err.to_string(),
            Span::new(FileId::new(s.file), s.start, s.end),
        ),
        _ => Diagnostic::new(codes::P012, Severity::Error, err.to_string()),
    }
}

/// Loads project VM plugins (if any) and dispatches a source `--attach` run.
#[expect(clippy::too_many_arguments, reason = "CLI attach dispatch inputs")]
pub(super) fn dispatch_attached_source(
    attach_raw: &str,
    options: &RunArguments,
    execution: super::Execution,
    capabilities: CapabilitySet,
    plugin_project: Option<&Project>,
    needs_bridge: bool,
    modules: &[Compiled],
    lowered: &lower::LoweredProgram,
    entry: &MemoryName,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    let loaded_plugins = match plugin_project {
        Some(project) => match extensions::load_for_project(project, capabilities) {
            Ok(loaded) => loaded,
            Err(diagnostic) => {
                report::render(global, sources, slice::from_ref(&diagnostic));
                return ExitCode::from(1);
            }
        },
        None => None,
    };
    if needs_bridge && (loaded_plugins.is_some() || capabilities != CapabilitySet::all()) {
        let diagnostic = Diagnostic::new(
            codes::P012,
            Severity::Error,
            "a run with VM plugins or capability options does not support `foreign` calls \
             through the JS host bridge",
        );
        report::render(global, sources, &[diagnostic]);
        return ExitCode::from(1);
    }
    execute_with_attach(
        attach_raw,
        options.attach_token_file.clone(),
        execution,
        capabilities,
        loaded_plugins,
        modules,
        lowered,
        entry,
        options.args.clone(),
        sources,
        global,
    )
}

#[expect(clippy::too_many_arguments, reason = "CLI attach execution inputs")]
fn execute_with_attach(
    attach_raw: &str,
    token_file: Option<PathBuf>,
    execution: super::Execution,
    capabilities: CapabilitySet,
    loaded_plugins: Option<LoadedProjectPlugins>,
    modules: &[Compiled],
    lowered: &lower::LoweredProgram,
    entry: &MemoryName,
    program_args: Vec<String>,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    let needs_bridge = needs_bridge(&lowered.program, entry, lowered.root.as_ref());
    let (tier, mut bridge) = match attach_tier(execution, needs_bridge, sources, global) {
        Ok(result) => result,
        Err(code) => return code,
    };
    let mut session = VmSession::new();
    session.set_runtime(execution.runtime);
    session.set_capabilities(capabilities);
    session.set_program_args(program_args);
    session.set_tier(tier);
    if let Some(loaded) = loaded_plugins {
        session.install_vm_plugins(loaded.plugins, loaded.packages, loaded.bundled);
    }
    session.load_program(&lowered.program);
    for compiled in modules {
        if compiled.test {
            continue;
        }
        session.register_compiled_module(
            compiled.interface.as_ref().clone(),
            (*compiled.declarations).clone(),
            compiled.package.clone(),
        );
        for exp in &compiled.declarations.exports {
            if exp.entity.module != compiled.name || exp.entity.namespace != Namespace::Value {
                continue;
            }
            let Some(scheme) = exp.scheme.as_ref() else {
                continue;
            };
            let mem_name = MemoryName::new(&compiled.name, &exp.entity.name);
            session.register_binding_scheme(mem_name.clone(), scheme.clone());
            if let Some(inner_ty) = ReplSession::unwrap_ref_type(scheme)
                && session.has_global(&mem_name)
            {
                let _ = session.declare_state_cell(StateCellSpec {
                    name: mem_name,
                    ty: inner_ty,
                    is_ref: true,
                });
            }
        }
    }
    if let Err(err) = session.relink_vm_plugins() {
        let diagnostic = Diagnostic::new(codes::P035, Severity::Error, err);
        report::render(global, sources, &[diagnostic]);
        return ExitCode::from(1);
    }

    let read = modules.iter().map(|compiled| {
        let file = sources.get(compiled.file);
        AttachSource {
            module: compiled.name.clone(),
            file: compiled.file.index(),
            path: file.path.clone(),
            starts: file.line_starts().to_vec(),
            digest: format!("{:x}", Sha256::digest(&file.text)),
        }
    });
    let server = match bind_attach_server(attach_raw, token_file, read.collect(), sources, global) {
        Ok(server) => server,
        Err(code) => return code,
    };
    run_session_with_attach(
        &mut session,
        entry,
        lowered.root.as_ref(),
        &server,
        bridge.as_mut(),
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "CLI image attach execution inputs"
)]
pub(super) fn execute_image_with_attach(
    attach_raw: &str,
    token_file: Option<PathBuf>,
    execution: super::Execution,
    capabilities: CapabilitySet,
    image: &VmImage,
    entry: &MemoryName,
    program_args: Vec<String>,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    let mut session = VmSession::new();
    session.set_runtime(execution.runtime);
    session.set_capabilities(capabilities);
    session.set_program_args(program_args);
    if let Err(err) = session.load_image_for_entry(image, entry) {
        let diagnostic = Diagnostic::new(codes::P012, Severity::Error, err.to_string());
        report::render(global, sources, &[diagnostic]);
        return ExitCode::from(1);
    }
    for rec in image.interfaces() {
        for exp in &rec.interface.exports {
            if exp.entity.module != rec.name || exp.entity.namespace != Namespace::Value {
                continue;
            }
            let Some(scheme) = exp.scheme.as_ref() else {
                continue;
            };
            let mem_name = MemoryName::new(&rec.name, &exp.entity.name);
            session.register_binding_scheme(mem_name.clone(), scheme.clone());
            if let Some(inner_ty) = ReplSession::unwrap_ref_type(scheme)
                && session.has_global(&mem_name)
            {
                let _ = session.declare_state_cell(StateCellSpec {
                    name: mem_name,
                    ty: inner_ty,
                    is_ref: true,
                });
            }
        }
    }
    let needs_bridge = image.needs_bridge(entry);
    let (tier, mut bridge) = match attach_tier(execution, needs_bridge, sources, global) {
        Ok(result) => result,
        Err(code) => return code,
    };
    session.set_tier(tier);
    let server = match bind_attach_server(attach_raw, token_file, Vec::new(), sources, global) {
        Ok(server) => server,
        Err(code) => return code,
    };
    run_session_with_attach(
        &mut session,
        entry,
        image.root_layer(),
        &server,
        bridge.as_mut(),
    )
}

fn bind_attach_server(
    attach_raw: &str,
    token_file: Option<PathBuf>,
    read: Vec<AttachSource>,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> Result<AttachServer, ExitCode> {
    let addr = match AttachAddress::parse(attach_raw, token_file) {
        Ok(addr) => addr,
        Err(err) => {
            let diag = Diagnostic::new(codes::P007, Severity::Error, err.to_string());
            report::render(global, sources, &[diag]);
            return Err(ExitCode::from(2));
        }
    };
    AttachServer::bind(AttachConfig::new(addr).with_sources(read)).map_err(|err| {
        let diag = Diagnostic::new(codes::P015, Severity::Error, err.to_string());
        report::render(global, sources, &[diag]);
        ExitCode::from(1)
    })
}

fn run_session_with_attach(
    session: &mut VmSession,
    entry: &MemoryName,
    root: Option<&MemoryName>,
    server: &AttachServer,
    mut bridge: Option<&mut HostBridge>,
) -> ExitCode {
    let process_interrupt = Arc::new(AtomicBool::new(false));
    let sigint_id = flag::register(SIGINT, Arc::clone(&process_interrupt)).ok();
    let sigterm_id = flag::register(SIGTERM, Arc::clone(&process_interrupt)).ok();
    let mut console_sink = StdioConsoleSink;
    let outcome = session.run_main_with_attach(
        entry,
        root,
        server,
        bridge.as_deref_mut(),
        Some(&mut console_sink),
        Some(process_interrupt),
    );
    if let Some(id) = sigint_id {
        let _ = low_level::unregister(id);
    }
    if let Some(id) = sigterm_id {
        let _ = low_level::unregister(id);
    }
    let _ = bridge;
    let (stdout, stderr, status) = session.finish_main_outcome(outcome);
    if !stdout.is_empty() {
        let mut out = io::stdout().lock();
        let _ = out.write_all(stdout.as_bytes());
        let _ = out.flush();
    }
    if !stderr.is_empty() {
        let mut err = io::stderr().lock();
        let _ = err.write_all(stderr.as_bytes());
        let _ = err.flush();
    }
    match status {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("{msg}");
            ExitCode::from(1)
        }
    }
}
