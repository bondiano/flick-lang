//! Authenticated REPL attach session host for `flick run --target vm --attach`.

use std::io::{self, Write as _};
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::iface::Namespace;
use flick_core::ir::memory::{Block, Exit, Instruction, Name as MemoryName, Operation, Program};
use flick_core::project::Compiled;
use flick_core::repl::Session as ReplSession;
use flick_core::source::{FileId, SourceMap, Span};
use flick_vm::attach::{AttachAddress, AttachConfig, AttachServer};
use flick_vm::ffi::FfiLinkError;
use flick_vm::image::VmImage;
use flick_vm::session::{ExecutionTier, StateCellSpec, VmSession};
use flick_vm::stdlib::HostBridge;
use signal_hook::consts::{SIGINT, SIGTERM};
use signal_hook::{flag, low_level};

use super::run_image::StdioConsoleSink;
use super::{VmTier, lower};
use crate::args::GlobalArguments;
use crate::report;

pub(super) fn has_foreign_calls(program: &Program) -> bool {
    fn check_block(block: &Block) -> bool {
        if block.instructions.iter().any(|inst| {
            matches!(
                inst,
                Instruction::Let {
                    value: Operation::ForeignCall { spec, .. },
                    ..
                } if spec.native_abi.is_none()
                    && !spec
                        .from
                        .as_deref()
                        .is_some_and(|from| from.starts_with("plugin:"))
            )
        }) {
            return true;
        }
        if let Exit::Branch { then_, else_, .. } = &block.exit {
            return check_block(then_) || check_block(else_);
        }
        false
    }
    program.functions.values().any(|f| check_block(&f.body))
}

pub(super) fn render_ffi_link_error(
    err: &FfiLinkError,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    let diagnostic = match err.decl_span {
        Some(s) if (s.file as usize) < sources.files().count() => Diagnostic::error(
            codes::P012,
            err.to_string(),
            Span::new(FileId::new(s.file), s.start, s.end),
        ),
        _ => Diagnostic::new(codes::P012, Severity::Error, err.to_string()),
    };
    report::render(global, sources, &[diagnostic]);
    ExitCode::from(1)
}

#[expect(clippy::too_many_arguments, reason = "CLI attach execution inputs")]
pub(super) fn execute_with_attach(
    attach_raw: &str,
    token_file: Option<PathBuf>,
    tier: VmTier,
    modules: &[Compiled],
    lowered: &lower::LoweredProgram,
    entry: &MemoryName,
    program_args: Vec<String>,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    let server = match bind_attach_server(attach_raw, token_file, sources, global) {
        Ok(server) => server,
        Err(code) => return code,
    };
    let needs_bridge = has_foreign_calls(&lowered.program);
    let mut bridge = if needs_bridge {
        match HostBridge::new() {
            Ok(b) => Some(b),
            Err(err) => {
                let diagnostic = Diagnostic::new(codes::P015, Severity::Error, err.to_string());
                report::render(global, sources, &[diagnostic]);
                return ExitCode::from(1);
            }
        }
    } else {
        None
    };

    let mut session = VmSession::new();
    session.set_program_args(program_args);
    session.set_tier(if needs_bridge {
        ExecutionTier::Reference
    } else {
        match tier {
            VmTier::Reference => ExecutionTier::Reference,
            VmTier::Engine | VmTier::EngineNative => ExecutionTier::Engine,
        }
    });
    session.load_program(&lowered.program);
    for compiled in modules {
        if compiled.test {
            continue;
        }
        session.register_compiled_module(
            compiled.interface.clone(),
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
    tier: VmTier,
    image: &VmImage,
    entry: &MemoryName,
    program_args: Vec<String>,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    let server = match bind_attach_server(attach_raw, token_file, sources, global) {
        Ok(server) => server,
        Err(code) => return code,
    };
    let mut session = VmSession::new();
    session.set_program_args(program_args);
    if let Err(err) = session.load_image(image) {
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
    let needs_bridge = has_foreign_calls(image.program());
    session.set_tier(if needs_bridge {
        ExecutionTier::Reference
    } else {
        match tier {
            VmTier::Reference => ExecutionTier::Reference,
            VmTier::Engine | VmTier::EngineNative => ExecutionTier::Engine,
        }
    });
    let mut bridge = if needs_bridge {
        match HostBridge::new() {
            Ok(b) => Some(b),
            Err(err) => {
                let diagnostic = Diagnostic::new(codes::P015, Severity::Error, err.to_string());
                report::render(global, sources, &[diagnostic]);
                return ExitCode::from(1);
            }
        }
    } else {
        None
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
    AttachServer::bind(AttachConfig::new(addr)).map_err(|err| {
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
