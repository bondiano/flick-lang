//! Code-view emission for `:ir`, `:bc`, `:js`, and `:go`.

use flick_core::build;
use flick_core::ir;
use flick_core::project::Compiled;
use flick_core::repl::{Session, render_diagnostics};

use super::view::{CodeViewKind, CodeViewOptions, IrStage, ViewScope};

#[cfg(feature = "wasm-backends")]
use std::collections::BTreeMap;
#[cfg(feature = "wasm-backends")]
use std::path::PathBuf;

#[cfg(feature = "wasm-backends")]
use flick_backend::{ArtifactKind, Verb};
#[cfg(feature = "wasm-backends")]
use flick_core::build::Extras;
#[cfg(feature = "wasm-backends")]
use flick_core::diagnostics::Severity;
#[cfg(feature = "wasm-backends")]
use flick_core::project::{self, Compilation};
#[cfg(feature = "wasm-backends")]
use flick_core::source::SourceMap;

#[cfg(feature = "vm")]
use flick_core::ir::memory::Name as MemoryName;
#[cfg(feature = "vm")]
use flick_core::project::TargetOverride;
#[cfg(feature = "vm")]
use flick_vm::tier1::{self, DisasmScope};

#[cfg(feature = "vm")]
use crate::vm::lower;

#[cfg(feature = "wasm-backends")]
use crate::backends::Selected;
#[cfg(feature = "wasm-backends")]
use crate::backends::options;
#[cfg(feature = "wasm-backends")]
use crate::builtins as builtin_cache;
#[cfg(feature = "wasm-backends")]
use crate::commands::build::{BuildPlan, Purpose, artifacts, target_override};
#[cfg(feature = "wasm-backends")]
use crate::sources::FsHost;

/// Emits the raw (unhighlighted) representation for `kind` over `expr`.
pub(super) fn emit(
    session: &mut Session,
    kind: CodeViewKind,
    expr: &str,
    options: CodeViewOptions,
    release: bool,
    color: bool,
) -> Result<String, String> {
    match kind {
        CodeViewKind::Ir => emit_ir(session, expr, options, color),
        CodeViewKind::Bytecode => emit_bytecode(session, expr, options, release, color),
        CodeViewKind::Js => emit_backend(session, "js", expr, release, color),
        CodeViewKind::Go => emit_backend(session, "go", expr, release, color),
    }
}

fn emit_ir(
    session: &mut Session,
    expr: &str,
    options: CodeViewOptions,
    color: bool,
) -> Result<String, String> {
    let checked = session
        .check_view(expr, None)
        .map_err(|ds| render_diagnostics(session.sources(), &ds, color))?;
    let modules = &checked.compilation.modules;
    let print_one = |module: &Compiled| match options.ir_stage {
        IrStage::Lowered => ir::print(&module.ir),
        IrStage::Optimized => ir::print(&build::optimized(modules, module, false)),
    };

    let Some(view_module) = modules.iter().find(|m| m.name == checked.module) else {
        return Err(format!(
            "internal error: missing view module `{}`",
            checked.module
        ));
    };
    let phrase_ir = print_one(view_module);

    let session_modules: Vec<_> = modules
        .iter()
        .filter(|m| m.name != checked.module)
        .collect();
    if session_modules.is_empty() {
        return Ok(phrase_ir);
    }

    match options.scope {
        ViewScope::All => {
            let mut out = String::new();
            for module in session_modules {
                out.push_str(&print_one(module));
                out.push('\n');
            }
            out.push_str(&phrase_ir);
            Ok(out)
        }
        ViewScope::PhraseOnly => {
            let folded_lines: usize = session_modules
                .iter()
                .map(|m| print_one(m).lines().count())
                .sum();
            let unit = if folded_lines == 1 { "line" } else { "lines" };
            Ok(format!(
                "… {folded_lines} {unit} of session code\n{phrase_ir}"
            ))
        }
    }
}

#[cfg(feature = "vm")]
fn emit_bytecode(
    session: &mut Session,
    expr: &str,
    options: CodeViewOptions,
    release: bool,
    color: bool,
) -> Result<String, String> {
    let vm_override = TargetOverride {
        target: Some("vm".to_owned()),
        target_overridden: true,
        rt: Some(false),
        skip_backend_check_target: true,
        ..TargetOverride::default()
    };
    let checked = session
        .check_view(expr, Some(&vm_override))
        .map_err(|ds| render_diagnostics(session.sources(), &ds, color))?;
    if checked.entry_names.is_empty() {
        return Err("phrase defines no value binding to disassemble".to_owned());
    }
    let entries: Vec<MemoryName> = checked
        .entry_names
        .iter()
        .map(|name| MemoryName::new(&checked.module, name))
        .collect();
    let lowered = lower::lower(&checked.compilation, &entries, release)?;
    let entry = entries.last().expect("checked non-empty entry_names");
    let prepared = if let Some(root) = &lowered.root {
        tier1::prepare_rooted(&lowered.program, entry, root)
    } else {
        tier1::prepare(&lowered.program, entry)
    }
    .map_err(|err| format!("bytecode preparation error: {err}"))?;
    let scope = match options.scope {
        ViewScope::PhraseOnly => DisasmScope::PhraseOnly,
        ViewScope::All => DisasmScope::All,
    };
    Ok(prepared.disassemble(&checked.module, scope))
}

#[cfg(not(feature = "vm"))]
fn emit_bytecode(
    _session: &mut Session,
    _expr: &str,
    _options: CodeViewOptions,
    _release: bool,
    _color: bool,
) -> Result<String, String> {
    Err("`:bc` requires the built-in VM (`vm` feature disabled)".to_owned())
}

#[cfg(feature = "wasm-backends")]
fn emit_backend(
    session: &mut Session,
    short: &str,
    expr: &str,
    release: bool,
    color: bool,
) -> Result<String, String> {
    let host = FsHost::new();
    let mut disc_sources = SourceMap::default();
    let found = project::discover(&host, &mut disc_sources, &host.cwd, None)
        .ok()
        .flatten();
    let (backend, choice) = Selected::load_view_target(&host, found.as_ref(), short)
        .map_err(|d| render_diagnostics(session.sources(), &[d], color))?;
    let descriptor = backend.descriptor();
    let resolved = match &descriptor {
        Some(desc) => options::resolve(desc, Verb::Inspect, None, &BTreeMap::new())
            .map_err(|ds| render_diagnostics(session.sources(), &ds, color))?,
        None => options::ResolvedOptions::default(),
    };
    let stages_by_class = options::stages_by_class(descriptor.as_ref(), &resolved);
    builtin_cache::prepare_in(stages_by_class)
        .map_err(|d| render_diagnostics(session.sources(), &[d], color))?;
    let mut override_cfg = target_override(
        &backend,
        &choice,
        true,
        &resolved,
        stages_by_class,
        release,
        Vec::new(),
    );
    override_cfg.skip_backend_check_target = true;

    let checked = session
        .check_view(expr, Some(&override_cfg))
        .map_err(|ds| render_diagnostics(session.sources(), &ds, color))?;
    emit_backend_artifact(
        &host,
        session,
        &checked.module,
        &checked.compilation,
        backend,
        &choice,
        resolved,
        stages_by_class,
        release,
        color,
    )
}

#[cfg(feature = "wasm-backends")]
#[expect(clippy::too_many_arguments, reason = "backend emission plan inputs")]
fn emit_backend_artifact(
    host: &FsHost,
    session: &mut Session,
    module_name: &str,
    compilation: &Compilation,
    backend: Selected,
    choice: &options::TargetChoice,
    resolved: options::ResolvedOptions,
    stages_by_class: bool,
    release: bool,
    color: bool,
) -> Result<String, String> {
    let typescript = resolved.flag("typescript");
    let plan = BuildPlan {
        purpose: Purpose::Inspect,
        backend,
        target: choice.short().to_owned(),
        target_overridden: true,
        options: resolved,
        inspect_module: Some(module_name.to_owned()),
        out_dir: PathBuf::from("/repl/dist"),
        entries: Vec::new(),
        typescript,
        stages_by_class,
        suites: Vec::new(),
        extras: Extras {
            rt: stages_by_class,
            ..Extras::default()
        },
        release,
    };
    let emission = artifacts(host, session.sources_mut(), None, compilation, &plan);
    if emission
        .diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error)
    {
        return Err(render_diagnostics(
            session.sources(),
            &emission.diagnostics,
            color,
        ));
    }

    let stem = format!("{}.", module_name.replace('.', "/"));
    let primary = emission
        .artifacts
        .iter()
        .find(|a| {
            a.kind == ArtifactKind::Source
                && a.path.starts_with(&stem)
                && !a.path[stem.len()..].contains('.')
        })
        .or_else(|| {
            emission
                .artifacts
                .iter()
                .find(|a| a.kind == ArtifactKind::Source && a.path.contains(&stem))
        })
        .or_else(|| {
            emission
                .artifacts
                .iter()
                .find(|a| a.kind == ArtifactKind::Source)
        });
    let Some(artifact) = primary else {
        return Err(format!(
            "backend emitted no source artifact for `{module_name}`"
        ));
    };
    String::from_utf8(artifact.contents.clone())
        .map_err(|_| format!("emitted representation `{}` is not UTF-8", artifact.path))
}

#[cfg(not(feature = "wasm-backends"))]
fn emit_backend(
    _session: &mut Session,
    short: &str,
    _expr: &str,
    _release: bool,
    _color: bool,
) -> Result<String, String> {
    Err(format!(
        "`:{short}` requires WebAssembly backend support (`wasm-backends` feature disabled)"
    ))
}
