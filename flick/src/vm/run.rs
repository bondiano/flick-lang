//! In-process `flick run --target vm` execution on `flick_vm::{reference, engine, engine::native}`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::slice;

use flick_backend::Verb;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::{self, Compiled, Project};
use flick_core::source::SourceMap;
use flick_vm::engine::{self, PrepareError, native};
use flick_vm::ffi::link_program;
use flick_vm::image::{IMAGE_MAGIC, PreparedImage};
use flick_vm::reference::{
    Heap, HostMode, execute_main_program_outcome_with_bridge,
    execute_main_program_outcome_with_sink, execute_rooted_main_program_outcome_with_bridge,
    execute_rooted_main_program_outcome_with_sink,
};
use flick_vm::runtime::Service;
use flick_vm::stdlib::HostBridge;

use super::run_attach::{dispatch_attached_source, needs_bridge, render_ffi_link_error};
use super::run_image::{StdioConsoleSink, finish_report, run_image};
use super::signals::{finish_signalled, interruptible};
use super::{VmTier, extensions, lower, resolve_execution, target_override};
use crate::args::{GlobalArguments, RunArguments};
use crate::backends::options;
use crate::commands::build;
use crate::commands::check::select;
use crate::sources::FsHost;
use crate::{builtins, package_cache, report};

enum RunSource {
    Image(PathBuf, Option<Box<Project>>),
    Standalone {
        path: PathBuf,
        project: Option<Box<Project>>,
    },
    Project {
        project: Box<Project>,
        roots: Vec<PathBuf>,
        entry_module: String,
    },
}

fn is_image_path(cwd: &Path, name: &str) -> bool {
    if Path::new(name)
        .extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("fvm"))
    {
        return true;
    }
    let candidate = cwd.join(name);
    if !candidate.is_file() {
        return false;
    }
    // the loader says what it cannot do with a prepared image
    fs::read(&candidate)
        .is_ok_and(|bytes| bytes.starts_with(IMAGE_MAGIC) || PreparedImage::is_one(&bytes))
}

fn is_standalone_path(cwd: &Path, name: &str) -> bool {
    let candidate = cwd.join(name);
    candidate.is_file()
        || Path::new(name)
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("fl"))
}

fn resolve_entry_module(project: &Project, options: &RunArguments) -> Result<String, Diagnostic> {
    if let Some(module) = &options.entry {
        return Ok(module.clone());
    }
    let entries = &project.config.entries;
    let listed = || {
        entries
            .iter()
            .map(|e| format!("`{}`", e.name))
            .collect::<Vec<_>>()
            .join(", ")
    };
    match (&options.name, entries.as_slice()) {
        (_, []) => Err(Diagnostic::new(
            codes::P007,
            Severity::Error,
            "a library has no `main` to run: give `--entry App.Main`",
        )),
        (Some(name), _) => entries
            .iter()
            .find(|e| &e.name == name)
            .map(|e| e.module.clone())
            .ok_or_else(|| {
                Diagnostic::new(
                    codes::P007,
                    Severity::Error,
                    format!(
                        "the project has no entry `{name}`; its entries: {}",
                        listed()
                    ),
                )
            }),
        (None, [only]) => Ok(only.module.clone()),
        (None, _) => Err(Diagnostic::new(
            codes::P007,
            Severity::Error,
            format!(
                "the project has several entries; name the one to run: {}",
                listed()
            ),
        )),
    }
}

fn resolve_source(
    host: &FsHost,
    sources: &mut SourceMap,
    options: &RunArguments,
    global: &GlobalArguments,
) -> Result<RunSource, Vec<Diagnostic>> {
    let explicit = global.project.as_deref().map(Path::new);
    let discovered = project::discover(host, sources, &host.cwd, explicit).map_err(|d| vec![d])?;
    if let Some(name) = &options.name {
        let is_project_entry = discovered
            .as_ref()
            .is_some_and(|p| p.config.entries.iter().any(|e| &e.name == name));
        if !is_project_entry && is_image_path(&host.cwd, name) {
            let path = project::normalize(&host.cwd.join(name));
            return Ok(RunSource::Image(path, discovered.map(Box::new)));
        }
        if options.entry.is_none() && !is_project_entry && is_standalone_path(&host.cwd, name) {
            let path = project::normalize(&host.cwd.join(name));
            return Ok(RunSource::Standalone {
                path,
                project: discovered.map(Box::new),
            });
        }
    }
    let Some(project) = discovered else {
        let message = format!(
            "no `{}` in the working directory or any parent (pass a `.fl` file or `.fvm` image path to run standalone)",
            project::CONFIG_FILE
        );
        return Err(vec![project::no_project(message)]);
    };
    let entry_module = resolve_entry_module(&project, options).map_err(|d| vec![d])?;
    let (_, roots) =
        select(host, sources, Some(&project.root.to_string_lossy()), &[]).map_err(|d| vec![d])?;
    Ok(RunSource::Project {
        project: Box::new(project),
        roots,
        entry_module,
    })
}

pub(super) fn run(options: &RunArguments, global: &GlobalArguments) -> ExitCode {
    if options.attach_token_file.is_some() && options.attach.is_none() {
        let diag = Diagnostic::new(
            codes::P007,
            Severity::Error,
            "`--attach-token-file` requires `--attach`",
        );
        report::render(global, &SourceMap::default(), &[diag]);
        return ExitCode::from(2);
    }
    if options.backend_options.contains_key("program") {
        return super::run_image::run_pinned(options, global);
    }
    if options.backend_options.contains_key("code") {
        return super::code::run(options, global);
    }
    let host = FsHost::new();
    let mut sources = SourceMap::default();
    let run_source = match resolve_source(&host, &mut sources, options, global) {
        Ok(source) => source,
        Err(diagnostics) => {
            report::render(global, &sources, &diagnostics);
            return report::exit_code(&diagnostics);
        }
    };
    let project_ref = match &run_source {
        RunSource::Image(_, project) | RunSource::Standalone { project, .. } => project.as_deref(),
        RunSource::Project { project, .. } => Some(project.as_ref()),
    };
    let execution = match resolve_execution(
        Verb::Run,
        options.vm_tier.as_deref(),
        &options.backend_options,
        project_ref,
    ) {
        Ok(tier) => tier,
        Err(diagnostics) => {
            report::render(global, &sources, &diagnostics);
            return report::exit_code(&diagnostics);
        }
    };
    if global.verbose {
        eprintln!("VM runtime: {}", execution.runtime.distribution);
    }
    if let RunSource::Image(path, _) = &run_source {
        let capabilities = match extensions::capabilities(options, project_ref) {
            Ok(capabilities) => capabilities,
            Err(diagnostics) => {
                report::render(global, &sources, &diagnostics);
                return report::exit_code(&diagnostics);
            }
        };
        return run_image(path, execution, capabilities, options, &sources, global);
    }
    run_source_program(
        &host,
        &mut sources,
        &run_source,
        project_ref,
        execution,
        options,
        global,
    )
}

fn run_source_program(
    host: &FsHost,
    sources: &mut SourceMap,
    run_source: &RunSource,
    project_ref: Option<&Project>,
    execution: super::Execution,
    options: &RunArguments,
    global: &GlobalArguments,
) -> ExitCode {
    let target_overridden = options::resolve_target(options.target.as_deref(), project_ref)
        .is_ok_and(|(_, overridden)| overridden);
    if let Err(diagnostic) = builtins::prepare_to_lower(false) {
        report::render(global, sources, &[diagnostic]);
        return ExitCode::from(2);
    }
    let (roots, explicit_entry) = match run_source {
        RunSource::Image(..) => unreachable!("handled above"),
        RunSource::Standalone { path, .. } => (vec![path.clone()], None),
        RunSource::Project {
            roots,
            entry_module,
            ..
        } => (roots.clone(), Some(entry_module.as_str())),
    };
    let compilation = match compile_vm_source(
        host,
        sources,
        project_ref,
        &roots,
        target_overridden,
        options.no_native_overrides,
        global,
    ) {
        Ok(c) => c,
        Err(code) => return code,
    };
    let entry_module = match find_entry_module(&compilation.modules, &roots, explicit_entry) {
        Ok(name) => name,
        Err(diagnostic) => {
            report::render(global, sources, slice::from_ref(&diagnostic));
            return report::exit_code(slice::from_ref(&diagnostic));
        }
    };
    let release = build::release(options.profile, project_ref.map(|p| &p.config.build));
    let entry = MemoryName::new(&entry_module, "main");
    let lowered = match lower::lower_for_run(
        &compilation,
        slice::from_ref(&entry),
        release,
        options.attach.is_some(),
    ) {
        Ok(lowered) => lowered,
        Err(err) => {
            let diagnostic = super::check::lowering_failed(&err);
            report::render(global, sources, &[diagnostic]);
            return ExitCode::from(1);
        }
    };
    dispatch_lowered_run(
        host,
        release,
        options,
        project_ref,
        execution,
        &compilation.modules,
        &lowered,
        &entry,
        sources,
        global,
    )
}

fn compile_vm_source(
    host: &FsHost,
    sources: &mut SourceMap,
    project_ref: Option<&Project>,
    roots: &[PathBuf],
    target_overridden: bool,
    no_native_overrides: bool,
    global: &GlobalArguments,
) -> Result<project::Compilation, ExitCode> {
    let override_cfg = target_override(target_overridden, false, Vec::new(), no_native_overrides);
    let (mut diagnostics, mut compilation) =
        package_cache::compile_for(host, sources, project_ref, roots, Some(&override_cfg), None);
    if global.warnings_as_errors {
        diagnostics = report::promote(&diagnostics);
    }
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        report::render(global, sources, &diagnostics);
        return Err(report::exit_code(&diagnostics));
    }
    compilation.modules.retain(|c| !c.test);
    build::hooks::ir(project_ref, &mut compilation, &mut diagnostics);
    if global.warnings_as_errors {
        diagnostics = report::promote(&diagnostics);
    }
    if !diagnostics.is_empty() {
        report::render(global, sources, &diagnostics);
        if diagnostics.iter().any(|d| d.severity == Severity::Error) {
            return Err(report::exit_code(&diagnostics));
        }
    }
    Ok(compilation)
}

#[expect(clippy::too_many_arguments, reason = "compiled VM run dispatch inputs")]
fn dispatch_lowered_run(
    host: &FsHost,
    release: bool,
    options: &RunArguments,
    project_ref: Option<&Project>,
    execution: super::Execution,
    compiled_modules: &[Compiled],
    lowered: &lower::LoweredProgram,
    entry: &MemoryName,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    let super::Execution { tier, runtime, .. } = execution;
    if let Err(diagnostic) =
        super::check::check_lowered(runtime, lowered, slice::from_ref(entry), compiled_modules)
    {
        report::render(global, sources, &[diagnostic]);
        return ExitCode::from(1);
    }
    let capabilities = match extensions::capabilities(options, project_ref) {
        Ok(capabilities) => capabilities,
        Err(diagnostics) => {
            report::render(global, sources, &diagnostics);
            return report::exit_code(&diagnostics);
        }
    };
    if let Err(err) = link_program(&lowered.program, capabilities) {
        return render_ffi_link_error(&err, sources, global);
    }
    let plugin_project = project_ref.filter(|_| runtime.has(Service::VmPlugins));
    let needs_bridge = needs_bridge(&lowered.program, entry, lowered.root.as_ref());
    if let Some(attach_raw) = options.attach.as_deref() {
        return dispatch_attached_source(
            attach_raw,
            options,
            execution,
            capabilities,
            plugin_project,
            needs_bridge,
            compiled_modules,
            lowered,
            entry,
            sources,
            global,
        );
    }
    let linked = match extensions::link(plugin_project, compiled_modules, lowered, capabilities) {
        Ok(linked) => linked,
        Err(diagnostic) => {
            report::render(global, sources, slice::from_ref(&diagnostic));
            return ExitCode::from(1);
        }
    };
    if let Some(plugins) = linked {
        // shortcut: the JS host bridge runs outside the sandbox and links no VM plugin
        if needs_bridge {
            let diagnostic = Diagnostic::new(
                codes::P012,
                Severity::Error,
                "a run with VM plugins or capability options does not support `foreign` calls \
                 through the JS host bridge",
            );
            report::render(global, sources, &[diagnostic]);
            return ExitCode::from(1);
        }
        let args = options.args.clone();
        return extensions::run(
            tier,
            lowered,
            entry,
            &plugins,
            capabilities,
            args,
            sources,
            global,
        );
    }
    if needs_bridge && (tier == VmTier::Reference || !execution.explicit_tier) {
        return execute_reference_with_bridge(lowered, entry, sources, global);
    }
    if let Some(profile_path) = super::run_profile::requested_path(host, options) {
        return super::run_profile::execute_recording(
            &profile_path,
            tier,
            release,
            compiled_modules,
            lowered,
            entry,
            options,
            sources,
            global,
        );
    }
    execute_lowered(tier, lowered, entry, options.args.clone(), sources, global)
}

fn execute_lowered(
    tier: VmTier,
    lowered: &lower::LoweredProgram,
    entry: &MemoryName,
    program_args: Vec<String>,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    match tier {
        VmTier::Reference => execute_reference(lowered, entry, program_args),
        VmTier::Engine | VmTier::EngineNative => execute_bytecode_tier(
            lowered,
            entry,
            tier == VmTier::EngineNative,
            program_args,
            sources,
            global,
        ),
    }
}

fn find_entry_module(
    modules: &[Compiled],
    roots: &[PathBuf],
    explicit: Option<&str>,
) -> Result<String, Diagnostic> {
    if let Some(name) = explicit {
        if modules
            .iter()
            .any(|m| m.name == name && m.interface.outline().exports_value("main"))
        {
            return Ok(name.to_owned());
        }
        return Err(Diagnostic::new(
            codes::P011,
            Severity::Error,
            format!("entry module `{name}` does not export `main`"),
        ));
    }
    let mains: Vec<&Compiled> = modules
        .iter()
        .filter(|m| roots.contains(&m.path) && m.interface.outline().exports_value("main"))
        .collect();
    match mains.as_slice() {
        [only] => Ok(only.name.clone()),
        [] => Err(Diagnostic::new(
            codes::P011,
            Severity::Error,
            "no module exports `main`",
        )),
        _ => Err(Diagnostic::new(
            codes::P011,
            Severity::Error,
            "multiple modules export `main`",
        )),
    }
}

fn execute_reference(
    lowered: &lower::LoweredProgram,
    entry: &MemoryName,
    program_args: Vec<String>,
) -> ExitCode {
    let mut heap = Heap::new();
    let mut console_sink = StdioConsoleSink;
    let report = match &lowered.root {
        Some(root) => execute_rooted_main_program_outcome_with_sink(
            &mut heap,
            &lowered.program,
            entry,
            root,
            u64::MAX,
            HostMode::LiveOs,
            program_args,
            &mut console_sink,
        ),
        None => execute_main_program_outcome_with_sink(
            &mut heap,
            &lowered.program,
            entry,
            u64::MAX,
            HostMode::LiveOs,
            program_args,
            &mut console_sink,
        ),
    };
    finish_report(&mut heap, report)
}

fn execute_reference_with_bridge(
    lowered: &lower::LoweredProgram,
    entry: &MemoryName,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    let mut bridge = match HostBridge::new() {
        Ok(b) => b,
        Err(err) => {
            let diagnostic = Diagnostic::new(codes::P015, Severity::Error, err.to_string());
            report::render(global, sources, &[diagnostic]);
            return ExitCode::from(1);
        }
    };
    let mut heap = Heap::new();
    let report = match &lowered.root {
        Some(root) => execute_rooted_main_program_outcome_with_bridge(
            &mut heap,
            &lowered.program,
            entry,
            root,
            u64::MAX,
            HostMode::LiveOs,
            &mut bridge,
        ),
        None => execute_main_program_outcome_with_bridge(
            &mut heap,
            &lowered.program,
            entry,
            u64::MAX,
            HostMode::LiveOs,
            &mut bridge,
        ),
    };
    drop(bridge);
    finish_report(&mut heap, report)
}

fn execute_bytecode_tier(
    lowered: &lower::LoweredProgram,
    entry: &MemoryName,
    use_native: bool,
    program_args: Vec<String>,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    let mut heap = Heap::new();
    let mut console_sink = StdioConsoleSink;
    let (result, signal) = interruptible(|| match (use_native, &lowered.root) {
        (true, Some(root)) => native::execute_rooted_main_program_outcome_with_sink(
            &mut heap,
            &lowered.program,
            entry,
            root,
            u64::MAX,
            HostMode::LiveOs,
            program_args,
            &mut console_sink,
        ),
        (true, None) => native::execute_main_program_outcome_with_sink(
            &mut heap,
            &lowered.program,
            entry,
            u64::MAX,
            HostMode::LiveOs,
            program_args,
            &mut console_sink,
        ),
        (false, Some(root)) => engine::execute_rooted_main_program_outcome_with_sink(
            &mut heap,
            &lowered.program,
            entry,
            root,
            u64::MAX,
            HostMode::LiveOs,
            program_args,
            &mut console_sink,
        ),
        (false, None) => engine::execute_main_program_outcome_with_sink(
            &mut heap,
            &lowered.program,
            entry,
            u64::MAX,
            HostMode::LiveOs,
            program_args,
            &mut console_sink,
        ),
    });
    match result {
        Ok(report) => finish_signalled(&mut heap, report, signal),
        Err(err) => prepare_failure(&err, sources, global),
    }
}

/// Reports bytecode the Engine cannot prepare, at its span when it has one.
pub(super) fn prepare_failure(
    err: &PrepareError,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    let files = sources.files().count();
    let diagnostic = super::check::preparation_failed(err, |file| (file.index() as usize) < files);
    report::render(global, sources, &[diagnostic]);
    ExitCode::from(1)
}
