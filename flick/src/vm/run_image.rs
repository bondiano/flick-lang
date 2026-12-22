//! Standalone `.fvm` image execution, live console streaming, and exit outcome reporting.

use std::io::{self, Write as _};
use std::path::Path;
use std::process::ExitCode;
use std::{env, fs};

use flick_backend::Verb;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::Project;
use flick_core::source::SourceMap;
use flick_vm::ffi::link_program;
use flick_vm::image::{
    VmImage, execute_sandboxed_image_main_engine_with_sink,
    execute_sandboxed_image_main_native_with_sink, execute_sandboxed_image_main_with_sink,
};
use flick_vm::plugins::Linked;
use flick_vm::reference::{ExecutionReport, Heap, HostMode, ProgramOutcome};
use flick_vm::runtime::Service;
use flick_vm::sandbox::{CapabilitySet, SandboxConfig};
use flick_vm::stdlib::{ConsoleSink, format_uncaught_cause, format_uncaught_raised};

use super::signals::{finish_signalled, interruptible};
use super::{Execution, VmTier, extensions};
use crate::args::{GlobalArguments, ProfileArgument, RunArguments};
use crate::report;

/// Streams VM console events directly to the process stdout/stderr in execution
/// order, flushing each write so piped and merged streams stay ordered and live.
#[derive(Debug, Default)]
pub(super) struct StdioConsoleSink;

impl ConsoleSink for StdioConsoleSink {
    fn write_stdout(&mut self, text: &str) {
        let mut stdout = io::stdout().lock();
        let _ = stdout.write_all(text.as_bytes());
        let _ = stdout.flush();
    }

    fn write_stderr(&mut self, text: &str) {
        let mut stderr = io::stderr().lock();
        let _ = stderr.write_all(text.as_bytes());
        let _ = stderr.flush();
    }
}

fn read_image(path: &Path) -> Result<VmImage, Diagnostic> {
    let bytes = fs::read(path).map_err(|err| {
        Diagnostic::new(
            codes::P013,
            Severity::Error,
            format!("cannot read VM image `{}`: {err}", path.display()),
        )
    })?;
    VmImage::decode(&bytes).map_err(|err| {
        Diagnostic::new(
            codes::P012,
            Severity::Error,
            format!("invalid VM image `{}`: {err}", path.display()),
        )
    })
}

pub(super) fn run_image(
    path: &Path,
    execution: Execution,
    options: &RunArguments,
    project: Option<&Project>,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    match read_image(path) {
        Ok(image) => run_loaded(
            &image,
            &path.display().to_string(),
            execution,
            options,
            project,
            sources,
            global,
        ),
        Err(diagnostic) => {
            report::render(global, sources, &[diagnostic]);
            ExitCode::from(1)
        }
    }
}

/// Runs the program `--program` names from the `--store` directory: its
/// closure is checked and its image restored without any source.
pub(super) fn run_pinned(options: &RunArguments, global: &GlobalArguments) -> ExitCode {
    let sources = SourceMap::default();
    let last = |name: &str| (options.backend_options.get(name)).and_then(|values| values.last());
    let release = options.profile == Some(ProfileArgument::Release);
    let restored = match (last("store"), last("program")) {
        (Some(store), Some(root)) => {
            let store = env::current_dir().unwrap_or_default().join(store);
            super::pin::restore(&store, root, release).map(|image| (image, root))
        }
        _ => Err(Diagnostic::new(
            codes::P007,
            Severity::Error,
            "`--program` restores a program from a `--store` directory",
        )),
    };
    let execution = super::resolve_execution(
        Verb::Run,
        options.vm_tier.as_deref(),
        &options.backend_options,
        None,
    );
    let diagnostics = match (restored, execution) {
        (Ok((image, root)), Ok(execution)) => {
            let label = format!("program {root}");
            return run_loaded(&image, &label, execution, options, None, &sources, global);
        }
        (Err(diagnostic), _) => vec![diagnostic],
        (_, Err(diagnostics)) => diagnostics,
    };
    report::render(global, &sources, &diagnostics);
    report::exit_code(&diagnostics)
}

fn run_loaded(
    image: &VmImage,
    label: &str,
    execution: Execution,
    options: &RunArguments,
    project: Option<&Project>,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    let fail = |diagnostics: &[Diagnostic]| {
        report::render(global, sources, diagnostics);
        report::exit_code(diagnostics)
    };
    let Some(entry) = options
        .entry
        .as_deref()
        .map(|module| MemoryName::new(module, "main"))
        .or_else(|| image.entry().cloned())
    else {
        let diagnostic = Diagnostic::new(
            codes::P011,
            Severity::Error,
            format!("VM image `{label}` has no `main` entry; pass `--entry Module`"),
        );
        report::render(global, sources, &[diagnostic]);
        return ExitCode::from(1);
    };
    let tier = execution.tier;
    if let Err(err) = image.check_runtime(execution.runtime, &entry) {
        let diagnostic = Diagnostic::new(codes::P012, Severity::Error, err.to_string());
        report::render(global, sources, &[diagnostic]);
        return ExitCode::from(1);
    }
    let capabilities = match extensions::capabilities(Verb::Run, &options.backend_options, project)
    {
        Ok(capabilities) => capabilities,
        Err(diagnostics) => return fail(&diagnostics),
    };
    if let Err(err) = link_program(image.program(), capabilities) {
        return super::run_attach::render_ffi_link_error(&err, sources, global);
    }
    let linked = match link_plugins(image, &entry, execution, options, capabilities) {
        Ok(linked) => linked,
        Err(diagnostic) => return fail(&[diagnostic]),
    };
    if let Some(plugins) = linked {
        return extensions::run(
            tier,
            image.program(),
            image.root_layer(),
            &entry,
            &plugins,
            capabilities,
            options.args.clone(),
            sources,
            global,
        );
    }
    if let Some(attach_raw) = options.attach.as_deref() {
        return super::run_attach::execute_image_with_attach(
            attach_raw,
            options.attach_token_file.clone(),
            execution,
            image,
            &entry,
            options.args.clone(),
            sources,
            global,
        );
    }
    let sandbox = SandboxConfig::unrestricted().with_capabilities(capabilities);
    let execute = match tier {
        VmTier::Reference => execute_sandboxed_image_main_with_sink,
        VmTier::Engine => execute_sandboxed_image_main_engine_with_sink,
        VmTier::EngineNative => execute_sandboxed_image_main_native_with_sink,
    };
    let mut heap = Heap::new();
    let mut console_sink = StdioConsoleSink;
    let (result, signal) = interruptible(|| {
        execute(
            &mut heap,
            image,
            &entry,
            HostMode::LiveOs,
            options.args.clone(),
            &mut console_sink,
            &sandbox,
        )
    });
    match result {
        Ok(report) => finish_signalled(&mut heap, report, signal),
        Err(err) => fail(&[Diagnostic::new(
            codes::P012,
            Severity::Error,
            err.to_string(),
        )]),
    }
}

/// Links the plugins `image` carries; `None` when it carries none, as an
/// image with saved state does. An image that calls a plugin it does not
/// carry fails here.
fn link_plugins(
    image: &VmImage,
    entry: &MemoryName,
    execution: Execution,
    options: &RunArguments,
    capabilities: CapabilitySet,
) -> Result<Option<Linked>, Diagnostic> {
    let carried = image.plugins();
    if options.attach.is_some() {
        extensions::refuse(carried, "`--attach`")?;
        if capabilities != CapabilitySet::all() {
            let message = "`--attach` to a `.fvm` image takes no capability options";
            return Err(Diagnostic::new(codes::P012, Severity::Error, message));
        }
    }
    if !execution.runtime.has(Service::VmPlugins) {
        let route = format!("the runtime `{}`", execution.runtime.distribution);
        extensions::refuse(carried, &route)?;
    }
    if image.needs_bridge(entry) {
        extensions::refuse(carried, "the JS host bridge")?;
    }
    let interfaces = || image.declared_interfaces();
    let linked = extensions::link(carried, interfaces, image.program(), capabilities)?;
    Ok(linked.filter(|_| !carried.is_empty()))
}

pub(super) fn finish_report(heap: &mut Heap, report: ExecutionReport) -> ExitCode {
    if !report.stdout.is_empty() {
        let mut stdout = io::stdout().lock();
        let _ = stdout.write_all(report.stdout.as_bytes());
        let _ = stdout.flush();
    }
    if !report.stderr.is_empty() {
        let mut stderr = io::stderr().lock();
        let _ = stderr.write_all(report.stderr.as_bytes());
        let _ = stderr.flush();
    }
    match report.outcome {
        ProgramOutcome::Returned(value) => {
            if let Err(err) = heap.drop_value(value) {
                eprintln!("vm error: failed to drop return value: {err}");
                return ExitCode::from(1);
            }
            if let Err(leak) = heap.finish() {
                eprintln!("vm error: memory leak on exit: {leak}");
                return ExitCode::from(1);
            }
            ExitCode::SUCCESS
        }
        ProgramOutcome::Raised(value) => {
            let formatted = format_uncaught_raised(heap, &value);
            let _ = heap.drop_value(value);
            let _ = heap.finish();
            eprintln!("{formatted}");
            ExitCode::from(1)
        }
        ProgramOutcome::Failed(cause) => {
            let formatted = format_uncaught_cause(heap, &cause);
            let _ = heap.drop_cause(cause);
            let _ = heap.finish();
            eprintln!("{formatted}");
            ExitCode::from(1)
        }
        ProgramOutcome::Fault(err) => {
            let _ = heap.finish();
            eprintln!("vm error: {err}");
            ExitCode::from(1)
        }
    }
}
