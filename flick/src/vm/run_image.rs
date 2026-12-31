//! Standalone `.fvm` image execution, live console streaming, and exit outcome reporting.

use std::io::{self, Write as _};
use std::path::Path;
use std::process::ExitCode;
use std::{env, fs};

use flick_backend::Verb;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::memory::Name as MemoryName;
use flick_core::source::SourceMap;
use flick_vm::ffi::link_program;
use flick_vm::image::{
    ImageError, VmImage, execute_image_main_engine_with_sink, execute_image_main_native_with_sink,
    execute_image_main_with_sink, execute_sandboxed_image_main_engine_with_plugins,
    execute_sandboxed_image_main_engine_with_sink,
    execute_sandboxed_image_main_native_with_plugins,
    execute_sandboxed_image_main_native_with_sink, execute_sandboxed_image_main_with_plugins,
    execute_sandboxed_image_main_with_sink,
};
use flick_vm::plugins::Linked;
use flick_vm::reference::{ExecutionReport, Heap, HostMode, ProgramOutcome};
use flick_vm::runner::log_memory;
use flick_vm::runtime::Service;
use flick_vm::sandbox::{CapabilitySet, SandboxConfig};
use flick_vm::stdlib::{ConsoleSink, format_uncaught_cause, format_uncaught_raised};

use super::descriptor::exec_tier;
use super::signals::{finish_signalled, interruptible};
use super::{VmTier, extensions};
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
    execution: super::Execution,
    capabilities: CapabilitySet,
    options: &RunArguments,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    match read_image(path) {
        Ok(image) => run_loaded(
            &image,
            &path.display().to_string(),
            Some(path),
            execution,
            capabilities,
            options,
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
        (Ok((image, root)), Ok(execution)) => match extensions::capabilities(options, None) {
            Ok(capabilities) => {
                let label = format!("program {root}");
                return run_loaded(
                    &image,
                    &label,
                    None,
                    execution,
                    capabilities,
                    options,
                    &sources,
                    global,
                );
            }
            Err(diagnostics) => diagnostics,
        },
        (Err(diagnostic), _) => vec![diagnostic],
        (_, Err(diagnostics)) => diagnostics,
    };
    report::render(global, &sources, &diagnostics);
    report::exit_code(&diagnostics)
}

#[expect(clippy::too_many_arguments, reason = "standalone VM image execution")]
fn run_loaded(
    image: &VmImage,
    label: &str,
    file: Option<&Path>,
    execution: super::Execution,
    capabilities: CapabilitySet,
    options: &RunArguments,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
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
    if let Err(err) = link_program(image.program(), capabilities) {
        return super::run_attach::render_ffi_link_error(&err, sources, global);
    }
    if let Some(attach_raw) = options.attach.as_deref() {
        return super::run_attach::execute_image_with_attach(
            attach_raw,
            options.attach_token_file.clone(),
            execution,
            capabilities,
            image,
            &entry,
            options.args.clone(),
            sources,
            global,
        );
    }
    let linked = if execution.runtime.has(Service::VmPlugins) {
        match extensions::link_image(image, capabilities) {
            Ok(linked) => linked,
            Err(diagnostic) => {
                report::render(global, sources, &[diagnostic]);
                return ExitCode::from(1);
            }
        }
    } else {
        None
    };
    let sandbox = (linked.is_some() || capabilities != CapabilitySet::all())
        .then(|| SandboxConfig::unrestricted().with_capabilities(capabilities));
    execute_image_tier(
        tier,
        image,
        file,
        &entry,
        sandbox.as_ref(),
        linked.as_ref(),
        options.args.clone(),
        sources,
        global,
    )
}

#[expect(clippy::too_many_arguments, reason = "standalone VM image execution")]
fn execute_image_tier(
    tier: VmTier,
    image: &VmImage,
    file: Option<&Path>,
    entry: &MemoryName,
    sandbox: Option<&SandboxConfig>,
    plugins: Option<&Linked>,
    program_args: Vec<String>,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    let mut heap = Heap::new();
    let mut console_sink = StdioConsoleSink;
    let (result, signal) = interruptible(|| match (sandbox, plugins) {
        (Some(sandbox), Some(plugins)) => execute_image_with_plugins(
            tier,
            &mut heap,
            image,
            entry,
            program_args,
            &mut console_sink,
            sandbox,
            plugins,
        ),
        _ => execute_image_without_plugins(
            tier,
            &mut heap,
            image,
            entry,
            program_args,
            &mut console_sink,
            sandbox,
        ),
    });
    let report = match result {
        Ok(report) => report,
        Err(err) => {
            let diagnostic = Diagnostic::new(codes::P012, Severity::Error, err.to_string());
            report::render(global, sources, &[diagnostic]);
            return ExitCode::from(1);
        }
    };
    let exit = finish_signalled(&mut heap, report, signal);
    if let Some(file) = file {
        log_memory(file, exec_tier(tier), &heap);
    }
    exit
}

#[expect(clippy::too_many_arguments, reason = "plugin VM image runner")]
fn execute_image_with_plugins(
    tier: VmTier,
    heap: &mut Heap,
    image: &VmImage,
    entry: &MemoryName,
    program_args: Vec<String>,
    console_sink: &mut StdioConsoleSink,
    sandbox: &SandboxConfig,
    plugins: &Linked,
) -> Result<ExecutionReport, ImageError> {
    match tier {
        VmTier::Reference => execute_sandboxed_image_main_with_plugins(
            heap,
            image,
            entry,
            HostMode::LiveOs,
            program_args,
            console_sink,
            sandbox,
            plugins,
        ),
        VmTier::Engine => execute_sandboxed_image_main_engine_with_plugins(
            heap,
            image,
            entry,
            HostMode::LiveOs,
            program_args,
            console_sink,
            sandbox,
            plugins,
        ),
        VmTier::EngineNative => execute_sandboxed_image_main_native_with_plugins(
            heap,
            image,
            entry,
            HostMode::LiveOs,
            program_args,
            console_sink,
            sandbox,
            plugins,
        ),
    }
}

fn execute_image_without_plugins(
    tier: VmTier,
    heap: &mut Heap,
    image: &VmImage,
    entry: &MemoryName,
    program_args: Vec<String>,
    console_sink: &mut StdioConsoleSink,
    sandbox: Option<&SandboxConfig>,
) -> Result<ExecutionReport, ImageError> {
    match (tier, sandbox) {
        (VmTier::Reference, Some(sandbox)) => execute_sandboxed_image_main_with_sink(
            heap,
            image,
            entry,
            HostMode::LiveOs,
            program_args,
            console_sink,
            sandbox,
        ),
        (VmTier::Engine, Some(sandbox)) => execute_sandboxed_image_main_engine_with_sink(
            heap,
            image,
            entry,
            HostMode::LiveOs,
            program_args,
            console_sink,
            sandbox,
        ),
        (VmTier::EngineNative, Some(sandbox)) => execute_sandboxed_image_main_native_with_sink(
            heap,
            image,
            entry,
            HostMode::LiveOs,
            program_args,
            console_sink,
            sandbox,
        ),
        (VmTier::Reference, None) => execute_image_main_with_sink(
            heap,
            image,
            entry,
            u64::MAX,
            HostMode::LiveOs,
            program_args,
            console_sink,
        ),
        (VmTier::Engine, None) => execute_image_main_engine_with_sink(
            heap,
            image,
            entry,
            u64::MAX,
            HostMode::LiveOs,
            program_args,
            console_sink,
        ),
        (VmTier::EngineNative, None) => execute_image_main_native_with_sink(
            heap,
            image,
            entry,
            u64::MAX,
            HostMode::LiveOs,
            program_args,
            console_sink,
        ),
    }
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
