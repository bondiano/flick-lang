//! Standalone `.fvm` image execution, live console streaming, and exit outcome reporting.

use std::fs;
use std::io::{self, Write as _};
use std::path::Path;
use std::process::ExitCode;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::memory::Name as MemoryName;
use flick_core::source::SourceMap;
use flick_vm::ffi::link_program;
use flick_vm::image::{VmImage, execute_image_main_with_sink};
use flick_vm::sandbox::CapabilitySet;
use flick_vm::stdlib::{ConsoleSink, format_uncaught_cause, format_uncaught_raised};
use flick_vm::tier0::{ExecutionReport, Heap, HostMode, ProgramOutcome};
use flick_vm::{tier1, tier2};

use super::VmTier;
use super::signals::{finish_signalled, interruptible};
use crate::args::{GlobalArguments, RunArguments};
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

pub(super) fn run_image(
    path: &Path,
    tier: VmTier,
    options: &RunArguments,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    let bytes = match fs::read(path) {
        Ok(bytes) => bytes,
        Err(err) => {
            let diagnostic = Diagnostic::new(
                codes::P013,
                Severity::Error,
                format!("cannot read VM image `{}`: {err}", path.display()),
            );
            report::render(global, sources, &[diagnostic]);
            return ExitCode::from(1);
        }
    };
    let image = match VmImage::decode(&bytes) {
        Ok(image) => image,
        Err(err) => {
            let diagnostic = Diagnostic::new(
                codes::P012,
                Severity::Error,
                format!("invalid VM image `{}`: {err}", path.display()),
            );
            report::render(global, sources, &[diagnostic]);
            return ExitCode::from(1);
        }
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
            format!(
                "VM image `{}` has no `main` entry; pass `--entry Module`",
                path.display()
            ),
        );
        report::render(global, sources, &[diagnostic]);
        return ExitCode::from(1);
    };
    if let Err(err) = link_program(image.program(), CapabilitySet::all()) {
        return super::run_attach::render_ffi_link_error(&err, sources, global);
    }
    if let Some(attach_raw) = options.attach.as_deref() {
        return super::run_attach::execute_image_with_attach(
            attach_raw,
            options.attach_token_file.clone(),
            tier,
            &image,
            &entry,
            options.args.clone(),
            sources,
            global,
        );
    }
    let mut heap = Heap::new();
    let mut console_sink = StdioConsoleSink;
    match tier {
        VmTier::Tier0 => {
            let report = match execute_image_main_with_sink(
                &mut heap,
                &image,
                &entry,
                u64::MAX,
                HostMode::LiveOs,
                options.args.clone(),
                &mut console_sink,
            ) {
                Ok(report) => report,
                Err(err) => {
                    let diagnostic = Diagnostic::new(codes::P012, Severity::Error, err.to_string());
                    report::render(global, sources, &[diagnostic]);
                    return ExitCode::from(1);
                }
            };
            finish_report(&mut heap, report)
        }
        VmTier::Tier1 => execute_image_bytecode_tier(
            &mut heap,
            &image,
            &entry,
            false,
            options.args.clone(),
            sources,
            global,
        ),
        VmTier::Tier2 => execute_image_bytecode_tier(
            &mut heap,
            &image,
            &entry,
            true,
            options.args.clone(),
            sources,
            global,
        ),
    }
}

fn execute_image_bytecode_tier(
    heap: &mut Heap,
    image: &VmImage,
    entry: &MemoryName,
    use_tier2: bool,
    program_args: Vec<String>,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    if image.has_initialized_globals() {
        let label = if use_tier2 { "tier 2" } else { "tier 1" };
        let diagnostic = Diagnostic::new(
            codes::P012,
            Severity::Error,
            format!(
                "{label} does not support warm VM images with pre-initialized globals; \
                 run with `--vm-tier 0`"
            ),
        );
        report::render(global, sources, &[diagnostic]);
        return ExitCode::from(1);
    }
    let mut console_sink = StdioConsoleSink;
    let (result, signal) = interruptible(|| match (use_tier2, image.root_layer()) {
        (true, Some(root)) => tier2::execute_rooted_main_program_outcome_with_sink(
            heap,
            image.program(),
            entry,
            root,
            u64::MAX,
            HostMode::LiveOs,
            program_args,
            &mut console_sink,
        ),
        (true, None) => tier2::execute_main_program_outcome_with_sink(
            heap,
            image.program(),
            entry,
            u64::MAX,
            HostMode::LiveOs,
            program_args,
            &mut console_sink,
        ),
        (false, Some(root)) => tier1::execute_rooted_main_program_outcome_with_sink(
            heap,
            image.program(),
            entry,
            root,
            u64::MAX,
            HostMode::LiveOs,
            program_args,
            &mut console_sink,
        ),
        (false, None) => tier1::execute_main_program_outcome_with_sink(
            heap,
            image.program(),
            entry,
            u64::MAX,
            HostMode::LiveOs,
            program_args,
            &mut console_sink,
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
    finish_signalled(heap, report, signal)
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
