//! Standalone execution of decoded [`VmImage`]s for `flick-vm` and Quickbin
//! executables, matching the stdio streaming, arguments, environment, and exit
//! codes of `flick run --target vm`.

use std::fs;
use std::io::{self, Write as _};
use std::path::Path;
use std::process::ExitCode;

use flick_core::ir::memory::Name;

use crate::engine::RunStats;
use crate::image::{
    VmImage, execute_sandboxed_image_main_engine_with_sink,
    execute_sandboxed_image_main_engine_with_sink_measured,
    execute_sandboxed_image_main_native_with_sink,
    execute_sandboxed_image_main_native_with_sink_measured, execute_sandboxed_image_main_with_sink,
};
use crate::quickbin::VmExecTier;
use crate::reference::{ExecutionReport, Heap, HostMode, ProgramOutcome};
use crate::sandbox::SandboxConfig;
use crate::stdlib::{ConsoleSink, format_uncaught_cause, format_uncaught_raised};

/// Destination for `--stats-json` execution counter output.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StatsTarget<'a> {
    /// Emit one JSON object line to stderr (keeping stdout clean for program output).
    Stderr,
    /// Write the JSON object to the given file path.
    File(&'a Path),
}

/// Streams VM console events directly to process stdout/stderr in execution
/// order, flushing each write so piped and merged streams stay ordered and live.
#[derive(Debug, Default)]
pub struct StdioConsoleSink;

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

/// Executes `image` under `sandbox` on `tier`, streaming console output and
/// returning the process [`ExitCode`] matching `flick run --target vm`.
pub fn run_standalone_image(
    image: &VmImage,
    entry_override: Option<&str>,
    tier: VmExecTier,
    sandbox: &SandboxConfig,
    program_args: Vec<String>,
) -> ExitCode {
    run_standalone_image_with_stats(image, entry_override, tier, sandbox, program_args, None)
}

/// Executes `image` under `sandbox` on `tier`, optionally collecting and
/// emitting deterministic [`RunStats`] JSON to `stats_target`.
///
/// When `stats_target` is `None`, execution uses the uninstrumented fast path
/// (`run_loop::<false>()`) with zero counter overhead.
pub fn run_standalone_image_with_stats(
    image: &VmImage,
    entry_override: Option<&str>,
    tier: VmExecTier,
    sandbox: &SandboxConfig,
    program_args: Vec<String>,
    stats_target: Option<StatsTarget<'_>>,
) -> ExitCode {
    crate::ensure_host_installed();
    let Some(entry) = entry_override
        .map(|module| Name::new(module, "main"))
        .or_else(|| image.entry().cloned())
    else {
        eprintln!("error: VM image has no `main` entry; pass `--entry Module`");
        return ExitCode::from(1);
    };

    let mut heap = Heap::new();
    let mut console_sink = StdioConsoleSink;
    match tier {
        VmExecTier::Reference => {
            match execute_sandboxed_image_main_with_sink(
                &mut heap,
                image,
                &entry,
                HostMode::LiveOs,
                program_args,
                &mut console_sink,
                sandbox,
            ) {
                Ok(report) => {
                    let exit = finish_execution_report(&mut heap, report);
                    if let Some(target) = stats_target {
                        let stats = RunStats::from_heap_only("reference", false, heap.stats());
                        return emit_stats(target, &stats, exit);
                    }
                    exit
                }
                Err(err) => {
                    eprintln!("error: {err}");
                    ExitCode::from(1)
                }
            }
        }
        VmExecTier::Engine | VmExecTier::EngineNative => {
            if let Some(target) = stats_target {
                let result = if tier == VmExecTier::EngineNative {
                    execute_sandboxed_image_main_native_with_sink_measured(
                        &mut heap,
                        image,
                        &entry,
                        HostMode::LiveOs,
                        program_args,
                        &mut console_sink,
                        sandbox,
                    )
                } else {
                    execute_sandboxed_image_main_engine_with_sink_measured(
                        &mut heap,
                        image,
                        &entry,
                        HostMode::LiveOs,
                        program_args,
                        &mut console_sink,
                        sandbox,
                    )
                };
                return match result {
                    Ok((report, mut stats)) => {
                        let exit = finish_execution_report(&mut heap, report);
                        stats.refresh_heap(heap.stats());
                        emit_stats(target, &stats, exit)
                    }
                    Err(err) => {
                        eprintln!("error: {err}");
                        ExitCode::from(1)
                    }
                };
            }
            let result = if tier == VmExecTier::EngineNative {
                execute_sandboxed_image_main_native_with_sink(
                    &mut heap,
                    image,
                    &entry,
                    HostMode::LiveOs,
                    program_args,
                    &mut console_sink,
                    sandbox,
                )
            } else {
                execute_sandboxed_image_main_engine_with_sink(
                    &mut heap,
                    image,
                    &entry,
                    HostMode::LiveOs,
                    program_args,
                    &mut console_sink,
                    sandbox,
                )
            };
            match result {
                Ok(report) => finish_execution_report(&mut heap, report),
                Err(err) => {
                    eprintln!("error: {err}");
                    ExitCode::from(1)
                }
            }
        }
    }
}

fn emit_stats(target: StatsTarget<'_>, stats: &RunStats, exit: ExitCode) -> ExitCode {
    if let Err(err) = write_stats_json(target, stats) {
        eprintln!("error: cannot write VM stats JSON: {err}");
        return ExitCode::from(1);
    }
    exit
}

/// Serializes `stats` as compact JSON followed by a newline and writes it to `target`.
pub fn write_stats_json(target: StatsTarget<'_>, stats: &RunStats) -> io::Result<()> {
    let mut payload = serde_json::to_string(stats).map_err(io::Error::other)?;
    payload.push('\n');
    match target {
        StatsTarget::Stderr => {
            let mut stderr = io::stderr().lock();
            stderr.write_all(payload.as_bytes())?;
            stderr.flush()
        }
        StatsTarget::File(path) => fs::write(path, payload),
    }
}

/// Finalizes a VM [`ExecutionReport`], flushing remaining buffered output,
/// formatting uncaught failures/defects/sandbox limits, verifying leak-free
/// heap teardown, and returning the matching process [`ExitCode`].
pub fn finish_execution_report(heap: &mut Heap, report: ExecutionReport) -> ExitCode {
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
