//! Standalone execution of decoded [`VmImage`]s for `flick-vm` and Quickbin
//! executables, matching the stdio streaming, arguments, environment, and exit
//! codes of `flick run --target vm`.

use std::env;
use std::fs;
use std::io::{self, Write as _};
use std::path::Path;
use std::process::ExitCode;

use flick_core::ir::memory::Name;

use crate::engine::RunStats;
use crate::image::{
    ImageError, PreparedImage, VmImage, execute_prepared_image, execute_prepared_image_measured,
    execute_sandboxed_image_main_engine_with_sink,
    execute_sandboxed_image_main_engine_with_sink_measured,
    execute_sandboxed_image_main_native_with_sink,
    execute_sandboxed_image_main_native_with_sink_measured, execute_sandboxed_image_main_with_sink,
    execute_sandboxed_image_main_with_sink_measured,
};
#[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
use crate::image::{
    execute_sandboxed_image_main_engine_with_plugins,
    execute_sandboxed_image_main_native_with_plugins, execute_sandboxed_image_main_with_plugins,
    link_image_plugins,
};
use crate::memory_log::{MEMORY_LOG, MemoryLog};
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
    run_standalone_image_with_stats(
        image,
        entry_override,
        tier,
        sandbox,
        program_args,
        None,
        None,
    )
}

/// Writes what a run on `heap` of the built file at `path` took, when
/// [`MEMORY_LOG`] names a file for it.
pub fn log_memory(path: &Path, tier: VmExecTier, heap: &Heap) {
    let Some(log) = env::var_os(MEMORY_LOG).filter(|it| !it.is_empty()) else {
        return;
    };
    let stats = heap.stats();
    let written = MemoryLog::new(path, tier, heap.storage(), stats.allocations).and_then(|it| {
        #[cfg(feature = "vm-plugins")]
        let it = it.with_teardown(stats);
        it.write(Path::new(&log))
    });
    if let Err(err) = written {
        eprintln!("error: the memory log was not written: {err}");
    }
}

/// Executes `image` under `sandbox` on `tier`, optionally collecting and
/// emitting deterministic [`RunStats`] JSON to `stats_target`.
///
/// When `stats_target` is `None`, execution uses the uninstrumented fast path
/// (`run_loop::<false>()`) with zero counter overhead.
///
/// `file` is the built file the image came from: a run of one writes a memory
/// log when [`MEMORY_LOG`] asks for it.
pub fn run_standalone_image_with_stats(
    image: &VmImage,
    entry_override: Option<&str>,
    tier: VmExecTier,
    sandbox: &SandboxConfig,
    program_args: Vec<String>,
    stats_target: Option<StatsTarget<'_>>,
    file: Option<&Path>,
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
    let run = StandaloneRun {
        image,
        entry: &entry,
        sandbox,
        program_args,
        stats_target,
    };
    let exit = run_on_tier(&mut heap, tier, run);
    if let Some(file) = file {
        log_memory(file, tier, &heap);
    }
    exit
}

struct StandaloneRun<'a> {
    image: &'a VmImage,
    entry: &'a Name,
    sandbox: &'a SandboxConfig,
    program_args: Vec<String>,
    stats_target: Option<StatsTarget<'a>>,
}

fn run_on_tier(heap: &mut Heap, tier: VmExecTier, run: StandaloneRun<'_>) -> ExitCode {
    let mut console_sink = StdioConsoleSink;
    #[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
    if !run.image.vm_plugins().is_empty() {
        return run_image_with_plugins(heap, &mut console_sink, tier, run);
    }
    match tier {
        VmExecTier::Reference => run_reference_image(heap, &mut console_sink, run),
        VmExecTier::Engine | VmExecTier::EngineNative => run_engine_image(
            heap,
            &mut console_sink,
            tier == VmExecTier::EngineNative,
            run,
        ),
    }
}

#[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
fn run_image_with_plugins(
    heap: &mut Heap,
    console_sink: &mut StdioConsoleSink,
    tier: VmExecTier,
    run: StandaloneRun<'_>,
) -> ExitCode {
    let linked = match link_image_plugins(run.image, run.sandbox.capabilities) {
        Ok(Some(linked)) => linked,
        Ok(None) => unreachable!("non-empty vm_plugins always links"),
        Err(err) => {
            eprintln!("error: {err}");
            return ExitCode::from(1);
        }
    };
    let result = match tier {
        VmExecTier::Reference => execute_sandboxed_image_main_with_plugins(
            heap,
            run.image,
            run.entry,
            HostMode::LiveOs,
            run.program_args,
            console_sink,
            run.sandbox,
            &linked,
        ),
        VmExecTier::Engine => execute_sandboxed_image_main_engine_with_plugins(
            heap,
            run.image,
            run.entry,
            HostMode::LiveOs,
            run.program_args,
            console_sink,
            run.sandbox,
            &linked,
        ),
        VmExecTier::EngineNative => execute_sandboxed_image_main_native_with_plugins(
            heap,
            run.image,
            run.entry,
            HostMode::LiveOs,
            run.program_args,
            console_sink,
            run.sandbox,
            &linked,
        ),
    };
    finish_run(heap, result)
}

fn run_reference_image(
    heap: &mut Heap,
    console_sink: &mut StdioConsoleSink,
    run: StandaloneRun<'_>,
) -> ExitCode {
    if let Some(target) = run.stats_target {
        return match execute_sandboxed_image_main_with_sink_measured(
            heap,
            run.image,
            run.entry,
            HostMode::LiveOs,
            run.program_args,
            console_sink,
            run.sandbox,
        ) {
            Ok((report, gpu)) => {
                let exit = finish_execution_report(heap, report);
                let mut stats = RunStats::from_heap_only("reference", false, heap.stats());
                stats.refresh_peaks(heap);
                stats.set_gpu(gpu);
                emit_stats(target, &stats, exit)
            }
            Err(err) => {
                eprintln!("error: {err}");
                ExitCode::from(1)
            }
        };
    }
    match execute_sandboxed_image_main_with_sink(
        heap,
        run.image,
        run.entry,
        HostMode::LiveOs,
        run.program_args,
        console_sink,
        run.sandbox,
    ) {
        Ok(report) => finish_execution_report(heap, report),
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::from(1)
        }
    }
}

fn run_engine_image(
    heap: &mut Heap,
    console_sink: &mut StdioConsoleSink,
    native: bool,
    run: StandaloneRun<'_>,
) -> ExitCode {
    if let Some(target) = run.stats_target {
        let result = if native {
            execute_sandboxed_image_main_native_with_sink_measured(
                heap,
                run.image,
                run.entry,
                HostMode::LiveOs,
                run.program_args,
                console_sink,
                run.sandbox,
            )
        } else {
            execute_sandboxed_image_main_engine_with_sink_measured(
                heap,
                run.image,
                run.entry,
                HostMode::LiveOs,
                run.program_args,
                console_sink,
                run.sandbox,
            )
        };
        return finish_measured(heap, result, target);
    }
    let result = if native {
        execute_sandboxed_image_main_native_with_sink(
            heap,
            run.image,
            run.entry,
            HostMode::LiveOs,
            run.program_args,
            console_sink,
            run.sandbox,
        )
    } else {
        execute_sandboxed_image_main_engine_with_sink(
            heap,
            run.image,
            run.entry,
            HostMode::LiveOs,
            run.program_args,
            console_sink,
            run.sandbox,
        )
    };
    finish_run(heap, result)
}

/// Executes a prepared image as [`run_standalone_image_with_stats`] executes an
/// ordinary one. Only the Engine can: `tier` says whether with native code.
pub fn run_prepared_image(
    image: PreparedImage,
    tier: VmExecTier,
    sandbox: &SandboxConfig,
    program_args: Vec<String>,
    stats_target: Option<StatsTarget<'_>>,
    file: &Path,
) -> ExitCode {
    if tier == VmExecTier::Reference {
        eprintln!(
            "error: a prepared image holds the code of the Engine; run the `.fvm` image on \
             `reference`"
        );
        return ExitCode::from(1);
    }
    let mut heap = Heap::new();
    let mut sink = StdioConsoleSink;
    let (native, host) = (tier.native(), HostMode::LiveOs);
    let exit = if let Some(target) = stats_target {
        let result = execute_prepared_image_measured(
            &mut heap,
            image,
            native,
            host,
            program_args,
            &mut sink,
            sandbox,
        );
        finish_measured(&mut heap, result, target)
    } else {
        let result = execute_prepared_image(
            &mut heap,
            image,
            native,
            host,
            program_args,
            &mut sink,
            sandbox,
        );
        finish_run(&mut heap, result)
    };
    log_memory(file, tier, &heap);
    exit
}

fn finish_run(heap: &mut Heap, result: Result<ExecutionReport, ImageError>) -> ExitCode {
    match result {
        Ok(report) => finish_execution_report(heap, report),
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::from(1)
        }
    }
}

fn finish_measured(
    heap: &mut Heap,
    result: Result<(ExecutionReport, RunStats), ImageError>,
    target: StatsTarget<'_>,
) -> ExitCode {
    match result {
        Ok((report, mut stats)) => {
            let exit = finish_execution_report(heap, report);
            stats.refresh_heap(heap.stats());
            stats.refresh_peaks(heap);
            emit_stats(target, &stats, exit)
        }
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::from(1)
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
