//! Runs the toolchain steps of a validated generation in topological waves.
//! Each step runs in a fresh directory beside the output directory, holding
//! only its declared inputs; its declared outputs become artifacts. Hermetic
//! steps (without host `reads`) consult the verified content-addressed step
//! cache (`#2556`) and execute cache misses in bounded parallel waves.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Read;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::{Child, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};
use std::{env, fs, io, thread};

#[cfg(unix)]
use std::os::unix::fs::symlink;
#[cfg(windows)]
use std::os::windows::fs::{symlink_dir, symlink_file};

use flick_backend::host::runtime::Cancellation;
use flick_backend::{
    BuildResult, InputRef, Limits, StepOutput, ToolchainStep, validate_output_paths,
};

use super::tools::Tool;
use crate::artifact::{Artifact, EXECUTABLE_CACHE_BYTES, file_size_limit, validate_ancestors};
use crate::cache::step_cache::{self, StepStats};
use crate::publish::Beside;

/// The bytes of a tool's output a failure keeps.
const TAIL: usize = 64 << 10;

/// Upper bound on concurrent host tool invocations inside one step wave.
const DEFAULT_MAX_PARALLEL_JOBS: usize = 8;

pub(super) enum Failure {
    Cancelled,
    Step(String),
}

/// Paths a step reads in place, by its index: where each appears in the
/// step's directory and what it links to.
pub(crate) type Reads = BTreeMap<usize, Vec<(String, PathBuf)>>;

/// Runs every step of `result` in `order` without consulting the step cache.
#[cfg_attr(not(test), allow(dead_code))]
pub(super) fn run(
    result: &BuildResult,
    order: &[usize],
    sources: &BTreeMap<String, Vec<u8>>,
    reads: &Reads,
    tools: &[Tool],
    out: &Path,
    cancel: &Cancellation,
) -> Result<Vec<Artifact>, Failure> {
    let (outputs, _) = run_with_cache(result, order, sources, reads, tools, out, cancel, None)?;
    Ok(outputs)
}

/// Runs every step of `result`, reusing verified content-addressed cached step
/// outputs (`#2556`) and reporting hit/miss telemetry to `--timings`.
pub(super) fn run_cached(
    result: &BuildResult,
    order: &[usize],
    sources: &BTreeMap<String, Vec<u8>>,
    reads: &Reads,
    tools: &[Tool],
    out: &Path,
    cancel: &Cancellation,
) -> Result<Vec<Artifact>, Failure> {
    let dir = step_cache::default_dir();
    let (outputs, stats) = run_with_cache(
        result,
        order,
        sources,
        reads,
        tools,
        out,
        cancel,
        dir.as_deref(),
    )?;
    stats.emit_timings();
    Ok(outputs)
}

struct PreparedStep<'a> {
    index: usize,
    step: &'a ToolchainStep,
    inputs: Vec<(String, &'a [u8])>,
    cache_key: Option<String>,
}

/// Runs every step in topological waves against an optional verified `cache_dir`.
#[expect(
    clippy::too_many_arguments,
    reason = "core step DAG executor wiring inputs, tools, output dir, cancellation, and optional cache"
)]
pub(super) fn run_with_cache(
    result: &BuildResult,
    order: &[usize],
    sources: &BTreeMap<String, Vec<u8>>,
    reads: &Reads,
    tools: &[Tool],
    out: &Path,
    cancel: &Cancellation,
    cache_dir: Option<&Path>,
) -> Result<(Vec<Artifact>, StepStats), Failure> {
    let mut produced: BTreeMap<&str, usize> = BTreeMap::new();
    let mut completed_ids: BTreeSet<&str> = BTreeSet::new();
    let mut outputs = Vec::new();
    let mut stats = StepStats::default();
    let mut remaining = EXECUTABLE_CACHE_BYTES;

    let mut pending: Vec<usize> = order.to_vec();
    while !pending.is_empty() {
        let (wave, next_pending) = select_ready_wave(result, &pending, &completed_ids);
        pending = next_pending;

        let mut wave_results: BTreeMap<usize, Vec<Artifact>> = BTreeMap::new();
        let mut misses: Vec<PreparedStep<'_>> = Vec::new();

        for idx in &wave {
            let step = &result.steps[*idx];
            let mut inputs = Vec::with_capacity(step.inputs.len());
            for input in &step.inputs {
                let resolved = input_file(input, result, &produced, &outputs, sources)
                    .map_err(|why| failed(step, &why))?;
                inputs.push(resolved);
            }
            let has_reads = reads.get(idx).is_some_and(|r| !r.is_empty());
            let cache_key = if !has_reads && cache_dir.is_some() {
                Some(step_cache::action_key(step, &inputs))
            } else {
                None
            };
            if let (Some(dir), Some(key)) = (cache_dir, cache_key.as_deref())
                && let Some(cached) = step_cache::load(dir, key, &step.outputs)
            {
                stats.record_step(step, true);
                wave_results.insert(*idx, cached);
                continue;
            }
            stats.record_step(step, false);
            misses.push(PreparedStep {
                index: *idx,
                step,
                inputs,
                cache_key,
            });
        }

        if !misses.is_empty() {
            let executed = run_wave_misses(&misses, reads, tools, out, cancel, cache_dir)?;
            for (idx, artifacts) in executed {
                wave_results.insert(idx, artifacts);
            }
        }

        // Commit outputs in deterministic wave order and enforce cumulative budget.
        for idx in wave {
            let step = &result.steps[idx];
            let artifacts = wave_results
                .remove(&idx)
                .expect("every wave step either hit cache or executed");
            for artifact in artifacts {
                let size = artifact.contents.len();
                remaining = remaining.checked_sub(size).ok_or_else(|| {
                    failed(
                        step,
                        &format!(
                            "the declared output `{}` exceeds the remaining total output budget of {remaining} bytes",
                            artifact.path
                        ),
                    )
                })?;
                let out_decl = step
                    .outputs
                    .iter()
                    .find(|o| o.path == artifact.path)
                    .expect("artifact matches declared step output");
                produced.insert(&out_decl.id, outputs.len());
                outputs.push(artifact);
            }
            completed_ids.insert(&step.id);
        }
    }

    Ok((outputs, stats))
}

fn select_ready_wave(
    result: &BuildResult,
    pending: &[usize],
    completed: &BTreeSet<&str>,
) -> (Vec<usize>, Vec<usize>) {
    let mut ready = Vec::new();
    let mut rest = Vec::new();
    for &idx in pending {
        let step = &result.steps[idx];
        if step
            .dependencies
            .iter()
            .all(|dep| completed.contains(dep.as_str()))
        {
            ready.push(idx);
        } else {
            rest.push(idx);
        }
    }
    if ready.is_empty() && !rest.is_empty() {
        ready.push(rest.remove(0));
    }
    (ready, rest)
}

fn max_parallel_jobs() -> usize {
    if let Ok(raw) = env::var("FLICK_MAX_JOBS")
        && let Ok(parsed) = raw.parse::<usize>()
    {
        return parsed.clamp(1, 16);
    }
    thread::available_parallelism()
        .map_or(2, NonZeroUsize::get)
        .clamp(1, DEFAULT_MAX_PARALLEL_JOBS)
}

type StepSlot = Mutex<Option<Result<Vec<Artifact>, Failure>>>;

fn run_wave_misses(
    misses: &[PreparedStep<'_>],
    reads: &Reads,
    tools: &[Tool],
    out: &Path,
    cancel: &Cancellation,
    cache_dir: Option<&Path>,
) -> Result<Vec<(usize, Vec<Artifact>)>, Failure> {
    let workers = max_parallel_jobs().min(misses.len());
    if workers <= 1 {
        let mut results = Vec::with_capacity(misses.len());
        for job in misses {
            let artifacts = execute_single_step(job, reads, tools, out, cancel, cache_dir)?;
            results.push((job.index, artifacts));
        }
        return Ok(results);
    }

    let next = AtomicUsize::new(0);
    let slots: Vec<StepSlot> = (0..misses.len()).map(|_| Mutex::new(None)).collect();

    thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    if cancel.is_cancelled() {
                        break;
                    }
                    let pos = next.fetch_add(1, Ordering::Relaxed);
                    if pos >= misses.len() {
                        break;
                    }
                    let outcome =
                        execute_single_step(&misses[pos], reads, tools, out, cancel, cache_dir);
                    *slots[pos].lock().expect("slot lock poisoned") = Some(outcome);
                }
            });
        }
    });

    let mut results = Vec::with_capacity(misses.len());
    for (pos, slot) in slots.into_iter().enumerate() {
        let outcome = slot
            .into_inner()
            .expect("slot lock poisoned")
            .unwrap_or(Err(Failure::Cancelled))?;
        results.push((misses[pos].index, outcome));
    }
    Ok(results)
}

fn execute_single_step(
    job: &PreparedStep<'_>,
    reads: &Reads,
    tools: &[Tool],
    out: &Path,
    cancel: &Cancellation,
    cache_dir: Option<&Path>,
) -> Result<Vec<Artifact>, Failure> {
    let step = job.step;
    let work = Beside::new(out).map_err(|e| failed(step, &e.to_string()))?;
    for (path, bytes) in &job.inputs {
        write(&work.path().join(path), bytes).map_err(|e| failed(step, &e.to_string()))?;
    }
    for (path, target) in reads.get(&job.index).into_iter().flatten() {
        link(&work.path().join(path), target)
            .map_err(|e| failed(step, &format!("cannot give it `{path}` to read: {e}")))?;
    }
    execute(step, tools, work.path(), cancel)?;
    let mut step_remaining = EXECUTABLE_CACHE_BYTES;
    let mut produced = Vec::with_capacity(step.outputs.len());
    for output in &step.outputs {
        let artifact = read_output(work.path(), output, &mut step_remaining)
            .map_err(|why| failed(step, &why))?;
        produced.push(artifact);
    }
    if let (Some(dir), Some(key)) = (cache_dir, job.cache_key.as_deref()) {
        step_cache::store(dir, key, &produced);
    }
    Ok(produced)
}

/// Makes `target` appear at `at`, without copying it.
fn link(at: &Path, target: &Path) -> io::Result<()> {
    if let Some(dir) = at.parent() {
        fs::create_dir_all(dir)?;
    }
    #[cfg(unix)]
    return symlink(target, at);
    // shortcut: a symbolic link needs Developer Mode or an administrator on
    // Windows; link directories as junctions once someone needs it without.
    #[cfg(windows)]
    return if target.is_dir() {
        symlink_dir(target, at)
    } else {
        symlink_file(target, at)
    };
}

fn failed(step: &ToolchainStep, why: &str) -> Failure {
    Failure::Step(format!(
        "step `{}` of `{}`: {why}",
        step.id, step.toolchain.id
    ))
}

/// The path and bytes an input has in the directory of a step: an artifact
/// at its own path, a side input at `.flick-inputs/<id>`.
fn input_file<'a>(
    input: &'a InputRef,
    result: &'a BuildResult,
    produced: &BTreeMap<&str, usize>,
    outputs: &'a [Artifact],
    sources: &'a BTreeMap<String, Vec<u8>>,
) -> Result<(String, &'a [u8]), String> {
    match input {
        InputRef::Artifact(id) => produced
            .get(id.as_str())
            .map(|&i| (outputs[i].path.clone(), outputs[i].contents.as_slice()))
            .or_else(|| {
                (result.artifacts.iter())
                    .find(|a| &a.id == id)
                    .map(|a| (a.path.clone(), a.bytes.as_slice()))
            })
            .ok_or_else(|| format!("no artifact `{id}`")),
        InputRef::Source(id) => {
            let path = format!(".flick-inputs/{id}");
            validate_output_paths([path.as_str()], Limits::default())
                .map_err(|why| format!("side input `{id}` has no portable file name: {why}"))?;
            let bytes = sources
                .get(id)
                .ok_or_else(|| format!("no side input `{id}`"))?;
            Ok((path, bytes))
        }
    }
}

fn write(path: &Path, bytes: &[u8]) -> io::Result<()> {
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir)?;
    }
    fs::write(path, bytes)
}

/// A declared output must be a regular file inside the directory; a tool
/// that leaves a symlink or a directory there fails.
fn read_output(dir: &Path, output: &StepOutput, remaining: &mut usize) -> Result<Artifact, String> {
    let path = &output.path;
    validate_ancestors(dir, Path::new(path))?;
    let full = dir.join(path);
    let metadata = fs::symlink_metadata(&full)
        .map_err(|_| format!("the tool wrote no declared output `{path}`"))?;
    if !metadata.is_file() {
        return Err(format!(
            "the declared output `{path}` is not a regular file"
        ));
    }
    let limit = file_size_limit(output.kind);
    let size = usize::try_from(metadata.len()).unwrap_or(usize::MAX);
    if size > limit {
        return Err(format!(
            "the declared output `{path}` exceeds its size limit ({} bytes, limit {limit} bytes)",
            metadata.len()
        ));
    }
    *remaining = remaining.checked_sub(size).ok_or_else(|| {
        format!("the declared output `{path}` exceeds the remaining total output budget of {remaining} bytes")
    })?;
    let mut contents = Vec::with_capacity(size);
    fs::File::open(full)
        .and_then(|file| file.take(size as u64 + 1).read_to_end(&mut contents))
        .map_err(|e| e.to_string())?;
    if contents.len() != size {
        return Err(format!(
            "the declared output `{path}` changed size while being read"
        ));
    }
    Ok(Artifact {
        path: path.clone(),
        contents,
        kind: output.kind,
    })
}

fn execute(
    step: &ToolchainStep,
    tools: &[Tool],
    dir: &Path,
    cancel: &Cancellation,
) -> Result<(), Failure> {
    // the binary is checked again: it may have changed since the build began
    let tool = (tools.iter())
        .find(|t| t.pin == step.toolchain)
        .ok_or_else(|| "the host resolved no such tool".to_owned())
        .and_then(Tool::recheck)
        .map_err(|why| failed(step, &why))?;
    let mut command = tool.step(dir);
    command
        .args(&step.arguments)
        .envs(step.environment.iter().map(|v| (&v.key, &v.value)))
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        // its own group, so cancellation reaches what the tool starts
        command.process_group(0);
    }
    let mut child = command.spawn().map_err(|e| failed(step, &e.to_string()))?;
    let tails = [
        tail(
            child
                .stdout
                .take()
                .map(|s| Box::new(s) as Box<dyn Read + Send>),
        ),
        tail(
            child
                .stderr
                .take()
                .map(|s| Box::new(s) as Box<dyn Read + Send>),
        ),
    ];
    let mut poll_ms = 1u64;
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) if cancel.is_cancelled() => {
                stop(&mut child);
                return Err(Failure::Cancelled);
            }
            Ok(None) => {
                thread::sleep(Duration::from_millis(poll_ms));
                poll_ms = (poll_ms * 2).min(20);
            }
            Err(e) => {
                stop(&mut child);
                return Err(failed(step, &e.to_string()));
            }
        }
    };
    // what the tool started ends with it, and with it the pipes it holds
    end_group(&child);
    if status.success() {
        return Ok(());
    }
    let deadline = Instant::now() + Duration::from_secs(2);
    while tails.iter().any(|t| !t.is_finished()) && Instant::now() < deadline {
        thread::sleep(Duration::from_millis(5));
    }
    let output: Vec<String> = (tails.into_iter())
        .filter(thread::JoinHandle::is_finished)
        .map(|t| t.join().unwrap_or_default())
        .map(|bytes| String::from_utf8_lossy(&bytes).trim_end().to_owned())
        .filter(|text| !text.is_empty())
        .collect();
    Err(failed(
        step,
        &format!("exited with {status}\n{}", output.join("\n")),
    ))
}

/// The last bytes of a stream, read on a thread of their own.
fn tail(stream: Option<Box<dyn Read + Send>>) -> thread::JoinHandle<Vec<u8>> {
    thread::spawn(move || {
        let Some(mut stream) = stream else {
            return Vec::new();
        };
        let mut kept = Vec::new();
        let mut buffer = [0; 8192];
        while let Ok(n @ 1..) = stream.read(&mut buffer) {
            kept.extend_from_slice(&buffer[..n]);
            if kept.len() > 2 * TAIL {
                kept.drain(..kept.len() - TAIL);
            }
        }
        let start = kept.len().saturating_sub(TAIL);
        kept.split_off(start)
    })
}

/// Ends what is left of the process group of a tool that has exited.
fn end_group(child: &Child) {
    #[cfg(unix)]
    {
        use rustix::process::{Pid, Signal, kill_process_group};
        let _ = kill_process_group(Pid::from_child(child), Signal::KILL);
    }
    // shortcut: no process groups off Unix, so a descendant of a tool may outlive it; end it through a job object if a Windows host needs that
    #[cfg(not(unix))]
    let _ = child;
}

/// Asks the tool's process group to end, and ends it after two seconds.
/// Off Unix only the tool itself ends (see [`end_group`]).
fn stop(child: &mut Child) {
    #[cfg(unix)]
    {
        use rustix::process::{Pid, Signal, kill_process_group};
        let group = Pid::from_child(child);
        let _ = kill_process_group(group, Signal::TERM);
        let deadline = Instant::now() + Duration::from_secs(2);
        while Instant::now() < deadline {
            if child.try_wait().is_ok_and(|s| s.is_some()) {
                // what the tool started may outlive it
                let _ = kill_process_group(group, Signal::KILL);
                return;
            }
            thread::sleep(Duration::from_millis(10));
        }
        let _ = kill_process_group(group, Signal::KILL);
    }
    let _ = child.kill();
    let _ = child.wait();
}

#[cfg(all(test, unix))]
#[path = "execute_cache_tests.rs"]
mod cache_tests;
#[cfg(all(test, unix))]
#[path = "execute_tests.rs"]
mod tests;
