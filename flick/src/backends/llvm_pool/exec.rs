//! Isolated per-job execution, bounded pipe transport, and process-group
//! lifecycle primitives for host toolchain steps (`#2557`).

use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};
use std::{fs, io, thread};

#[cfg(unix)]
use std::os::unix::fs::symlink;
#[cfg(windows)]
use std::os::windows::fs::{symlink_dir, symlink_file};

use flick_backend::host::runtime::Cancellation;
use flick_backend::{StepOutput, ToolchainStep};

use crate::artifact::{Artifact, EXECUTABLE_CACHE_BYTES, file_size_limit, validate_ancestors};
use crate::backends::tools::llvm::{rewrite_llc_stdio_args, rewrite_opt_stdout_args};
use crate::backends::tools::{RecheckError, Tool, ToolSession};
use crate::cache::step_cache;
use crate::publish::Beside;

/// The bytes of a tool's output a failure keeps.
const TAIL: usize = 64 << 10;

/// Chunk size for bounded pipe streaming.
pub(super) const PIPE_CHUNK: usize = 16 << 10;

/// Failure mode of a toolchain step execution.
#[derive(Debug)]
pub(crate) enum Failure {
    Cancelled,
    Step(String),
    Toolchain {
        tool: String,
        missing: bool,
        message: String,
    },
}

/// Owned working directory for a single step invocation; deleted unconditionally on drop.
pub(crate) enum WorkDir {
    Beside(Beside),
    Isolated(JobDirGuard),
}

impl WorkDir {
    pub(crate) fn path(&self) -> &Path {
        match self {
            Self::Beside(b) => b.path(),
            Self::Isolated(g) => g.path(),
        }
    }
}

/// Private per-job subdirectory under a worker's warm scratch root; removed on drop.
pub(crate) struct JobDirGuard(PathBuf);

impl JobDirGuard {
    pub(crate) fn create_under(root: &Path, epoch: u64, job_id: u64) -> io::Result<Self> {
        static SEQ: AtomicUsize = AtomicUsize::new(0);
        let seq = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = root.join(format!("job-{epoch}-{job_id}-{seq}"));
        create_private_dir(&dir)?;
        Ok(Self(dir))
    }

    pub(crate) fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for JobDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Creates a new directory with owner-only permissions (`0o700` on Unix).
pub(crate) fn create_private_dir(path: &Path) -> io::Result<()> {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder.create(path)
}

pub(crate) fn failed(step: &ToolchainStep, why: &str) -> Failure {
    Failure::Step(format!(
        "step `{}` of `{}`: {why}",
        step.id, step.toolchain.id
    ))
}

pub(super) fn toolchain_failed(step: &ToolchainStep, err: RecheckError) -> Failure {
    let missing = err.is_missing();
    let why = err.into_message();
    Failure::Toolchain {
        tool: step.toolchain.id.clone(),
        missing,
        message: format!("step `{}` of `{}`: {why}", step.id, step.toolchain.id),
    }
}

pub(crate) fn is_stopped(cancel: &Cancellation, abort: &AtomicBool) -> bool {
    cancel.is_cancelled() || abort.load(Ordering::Acquire)
}

/// Executes a single step inside `work_dir`, optionally using zero-disk stdio piping
/// for hermetic standalone `llvm-opt*` / `llvm-llc*` steps.
#[expect(
    clippy::too_many_arguments,
    reason = "self-contained single-step runner wiring inputs, reads, tool verification, cancellation, and cache"
)]
pub(crate) fn execute_single_step(
    step: &ToolchainStep,
    inputs: &[(String, Vec<u8>)],
    reads: &[(String, PathBuf)],
    work_dir: &Path,
    tools: &ToolSession,
    cancel: &Cancellation,
    abort: &AtomicBool,
    cache_dir: Option<&Path>,
    cache_key: Option<&str>,
    allow_stdio_pipe: bool,
) -> Result<Vec<Artifact>, Failure> {
    if is_stopped(cancel, abort) {
        return Err(Failure::Cancelled);
    }
    let tool = tools
        .verify(&step.toolchain)
        .map_err(|err| toolchain_failed(step, err))?;

    let produced = if allow_stdio_pipe && reads.is_empty() {
        if inputs.len() == 1
            && let Some(llc_args) = rewrite_llc_stdio_args(step, &inputs[0].0)
        {
            execute_piped_llc(
                step,
                &tool,
                &llc_args,
                &inputs[0].1,
                work_dir,
                cancel,
                abort,
            )?
        } else if let Some(opt_args) = rewrite_opt_stdout_args(step) {
            execute_piped_opt(step, &tool, &opt_args, inputs, work_dir, cancel, abort)?
        } else {
            execute_file_step(step, &tool, inputs, reads, work_dir, cancel, abort)?
        }
    } else {
        execute_file_step(step, &tool, inputs, reads, work_dir, cancel, abort)?
    };

    if !is_stopped(cancel, abort)
        && let (Some(dir), Some(key)) = (cache_dir, cache_key)
    {
        step_cache::store(dir, key, &produced);
    }
    Ok(produced)
}

fn execute_file_step(
    step: &ToolchainStep,
    tool: &Tool,
    inputs: &[(String, Vec<u8>)],
    reads: &[(String, PathBuf)],
    work_dir: &Path,
    cancel: &Cancellation,
    abort: &AtomicBool,
) -> Result<Vec<Artifact>, Failure> {
    for (path, bytes) in inputs {
        write_file(&work_dir.join(path), bytes).map_err(|e| failed(step, &e.to_string()))?;
    }
    for (path, target) in reads {
        link(&work_dir.join(path), target)
            .map_err(|e| failed(step, &format!("cannot give it `{path}` to read: {e}")))?;
    }
    spawn_and_wait(step, tool, &step.arguments, work_dir, cancel, abort)?;
    let mut step_remaining = EXECUTABLE_CACHE_BYTES;
    let mut produced = Vec::with_capacity(step.outputs.len());
    for output in &step.outputs {
        let artifact =
            read_output(work_dir, output, &mut step_remaining).map_err(|why| failed(step, &why))?;
        produced.push(artifact);
    }
    Ok(produced)
}

fn execute_piped_opt(
    step: &ToolchainStep,
    tool: &Tool,
    opt_args: &[String],
    inputs: &[(String, Vec<u8>)],
    work_dir: &Path,
    cancel: &Cancellation,
    abort: &AtomicBool,
) -> Result<Vec<Artifact>, Failure> {
    for (path, bytes) in inputs {
        write_file(&work_dir.join(path), bytes).map_err(|e| failed(step, &e.to_string()))?;
    }
    let out_decl = &step.outputs[0];
    let limit = file_size_limit(out_decl.kind).min(EXECUTABLE_CACHE_BYTES);
    let bytes = run_piped_tool(step, tool, opt_args, None, limit, work_dir, cancel, abort)?;
    Ok(vec![Artifact {
        path: out_decl.path.clone(),
        contents: bytes,
        kind: out_decl.kind,
    }])
}

fn execute_piped_llc(
    step: &ToolchainStep,
    tool: &Tool,
    llc_args: &[String],
    bc_bytes: &[u8],
    work_dir: &Path,
    cancel: &Cancellation,
    abort: &AtomicBool,
) -> Result<Vec<Artifact>, Failure> {
    let out_decl = &step.outputs[0];
    let limit = file_size_limit(out_decl.kind).min(EXECUTABLE_CACHE_BYTES);
    let bytes = run_piped_tool(
        step,
        tool,
        llc_args,
        Some(bc_bytes),
        limit,
        work_dir,
        cancel,
        abort,
    )?;
    Ok(vec![Artifact {
        path: out_decl.path.clone(),
        contents: bytes,
        kind: out_decl.kind,
    }])
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal single-process piped runner sharing cancellation and size limits"
)]
fn run_piped_tool(
    step: &ToolchainStep,
    tool: &Tool,
    args: &[String],
    stdin_bytes: Option<&[u8]>,
    limit: usize,
    work_dir: &Path,
    cancel: &Cancellation,
    abort: &AtomicBool,
) -> Result<Vec<u8>, Failure> {
    let mut cmd = build_command(tool, step, args, work_dir);
    cmd.stdin(if stdin_bytes.is_some() {
        Stdio::piped()
    } else {
        Stdio::null()
    })
    .stdout(Stdio::piped())
    .stderr(Stdio::piped());
    let mut child = cmd.spawn().map_err(|e| failed(step, &e.to_string()))?;
    let child_stdin = child.stdin.take();
    let child_stdout = child.stdout.take();
    let child_stderr = child.stderr.take();
    let limit_hit = AtomicBool::new(false);

    let (status, out_read, err_bytes, cancelled) = thread::scope(|scope| {
        let writer = stdin_bytes.map(|bytes| {
            scope.spawn(move || {
                if let Some(mut stdin) = child_stdin {
                    let _ = stdin.write_all(bytes);
                }
            })
        });
        let out_h = scope.spawn(|| read_bounded(child_stdout, limit, &limit_hit));
        let err_h = scope.spawn(|| read_tail(child_stderr));

        let mut poll_ms = 1u64;
        let mut cancelled = false;
        let status = loop {
            match child.try_wait() {
                Ok(Some(st)) => break Some(Ok(st)),
                Ok(None) if is_stopped(cancel, abort) => {
                    cancelled = true;
                    stop(&mut child);
                    break None;
                }
                Ok(None) if limit_hit.load(Ordering::Acquire) => {
                    stop(&mut child);
                    break None;
                }
                Ok(None) => {
                    thread::sleep(Duration::from_millis(poll_ms));
                    poll_ms = (poll_ms * 2).min(15);
                }
                Err(e) => {
                    stop(&mut child);
                    break Some(Err(e));
                }
            }
        };
        end_group(&child);
        if let Some(w) = writer {
            let _ = w.join();
        }
        let out_read = out_h
            .join()
            .unwrap_or(BoundedRead::Err("stdout reader failed".into()));
        let err_bytes = err_h.join().unwrap_or_default();
        (status, out_read, err_bytes, cancelled)
    });

    if cancelled {
        return Err(Failure::Cancelled);
    }
    let out_path = step
        .outputs
        .first()
        .map_or("", |output| output.path.as_str());
    match status {
        Some(Ok(st)) if st.success() => {}
        Some(Ok(st)) => return Err(exit_failure(step, st, &[err_bytes])),
        Some(Err(e)) => return Err(failed(step, &e.to_string())),
        None => {
            if let BoundedRead::Oversized { seen, limit } = out_read {
                return Err(oversized_failure(step, out_path, seen, limit));
            }
            return Err(failed(step, "tool terminated unexpectedly"));
        }
    }
    match out_read {
        BoundedRead::Ok(bytes) => Ok(bytes),
        BoundedRead::Oversized { seen, limit } => {
            Err(oversized_failure(step, out_path, seen, limit))
        }
        BoundedRead::Err(why) => Err(failed(step, &why)),
    }
}

fn spawn_and_wait(
    step: &ToolchainStep,
    tool: &Tool,
    args: &[String],
    dir: &Path,
    cancel: &Cancellation,
    abort: &AtomicBool,
) -> Result<(), Failure> {
    let mut command = build_command(tool, step, args, dir);
    command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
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
            Ok(None) if is_stopped(cancel, abort) => {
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
    end_group(&child);
    if status.success() {
        return Ok(());
    }
    let deadline = Instant::now() + Duration::from_secs(2);
    while tails.iter().any(|t| !t.is_finished()) && Instant::now() < deadline {
        thread::sleep(Duration::from_millis(5));
    }
    let outputs: Vec<Vec<u8>> = tails
        .into_iter()
        .filter(thread::JoinHandle::is_finished)
        .map(|t| t.join().unwrap_or_default())
        .collect();
    Err(exit_failure(step, status, &outputs))
}

pub(super) fn build_command(
    tool: &Tool,
    step: &ToolchainStep,
    args: &[String],
    dir: &Path,
) -> Command {
    let mut command = tool.step(dir);
    command
        .args(args)
        .envs(step.environment.iter().map(|v| (&v.key, &v.value)));
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        command.process_group(0);
    }
    command
}

pub(super) fn exit_failure(
    step: &ToolchainStep,
    status: ExitStatus,
    streams: &[Vec<u8>],
) -> Failure {
    let output: Vec<String> = streams
        .iter()
        .map(|bytes| String::from_utf8_lossy(bytes).trim_end().to_owned())
        .filter(|text| !text.is_empty())
        .collect();
    failed(
        step,
        &format!("exited with {status}\n{}", output.join("\n")),
    )
}

pub(super) fn oversized_failure(
    step: &ToolchainStep,
    path: &str,
    seen: usize,
    limit: usize,
) -> Failure {
    failed(
        step,
        &format!(
            "the declared output `{path}` exceeds its size limit ({seen} bytes, limit {limit} bytes)"
        ),
    )
}

pub(super) enum BoundedRead {
    Ok(Vec<u8>),
    Oversized { seen: usize, limit: usize },
    Err(String),
}

pub(super) fn read_bounded<R: Read>(
    stream: Option<R>,
    limit: usize,
    hit: &AtomicBool,
) -> BoundedRead {
    let Some(mut stream) = stream else {
        return BoundedRead::Ok(Vec::new());
    };
    let mut out = Vec::new();
    let mut buf = [0u8; PIPE_CHUNK];
    loop {
        match stream.read(&mut buf) {
            Ok(0) => return BoundedRead::Ok(out),
            Ok(n) => {
                let total = out.len().saturating_add(n);
                if total > limit {
                    hit.store(true, Ordering::Release);
                    return BoundedRead::Oversized { seen: total, limit };
                }
                out.extend_from_slice(&buf[..n]);
            }
            Err(e) => return BoundedRead::Err(e.to_string()),
        }
    }
}

pub(super) fn read_tail<R: Read>(stream: Option<R>) -> Vec<u8> {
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
}

fn tail(stream: Option<Box<dyn Read + Send>>) -> thread::JoinHandle<Vec<u8>> {
    thread::spawn(move || read_tail(stream))
}

fn link(at: &Path, target: &Path) -> io::Result<()> {
    if let Some(dir) = at.parent() {
        fs::create_dir_all(dir)?;
    }
    #[cfg(unix)]
    return symlink(target, at);
    #[cfg(windows)]
    return if target.is_dir() {
        symlink_dir(target, at)
    } else {
        symlink_file(target, at)
    };
}

pub(super) fn write_file(path: &Path, bytes: &[u8]) -> io::Result<()> {
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir)?;
    }
    fs::write(path, bytes)
}

/// A declared output must be a regular file inside the directory; a tool
/// that leaves a symlink or a directory there fails.
pub(crate) fn read_output(
    dir: &Path,
    output: &StepOutput,
    remaining: &mut usize,
) -> Result<Artifact, String> {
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
        format!(
            "the declared output `{path}` exceeds the remaining total output budget of {remaining} bytes"
        )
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

/// Ends what is left of the process group of a tool that has exited.
pub(super) fn end_group(child: &Child) {
    #[cfg(unix)]
    {
        use rustix::process::{Pid, Signal, kill_process_group};
        let _ = kill_process_group(Pid::from_child(child), Signal::KILL);
    }
    #[cfg(not(unix))]
    let _ = child;
}

/// Asks the tool's process group to end, and ends it after two seconds.
pub(super) fn stop(child: &mut Child) {
    #[cfg(unix)]
    {
        use rustix::process::{Pid, Signal, kill_process_group};
        let group = Pid::from_child(child);
        let _ = kill_process_group(group, Signal::TERM);
        let deadline = Instant::now() + Duration::from_secs(2);
        while Instant::now() < deadline {
            if child.try_wait().is_ok_and(|s| s.is_some()) {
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
