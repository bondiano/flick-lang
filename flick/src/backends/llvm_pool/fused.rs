//! Fused concurrent piped `llvm-opt*` -> `llvm-llc*` execution (`#2557`).
//!
//! Spawns `opt` and `llc` concurrently so `llc` overlaps dynamic-library startup with
//! `opt`, streams bitcode straight through a bounded in-memory tee without disk
//! roundtrips, and populates both individual `#2556` `step_cache` entries with
//! byte-for-byte identical outputs and error diagnostics.

use std::io::{Read, Write};
use std::path::Path;
use std::process::{ExitStatus, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;
use std::{io, slice, thread};

use flick_backend::ToolchainStep;
use flick_backend::host::runtime::Cancellation;

use super::exec::{
    BoundedRead, Failure, PIPE_CHUNK, build_command, end_group, exit_failure, failed, is_stopped,
    oversized_failure, read_bounded, read_tail, stop, toolchain_failed, write_file,
};
use crate::artifact::{Artifact, EXECUTABLE_CACHE_BYTES, file_size_limit};
use crate::backends::tools::ToolSession;
use crate::backends::tools::llvm::FusedPipeArgs;
use crate::cache::step_cache;

/// Runs a verified `llvm-opt*` -> `llvm-llc*` step pair over bounded pipes.
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "two-process concurrent pipe orchestration requiring symmetric lifecycle and error ordering"
)]
pub(crate) fn execute_fused_opt_llc(
    opt_step: &ToolchainStep,
    llc_step: &ToolchainStep,
    opt_inputs: &[(String, Vec<u8>)],
    pipe_args: &FusedPipeArgs,
    work_dir: &Path,
    tools: &ToolSession,
    cancel: &Cancellation,
    abort: &AtomicBool,
    cache_dir: Option<&Path>,
    opt_cache_key: Option<&str>,
) -> Result<(Vec<Artifact>, Vec<Artifact>), Failure> {
    if is_stopped(cancel, abort) {
        return Err(Failure::Cancelled);
    }
    let opt_tool = tools
        .verify(&opt_step.toolchain)
        .map_err(|err| toolchain_failed(opt_step, err))?;
    let llc_tool = tools
        .verify(&llc_step.toolchain)
        .map_err(|err| toolchain_failed(llc_step, err))?;

    for (path, bytes) in opt_inputs {
        write_file(&work_dir.join(path), bytes).map_err(|e| failed(opt_step, &e.to_string()))?;
    }

    let opt_out = &opt_step.outputs[0];
    let llc_out = &llc_step.outputs[0];
    let bc_limit = file_size_limit(opt_out.kind).min(EXECUTABLE_CACHE_BYTES);
    let obj_limit = file_size_limit(llc_out.kind).min(EXECUTABLE_CACHE_BYTES);

    let mut opt_child = build_command(&opt_tool, opt_step, &pipe_args.opt_args, work_dir)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| failed(opt_step, &e.to_string()))?;

    let mut llc_child = match build_command(&llc_tool, llc_step, &pipe_args.llc_args, work_dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(child) => child,
        Err(err) => {
            stop(&mut opt_child);
            return Err(failed(llc_step, &err.to_string()));
        }
    };

    let opt_stdout = opt_child.stdout.take();
    let opt_stderr = opt_child.stderr.take();
    let llc_stdin = llc_child.stdin.take();
    let llc_stdout = llc_child.stdout.take();
    let llc_stderr = llc_child.stderr.take();
    let limit_hit = AtomicBool::new(false);

    let (opt_status, llc_status, opt_err_bytes, llc_err_bytes, bc_read, obj_read, was_cancelled) =
        thread::scope(|scope| {
            let opt_err_h = scope.spawn(|| read_tail(opt_stderr));
            let llc_err_h = scope.spawn(|| read_tail(llc_stderr));
            let obj_h = scope.spawn(|| read_bounded(llc_stdout, obj_limit, &limit_hit));
            let bc_h = scope.spawn(|| tee_opt_to_llc(opt_stdout, llc_stdin, bc_limit, &limit_hit));

            let mut opt_done: Option<Result<ExitStatus, io::Error>> = None;
            let mut llc_done: Option<Result<ExitStatus, io::Error>> = None;
            let mut poll_ms = 1u64;
            let mut cancelled = false;

            loop {
                if opt_done.is_none() {
                    match opt_child.try_wait() {
                        Ok(Some(st)) => opt_done = Some(Ok(st)),
                        Ok(None) => {}
                        Err(e) => opt_done = Some(Err(e)),
                    }
                }
                if llc_done.is_none() {
                    match llc_child.try_wait() {
                        Ok(Some(st)) => llc_done = Some(Ok(st)),
                        Ok(None) => {}
                        Err(e) => llc_done = Some(Err(e)),
                    }
                }
                if is_stopped(cancel, abort) {
                    cancelled = true;
                    if opt_done.is_none() {
                        stop(&mut opt_child);
                    }
                    if llc_done.is_none() {
                        stop(&mut llc_child);
                    }
                    break;
                }
                if limit_hit.load(Ordering::Acquire) {
                    if opt_done.is_none() {
                        stop(&mut opt_child);
                    }
                    if llc_done.is_none() {
                        stop(&mut llc_child);
                    }
                    break;
                }
                if let Some(Ok(st)) = &opt_done
                    && !st.success()
                {
                    if llc_done.is_none() {
                        stop(&mut llc_child);
                    }
                    break;
                }
                if matches!(opt_done, Some(Err(_))) || matches!(llc_done, Some(Err(_))) {
                    if opt_done.is_none() {
                        stop(&mut opt_child);
                    }
                    if llc_done.is_none() {
                        stop(&mut llc_child);
                    }
                    break;
                }
                if opt_done.is_some() && llc_done.is_some() {
                    break;
                }
                thread::sleep(Duration::from_millis(poll_ms));
                poll_ms = (poll_ms * 2).min(15);
            }

            end_group(&opt_child);
            end_group(&llc_child);

            let opt_err_bytes = opt_err_h.join().unwrap_or_default();
            let llc_err_bytes = llc_err_h.join().unwrap_or_default();
            let bc_read = bc_h
                .join()
                .unwrap_or(BoundedRead::Err("opt pipe reader failed".into()));
            let obj_read = obj_h
                .join()
                .unwrap_or(BoundedRead::Err("llc pipe reader failed".into()));
            (
                opt_done,
                llc_done,
                opt_err_bytes,
                llc_err_bytes,
                bc_read,
                obj_read,
                cancelled,
            )
        });

    if was_cancelled {
        return Err(Failure::Cancelled);
    }
    match opt_status {
        Some(Ok(st)) if st.success() => {}
        Some(Ok(st)) => return Err(exit_failure(opt_step, st, &[opt_err_bytes])),
        Some(Err(e)) => return Err(failed(opt_step, &e.to_string())),
        None => {
            if let BoundedRead::Oversized { seen, limit } = bc_read {
                return Err(oversized_failure(opt_step, &opt_out.path, seen, limit));
            }
            return Err(failed(opt_step, "opt terminated unexpectedly"));
        }
    }
    let bc_bytes = match bc_read {
        BoundedRead::Ok(bytes) => bytes,
        BoundedRead::Oversized { seen, limit } => {
            return Err(oversized_failure(opt_step, &opt_out.path, seen, limit));
        }
        BoundedRead::Err(why) => return Err(failed(opt_step, &why)),
    };
    match llc_status {
        Some(Ok(st)) if st.success() => {}
        Some(Ok(st)) => return Err(exit_failure(llc_step, st, &[llc_err_bytes])),
        Some(Err(e)) => return Err(failed(llc_step, &e.to_string())),
        None => {
            if let BoundedRead::Oversized { seen, limit } = obj_read {
                return Err(oversized_failure(llc_step, &llc_out.path, seen, limit));
            }
            return Err(failed(llc_step, "llc terminated unexpectedly"));
        }
    }
    let obj_bytes = match obj_read {
        BoundedRead::Ok(bytes) => bytes,
        BoundedRead::Oversized { seen, limit } => {
            return Err(oversized_failure(llc_step, &llc_out.path, seen, limit));
        }
        BoundedRead::Err(why) => return Err(failed(llc_step, &why)),
    };

    let bc_artifact = Artifact {
        path: opt_out.path.clone(),
        contents: bc_bytes,
        kind: opt_out.kind,
    };
    let obj_artifact = Artifact {
        path: llc_out.path.clone(),
        contents: obj_bytes,
        kind: llc_out.kind,
    };

    if !is_stopped(cancel, abort)
        && let Some(dir) = cache_dir
    {
        if let Some(key) = opt_cache_key {
            step_cache::store(dir, key, slice::from_ref(&bc_artifact));
        }
        let llc_key = step_cache::action_key(
            llc_step,
            &[(pipe_args.bc_path.clone(), bc_artifact.contents.as_slice())],
        );
        step_cache::store(dir, &llc_key, slice::from_ref(&obj_artifact));
    }

    Ok((vec![bc_artifact], vec![obj_artifact]))
}

fn tee_opt_to_llc<R: Read, W: Write>(
    opt_stdout: Option<R>,
    mut llc_stdin: Option<W>,
    limit: usize,
    hit: &AtomicBool,
) -> BoundedRead {
    let Some(mut stream) = opt_stdout else {
        drop(llc_stdin);
        return BoundedRead::Ok(Vec::new());
    };
    let mut bc = Vec::new();
    let mut buf = [0u8; PIPE_CHUNK];
    loop {
        match stream.read(&mut buf) {
            Ok(0) => {
                drop(llc_stdin);
                return BoundedRead::Ok(bc);
            }
            Ok(n) => {
                let total = bc.len().saturating_add(n);
                if total > limit {
                    drop(llc_stdin);
                    hit.store(true, Ordering::Release);
                    return BoundedRead::Oversized { seen: total, limit };
                }
                let chunk = &buf[..n];
                bc.extend_from_slice(chunk);
                if let Some(ref mut writer) = llc_stdin
                    && writer.write_all(chunk).is_err()
                {
                    // Drop the broken pipe so `opt` is not killed by SIGPIPE before
                    // `llc`'s real diagnostic is collected.
                    llc_stdin = None;
                }
            }
            Err(e) => {
                drop(llc_stdin);
                return BoundedRead::Err(e.to_string());
            }
        }
    }
}
