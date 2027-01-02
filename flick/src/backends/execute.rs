//! Runs the toolchain steps of a validated generation using a dynamic DAG
//! ready-queue over a bounded warm LLVM worker pool (`#2557`).
//!
//! Hermetic steps (without host `reads`) consult the verified content-addressed
//! step cache (`#2556`). Cache misses start immediately as soon as their
//! dependencies complete, without wave barriers, respecting one unified CPU and
//! memory budget. Eligible `llvm-opt*` -> `llvm-llc*` pairs run over bounded
//! pipes while preserving exact per-step cache keys and deterministic outputs.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use flick_backend::BuildResult;
use flick_backend::host::runtime::Cancellation;

use super::llvm_pool::dag::{
    DagPlan, PendingMiss, apply_job_output, assemble_outputs, commit_step, resolve_input_slices,
};
pub(super) use super::llvm_pool::exec::Failure;
use super::llvm_pool::exec::failed;
#[cfg(test)]
pub(super) use super::llvm_pool::exec::read_output;
use super::llvm_pool::{
    InFlightMeta, JobRequest, JobSpec, JobToken, LlvmStepPool, PoolConfig, ResourceBudget,
    WorkLocation, estimate_fused_cost, estimate_step_cost, record_earliest_error,
    run_inline_request,
};
use super::tools::llvm::{args_escape_workdir, is_llvm_tool};
use super::tools::{Tool, ToolSession};
use crate::artifact::Artifact;
use crate::cache::step_cache::{self, StepStats};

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

/// Runs every step using the dynamic DAG ready-queue against an optional `cache_dir`.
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
    let config = PoolConfig::from_env();
    run_dag(
        result, order, sources, reads, tools, out, cancel, cache_dir, &config, None,
    )
}

/// Runs a build DAG against a caller-owned persistent [`LlvmStepPool`], allowing
/// warm worker threads and scratch roots to be reused across builds.
#[cfg(test)]
#[expect(
    clippy::too_many_arguments,
    reason = "test entry point injecting a shared warm pool across builds"
)]
pub(super) fn run_with_pool(
    result: &BuildResult,
    order: &[usize],
    sources: &BTreeMap<String, Vec<u8>>,
    reads: &Reads,
    tools: &[Tool],
    out: &Path,
    cancel: &Cancellation,
    cache_dir: Option<&Path>,
    pool: &mut LlvmStepPool,
) -> Result<(Vec<Artifact>, StepStats), Failure> {
    let config = pool.config().clone();
    run_dag(
        result,
        order,
        sources,
        reads,
        tools,
        out,
        cancel,
        cache_dir,
        &config,
        Some(pool),
    )
}

/// Runs a build DAG with an explicit [`PoolConfig`] (used to test worker counts and fresh fallback).
#[cfg(test)]
#[expect(
    clippy::too_many_arguments,
    reason = "test entry point selecting explicit pool config without process env races"
)]
pub(super) fn run_with_config(
    result: &BuildResult,
    order: &[usize],
    sources: &BTreeMap<String, Vec<u8>>,
    reads: &Reads,
    tools: &[Tool],
    out: &Path,
    cancel: &Cancellation,
    cache_dir: Option<&Path>,
    config: &PoolConfig,
) -> Result<(Vec<Artifact>, StepStats), Failure> {
    run_dag(
        result, order, sources, reads, tools, out, cancel, cache_dir, config, None,
    )
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "event-driven DAG scheduler coordinating cache hits, budget admission, worker dispatch, and deterministic assembly"
)]
fn run_dag(
    result: &BuildResult,
    order: &[usize],
    sources: &BTreeMap<String, Vec<u8>>,
    reads: &Reads,
    tools: &[Tool],
    out: &Path,
    cancel: &Cancellation,
    cache_dir: Option<&Path>,
    config: &PoolConfig,
    external_pool: Option<&mut LlvmStepPool>,
) -> Result<(Vec<Artifact>, StepStats), Failure> {
    if order.is_empty() {
        return Ok((Vec::new(), StepStats::default()));
    }

    let allow_warm =
        !config.fresh_tools && (external_pool.is_some() || order.len() >= config.pool_threshold);
    let mut plan = DagPlan::build(result, order, reads, allow_warm);
    let session = Arc::new(ToolSession::new(tools));
    let abort = Arc::new(AtomicBool::new(false));
    let mut stats = StepStats::default();

    let mut step_artifacts: BTreeMap<usize, Vec<Artifact>> = BTreeMap::new();
    let mut artifact_owner: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    let mut claimed: BTreeSet<usize> = BTreeSet::new();
    let mut ready_queue: BinaryHeap<((usize, Reverse<usize>), usize)> = BinaryHeap::new();

    for &idx in order {
        if plan.remaining_deps[&idx] == 0 {
            ready_queue.push((plan.priority(idx), idx));
        }
    }

    let mut miss_queue: Vec<PendingMiss> = Vec::new();
    let mut owned_pool: Option<LlvmStepPool> = None;
    let mut external_pool = external_pool;
    let mut build_epoch: Option<u64> = None;
    let mut active_jobs: BTreeMap<u64, InFlightMeta> = BTreeMap::new();
    let mut budget = ResourceBudget::new(config.max_workers, config.mem_budget_mb);
    let mut first_error: Option<(usize, Failure)> = None;

    loop {
        while let Some((_, idx)) = ready_queue.pop() {
            if claimed.contains(&idx) || step_artifacts.contains_key(&idx) {
                continue;
            }
            if cancel.is_cancelled() || first_error.is_some() {
                break;
            }
            let step = &result.steps[idx];
            let slices =
                match resolve_input_slices(step, result, &artifact_owner, &step_artifacts, sources)
                {
                    Ok(slices) => slices,
                    Err(why) => {
                        record_earliest_error(
                            &mut first_error,
                            plan.order_rank[&idx],
                            failed(step, &why),
                        );
                        abort.store(true, Ordering::Release);
                        break;
                    }
                };
            let step_reads = reads.get(&idx).cloned().unwrap_or_default();
            let has_reads = !step_reads.is_empty();
            let cache_key = if !has_reads && cache_dir.is_some() {
                Some(step_cache::action_key(step, &slices))
            } else {
                None
            };
            if let (Some(dir), Some(key)) = (cache_dir, cache_key.as_deref())
                && let Some(cached) = step_cache::load(dir, key, &step.outputs)
            {
                stats.record_step(step, true);
                commit_step(
                    idx,
                    step,
                    cached,
                    &mut step_artifacts,
                    &mut artifact_owner,
                    &mut plan,
                    &claimed,
                    &mut ready_queue,
                );
                continue;
            }

            stats.record_step(step, false);
            let input_bytes: usize = slices.iter().map(|(_, b)| b.len()).sum();
            let owned_inputs: Vec<(String, Vec<u8>)> =
                slices.into_iter().map(|(p, b)| (p, b.to_vec())).collect();

            if let Some((llc_idx, pipe_args)) = plan.fusable_pair.get(&idx).cloned()
                && !claimed.contains(&llc_idx)
                && !step_artifacts.contains_key(&llc_idx)
            {
                claimed.insert(llc_idx);
                stats.record_step(&result.steps[llc_idx], false);
                miss_queue.push(PendingMiss {
                    priority: plan.priority(idx),
                    order_rank: plan.order_rank[&idx],
                    step_for_err_index: idx,
                    cost: estimate_fused_cost(input_bytes),
                    location: WorkLocation::WorkerScratch,
                    spec: JobSpec::FusedOptLlc(Box::new(super::llvm_pool::FusedJobSpec {
                        opt_index: idx,
                        llc_index: llc_idx,
                        opt_step: step.clone(),
                        llc_step: result.steps[llc_idx].clone(),
                        opt_inputs: owned_inputs,
                        pipe_args,
                        opt_cache_key: cache_key,
                    })),
                });
            } else {
                let hermetic_llvm = allow_warm
                    && !has_reads
                    && is_llvm_tool(&step.toolchain.id)
                    && !args_escape_workdir(&step.arguments);
                let location = if hermetic_llvm {
                    WorkLocation::WorkerScratch
                } else {
                    WorkLocation::BesideOut(out.to_path_buf())
                };
                miss_queue.push(PendingMiss {
                    priority: plan.priority(idx),
                    order_rank: plan.order_rank[&idx],
                    step_for_err_index: idx,
                    cost: estimate_step_cost(step, input_bytes, config.max_workers),
                    location,
                    spec: JobSpec::Single(Box::new(super::llvm_pool::SingleJobSpec {
                        step_index: idx,
                        step: step.clone(),
                        inputs: owned_inputs,
                        reads: step_reads,
                        cache_key,
                        allow_stdio_pipe: allow_warm,
                    })),
                });
            }
        }

        if cancel.is_cancelled() || first_error.is_some() {
            abort.store(true, Ordering::Release);
            if let (Some(pool), Some(epoch)) = (
                active_pool_mut(&mut external_pool, &mut owned_pool),
                build_epoch,
            ) {
                pool.drain_until_quiescent(epoch, &mut active_jobs, &mut first_error);
            }
            break;
        }

        let uncompleted = order.len().saturating_sub(step_artifacts.len());
        let use_pool = external_pool.is_some()
            || (config.max_workers > 1
                && (!active_jobs.is_empty()
                    || miss_queue.len() >= 2
                    || (allow_warm
                        && uncompleted >= config.pool_threshold
                        && !miss_queue.is_empty())));

        if !miss_queue.is_empty() {
            miss_queue.sort_by_key(|a| Reverse(a.priority));
            if !use_pool {
                let job = miss_queue.remove(0);
                let req = JobRequest {
                    token: JobToken {
                        build_epoch: 0,
                        job_id: 0,
                    },
                    location: job.location,
                    tools: Arc::clone(&session),
                    cancel: cancel.clone(),
                    abort: Arc::clone(&abort),
                    cache_dir: cache_dir.map(Path::to_path_buf),
                    spec: job.spec,
                };
                match run_inline_request(&result.steps[job.step_for_err_index], out, req) {
                    Ok(output) => apply_job_output(
                        result,
                        output,
                        &mut step_artifacts,
                        &mut artifact_owner,
                        &mut plan,
                        &claimed,
                        &mut ready_queue,
                    ),
                    Err(Failure::Cancelled) => {
                        abort.store(true, Ordering::Release);
                        break;
                    }
                    Err(err) => {
                        record_earliest_error(&mut first_error, job.order_rank, err);
                        abort.store(true, Ordering::Release);
                        break;
                    }
                }
                continue;
            }

            if external_pool.is_none() && owned_pool.is_none() {
                match LlvmStepPool::new(config.clone()) {
                    Ok(pool) => owned_pool = Some(pool),
                    Err(e) => {
                        record_earliest_error(
                            &mut first_error,
                            miss_queue[0].order_rank,
                            failed(
                                &result.steps[miss_queue[0].step_for_err_index],
                                &e.to_string(),
                            ),
                        );
                        abort.store(true, Ordering::Release);
                        break;
                    }
                }
            }
            let pool = active_pool_mut(&mut external_pool, &mut owned_pool)
                .expect("pool initialized when use_pool is true");
            let epoch = *build_epoch.get_or_insert_with(|| pool.begin_build());

            while let Some(pos) = miss_queue.iter().position(|m| budget.can_admit(m.cost)) {
                let worker_id = match pool.acquire_idle_worker() {
                    Ok(Some(id)) => id,
                    Ok(None) => break,
                    Err(e) => {
                        let job = &miss_queue[pos];
                        record_earliest_error(
                            &mut first_error,
                            job.order_rank,
                            failed(&result.steps[job.step_for_err_index], &e.to_string()),
                        );
                        abort.store(true, Ordering::Release);
                        break;
                    }
                };
                let job = miss_queue.remove(pos);
                let token = pool.next_job_token(epoch);
                let req = JobRequest {
                    token,
                    location: job.location,
                    tools: Arc::clone(&session),
                    cancel: cancel.clone(),
                    abort: Arc::clone(&abort),
                    cache_dir: cache_dir.map(Path::to_path_buf),
                    spec: job.spec,
                };
                if let Err(why) = pool.dispatch(worker_id, req) {
                    record_earliest_error(
                        &mut first_error,
                        job.order_rank,
                        failed(&result.steps[job.step_for_err_index], &why),
                    );
                    abort.store(true, Ordering::Release);
                    break;
                }
                budget.acquire(job.cost);
                active_jobs.insert(
                    token.job_id,
                    InFlightMeta {
                        order_rank: job.order_rank,
                        cost: job.cost,
                    },
                );
            }
        }

        if !active_jobs.is_empty() {
            let pool = active_pool_mut(&mut external_pool, &mut owned_pool)
                .expect("active jobs require a pool");
            let epoch = build_epoch.expect("build epoch set before dispatch");
            if let Some(event) = pool.poll_event(Duration::from_millis(10))
                && let Some(accepted) = pool.accept_event(event, epoch, &mut active_jobs)
            {
                budget.release(accepted.meta.cost);
                match accepted.outcome {
                    Ok(output) => apply_job_output(
                        result,
                        output,
                        &mut step_artifacts,
                        &mut artifact_owner,
                        &mut plan,
                        &claimed,
                        &mut ready_queue,
                    ),
                    Err(Failure::Cancelled) => {
                        if cancel.is_cancelled() {
                            abort.store(true, Ordering::Release);
                        }
                    }
                    Err(err) => {
                        record_earliest_error(&mut first_error, accepted.meta.order_rank, err);
                        abort.store(true, Ordering::Release);
                    }
                }
            }
            continue;
        }

        if step_artifacts.len() >= order.len() {
            break;
        }
        if ready_queue.is_empty() && miss_queue.is_empty() {
            if let Some(&fallback) = order
                .iter()
                .find(|idx| !step_artifacts.contains_key(idx) && !claimed.contains(idx))
            {
                ready_queue.push((plan.priority(fallback), fallback));
            } else {
                break;
            }
        }
    }

    if cancel.is_cancelled() {
        return Err(Failure::Cancelled);
    }
    if let Some((_, err)) = first_error {
        return Err(err);
    }

    let outputs = assemble_outputs(result, order, &mut step_artifacts)?;
    Ok((outputs, stats))
}

fn active_pool_mut<'a>(
    external: &'a mut Option<&mut LlvmStepPool>,
    owned: &'a mut Option<LlvmStepPool>,
) -> Option<&'a mut LlvmStepPool> {
    if let Some(pool) = external.as_deref_mut() {
        Some(pool)
    } else {
        owned.as_mut()
    }
}

#[cfg(all(test, unix))]
#[path = "execute_cache_tests.rs"]
mod cache_tests;
#[cfg(all(test, unix))]
#[path = "execute_tests.rs"]
mod tests;
