//! Bounded local warm LLVM worker pool (`LlvmStepPool`) with job-token
//! stale-reply rejection, worker crash recovery, and workspace recycling (`#2557`).

pub(super) mod budget;
pub(super) mod dag;
pub(super) mod exec;
pub(super) mod fused;
#[cfg(all(test, unix))]
mod tests;
#[cfg(all(test, unix))]
mod tests_resilience;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, mpsc};
use std::time::Duration;
use std::{env, fs, io, process, thread};

use flick_backend::ToolchainStep;
use flick_backend::host::runtime::Cancellation;

use crate::artifact::Artifact;
use crate::backends::tools::ToolSession;
use crate::backends::tools::llvm::FusedPipeArgs;
use crate::publish::Beside;
pub(crate) use budget::{
    PoolConfig, ResourceBudget, StepCost, estimate_fused_cost, estimate_step_cost,
};
use exec::{
    Failure, JobDirGuard, WorkDir, create_private_dir, execute_single_step, failed, is_stopped,
};
use fused::execute_fused_opt_llc;

/// Monotonic token uniquely tagging one submitted job within a build epoch.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct JobToken {
    pub build_epoch: u64,
    pub job_id: u64,
}

/// Where a worker creates the step's isolated per-job directory.
pub(crate) enum WorkLocation {
    BesideOut(PathBuf),
    WorkerScratch,
}

/// Boxed payload for a single toolchain step.
pub(crate) struct SingleJobSpec {
    pub step_index: usize,
    pub step: ToolchainStep,
    pub inputs: Vec<(String, Vec<u8>)>,
    pub reads: Vec<(String, PathBuf)>,
    pub cache_key: Option<String>,
    pub allow_stdio_pipe: bool,
}

/// Boxed payload for a fused piped `opt | llc` pair.
pub(crate) struct FusedJobSpec {
    pub opt_index: usize,
    pub llc_index: usize,
    pub opt_step: ToolchainStep,
    pub llc_step: ToolchainStep,
    pub opt_inputs: Vec<(String, Vec<u8>)>,
    pub pipe_args: FusedPipeArgs,
    pub opt_cache_key: Option<String>,
}

/// Work payload executed by a pool worker.
pub(crate) enum JobSpec {
    Single(Box<SingleJobSpec>),
    FusedOptLlc(Box<FusedJobSpec>),
    #[cfg(test)]
    InjectPanic {
        step_index: usize,
    },
}

pub(crate) struct JobRequest {
    pub token: JobToken,
    pub location: WorkLocation,
    pub tools: Arc<ToolSession>,
    pub cancel: Cancellation,
    pub abort: Arc<AtomicBool>,
    pub cache_dir: Option<PathBuf>,
    pub spec: JobSpec,
}

pub(crate) enum JobOutput {
    Single {
        step_index: usize,
        artifacts: Vec<Artifact>,
    },
    Fused {
        opt_index: usize,
        llc_index: usize,
        opt_artifacts: Vec<Artifact>,
        llc_artifacts: Vec<Artifact>,
    },
}

/// Metadata tracked by the coordinator for each in-flight job.
#[derive(Debug, Clone, Copy)]
pub(crate) struct InFlightMeta {
    pub order_rank: usize,
    pub cost: StepCost,
}

pub(crate) struct AcceptedReply {
    pub meta: InFlightMeta,
    pub outcome: Result<JobOutput, Failure>,
}

enum WorkerMsg {
    Run(Box<JobRequest>),
    Shutdown,
}

pub(crate) enum WorkerEvent {
    Completed {
        token: JobToken,
        worker_id: usize,
        worker_gen: u64,
        outcome: Result<JobOutput, Failure>,
    },
    Fault {
        token: JobToken,
        worker_id: usize,
        worker_gen: u64,
        reason: String,
    },
}

struct WorkerSlot {
    id: usize,
    generation: u64,
    scratch_root: PathBuf,
    busy: bool,
    jobs_run: usize,
    tx: mpsc::Sender<WorkerMsg>,
    handle: Option<thread::JoinHandle<()>>,
}

/// Bounded local worker pool keeping warm threads and private scratch workspaces.
pub(crate) struct LlvmStepPool {
    pool_root: PathBuf,
    config: PoolConfig,
    next_epoch: u64,
    next_job_id: u64,
    workers: Vec<WorkerSlot>,
    reply_tx: mpsc::Sender<WorkerEvent>,
    reply_rx: mpsc::Receiver<WorkerEvent>,
    stale_replies_rejected: usize,
    recycled_workers: usize,
}

impl LlvmStepPool {
    pub(crate) fn new(config: PoolConfig) -> io::Result<Self> {
        static POOL_SEQ: AtomicUsize = AtomicUsize::new(0);
        let seq = POOL_SEQ.fetch_add(1, Ordering::Relaxed);
        let pool_root = env::temp_dir().join(format!("flick-llvm-pool-{}-{seq}", process::id()));
        create_private_dir(&pool_root)?;
        let (reply_tx, reply_rx) = mpsc::channel();
        Ok(Self {
            pool_root,
            config,
            next_epoch: 0,
            next_job_id: 0,
            workers: Vec::new(),
            reply_tx,
            reply_rx,
            stale_replies_rejected: 0,
            recycled_workers: 0,
        })
    }

    #[cfg(test)]
    pub(crate) fn config(&self) -> &PoolConfig {
        &self.config
    }

    /// Advances the build epoch so any stray reply from an earlier epoch is rejected.
    pub(crate) fn begin_build(&mut self) -> u64 {
        self.next_epoch = self.next_epoch.wrapping_add(1).max(1);
        self.next_epoch
    }

    pub(crate) fn next_job_token(&mut self, build_epoch: u64) -> JobToken {
        self.next_job_id = self.next_job_id.wrapping_add(1).max(1);
        JobToken {
            build_epoch,
            job_id: self.next_job_id,
        }
    }

    /// Returns an idle worker index, lazily spawning up to `config.max_workers`.
    pub(crate) fn acquire_idle_worker(&mut self) -> io::Result<Option<usize>> {
        if let Some(slot) = self.workers.iter().find(|w| !w.busy) {
            return Ok(Some(slot.id));
        }
        if self.workers.len() >= self.config.max_workers {
            return Ok(None);
        }
        let id = self.workers.len();
        let slot = spawn_worker(&self.pool_root, id, 1, self.reply_tx.clone())?;
        self.workers.push(slot);
        Ok(Some(id))
    }

    /// Submits `req` to `worker_id`, transparently recycling a dead worker once if needed.
    pub(crate) fn dispatch(&mut self, worker_id: usize, req: JobRequest) -> Result<(), String> {
        let send = self.workers[worker_id]
            .tx
            .send(WorkerMsg::Run(Box::new(req)));
        match send {
            Ok(()) => {
                self.workers[worker_id].busy = true;
                Ok(())
            }
            Err(mpsc::SendError(WorkerMsg::Run(retry_req))) => {
                self.recycle_worker(worker_id)
                    .map_err(|e| format!("failed to recycle LLVM worker {worker_id}: {e}"))?;
                self.workers[worker_id]
                    .tx
                    .send(WorkerMsg::Run(retry_req))
                    .map_err(|_| format!("LLVM worker {worker_id} unavailable after recycle"))?;
                self.workers[worker_id].busy = true;
                Ok(())
            }
            Err(_) => unreachable!("only JobRequest is dispatched"),
        }
    }

    pub(crate) fn poll_event(&self, timeout: Duration) -> Option<WorkerEvent> {
        self.reply_rx.recv_timeout(timeout).ok()
    }

    /// Processes a worker event, enforcing epoch/job-id stale-reply rejection and
    /// automatic crash recovery or periodic scratch-workspace recycling.
    pub(crate) fn accept_event(
        &mut self,
        event: WorkerEvent,
        expected_epoch: u64,
        active_jobs: &mut BTreeMap<u64, InFlightMeta>,
    ) -> Option<AcceptedReply> {
        match event {
            WorkerEvent::Completed {
                token,
                worker_id,
                worker_gen,
                outcome,
            } => {
                let mut needs_recycle = false;
                if let Some(slot) = self.workers.get_mut(worker_id)
                    && slot.generation == worker_gen
                {
                    slot.busy = false;
                    slot.jobs_run += 1;
                    needs_recycle =
                        outcome.is_err() || slot.jobs_run >= self.config.recycle_after_jobs;
                }
                if needs_recycle {
                    let _ = self.recycle_worker(worker_id);
                }
                if token.build_epoch != expected_epoch {
                    self.stale_replies_rejected += 1;
                    return None;
                }
                let Some(meta) = active_jobs.remove(&token.job_id) else {
                    self.stale_replies_rejected += 1;
                    return None;
                };
                Some(AcceptedReply { meta, outcome })
            }
            WorkerEvent::Fault {
                token,
                worker_id,
                worker_gen,
                reason,
            } => {
                if self
                    .workers
                    .get(worker_id)
                    .is_some_and(|s| s.generation == worker_gen)
                {
                    let _ = self.recycle_worker(worker_id);
                }
                if token.build_epoch != expected_epoch {
                    self.stale_replies_rejected += 1;
                    return None;
                }
                let Some(meta) = active_jobs.remove(&token.job_id) else {
                    self.stale_replies_rejected += 1;
                    return None;
                };
                Some(AcceptedReply {
                    meta,
                    outcome: Err(Failure::Step(reason)),
                })
            }
        }
    }

    /// Waits until every busy worker has stopped and reported back (strict quiescence),
    /// returning any deterministic errors observed before shutdown.
    pub(crate) fn drain_until_quiescent(
        &mut self,
        expected_epoch: u64,
        active_jobs: &mut BTreeMap<u64, InFlightMeta>,
        first_error: &mut Option<(usize, Failure)>,
    ) {
        while !active_jobs.is_empty() || self.workers.iter().any(|w| w.busy) {
            match self.reply_rx.recv_timeout(Duration::from_secs(5)) {
                Ok(event) => {
                    if let Some(accepted) = self.accept_event(event, expected_epoch, active_jobs)
                        && let Err(err) = accepted.outcome
                        && !matches!(err, Failure::Cancelled)
                    {
                        record_earliest_error(first_error, accepted.meta.order_rank, err);
                    }
                }
                Err(mpsc::RecvTimeoutError::Timeout) => {
                    let any_alive = self
                        .workers
                        .iter()
                        .any(|w| w.handle.as_ref().is_some_and(|h| !h.is_finished()));
                    if !any_alive {
                        break;
                    }
                }
                Err(mpsc::RecvTimeoutError::Disconnected) => break,
            }
        }
    }

    fn recycle_worker(&mut self, worker_id: usize) -> io::Result<()> {
        let old_gen = self.workers[worker_id].generation;
        let old_root = self.workers[worker_id].scratch_root.clone();
        let _ = self.workers[worker_id].tx.send(WorkerMsg::Shutdown);
        if let Some(handle) = self.workers[worker_id].handle.take() {
            let _ = handle.join();
        }
        let _ = fs::remove_dir_all(&old_root);
        let next_gen = old_gen + 1;
        self.workers[worker_id] =
            spawn_worker(&self.pool_root, worker_id, next_gen, self.reply_tx.clone())?;
        self.recycled_workers += 1;
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn pool_root(&self) -> &Path {
        &self.pool_root
    }

    #[cfg(test)]
    pub(crate) fn stale_replies_rejected(&self) -> usize {
        self.stale_replies_rejected
    }

    #[cfg(test)]
    pub(crate) fn recycled_workers(&self) -> usize {
        self.recycled_workers
    }

    #[cfg(test)]
    pub(crate) fn inject_synthetic_reply(&self, event: WorkerEvent) {
        let _ = self.reply_tx.send(event);
    }
}

impl Drop for LlvmStepPool {
    fn drop(&mut self) {
        for slot in &self.workers {
            let _ = slot.tx.send(WorkerMsg::Shutdown);
        }
        for slot in &mut self.workers {
            if let Some(handle) = slot.handle.take() {
                let _ = handle.join();
            }
        }
        let _ = fs::remove_dir_all(&self.pool_root);
    }
}

pub(crate) fn record_earliest_error(
    slot: &mut Option<(usize, Failure)>,
    order_rank: usize,
    err: Failure,
) {
    if slot.as_ref().is_none_or(|(rank, _)| order_rank < *rank) {
        *slot = Some((order_rank, err));
    }
}

/// RAII guard reporting a worker thread panic cleanly back to the coordinator.
struct ActiveJobGuard {
    worker_id: usize,
    worker_gen: u64,
    token: Option<JobToken>,
    reply_tx: mpsc::Sender<WorkerEvent>,
}

impl ActiveJobGuard {
    fn complete(mut self, outcome: Result<JobOutput, Failure>) {
        if let Some(token) = self.token.take() {
            let _ = self.reply_tx.send(WorkerEvent::Completed {
                token,
                worker_id: self.worker_id,
                worker_gen: self.worker_gen,
                outcome,
            });
        }
    }
}

impl Drop for ActiveJobGuard {
    fn drop(&mut self) {
        if let Some(token) = self.token.take() {
            let _ = self.reply_tx.send(WorkerEvent::Fault {
                token,
                worker_id: self.worker_id,
                worker_gen: self.worker_gen,
                reason: format!(
                    "LLVM pool worker {} crashed while running step",
                    self.worker_id
                ),
            });
        }
    }
}

fn spawn_worker(
    pool_root: &Path,
    id: usize,
    generation: u64,
    reply_tx: mpsc::Sender<WorkerEvent>,
) -> io::Result<WorkerSlot> {
    let scratch_root = pool_root.join(format!("w{id}-g{generation}"));
    create_private_dir(&scratch_root)?;
    let (tx, rx) = mpsc::channel::<WorkerMsg>();
    let worker_root = scratch_root.clone();
    let handle = thread::Builder::new()
        .name(format!("flick-llvm-w{id}-g{generation}"))
        .spawn(move || {
            while let Ok(msg) = rx.recv() {
                match msg {
                    WorkerMsg::Shutdown => break,
                    WorkerMsg::Run(req) => {
                        let req = *req;
                        let guard = ActiveJobGuard {
                            worker_id: id,
                            worker_gen: generation,
                            token: Some(req.token),
                            reply_tx: reply_tx.clone(),
                        };
                        let outcome = run_worker_request(&worker_root, req);
                        guard.complete(outcome);
                    }
                }
            }
        })?;
    Ok(WorkerSlot {
        id,
        generation,
        scratch_root,
        busy: false,
        jobs_run: 0,
        tx,
        handle: Some(handle),
    })
}

fn run_worker_request(worker_root: &Path, req: JobRequest) -> Result<JobOutput, Failure> {
    if is_stopped(&req.cancel, &req.abort) {
        return Err(Failure::Cancelled);
    }
    let work_dir = match req.location {
        WorkLocation::BesideOut(out) => WorkDir::Beside(
            Beside::new(&out).map_err(|e| Failure::Step(format!("cannot create work dir: {e}")))?,
        ),
        WorkLocation::WorkerScratch => WorkDir::Isolated(
            JobDirGuard::create_under(worker_root, req.token.build_epoch, req.token.job_id)
                .map_err(|e| Failure::Step(format!("cannot create isolated job dir: {e}")))?,
        ),
    };
    execute_spec(
        req.spec,
        work_dir.path(),
        &req.tools,
        &req.cancel,
        &req.abort,
        req.cache_dir.as_deref(),
    )
}

/// Runs a single request inline on the calling thread (used below `pool_threshold` or 1 worker).
pub(crate) fn run_inline_request(
    step_for_err: &ToolchainStep,
    out: &Path,
    req: JobRequest,
) -> Result<JobOutput, Failure> {
    if is_stopped(&req.cancel, &req.abort) {
        return Err(Failure::Cancelled);
    }
    let work = Beside::new(out).map_err(|e| failed(step_for_err, &e.to_string()))?;
    execute_spec(
        req.spec,
        work.path(),
        &req.tools,
        &req.cancel,
        &req.abort,
        req.cache_dir.as_deref(),
    )
}

fn execute_spec(
    spec: JobSpec,
    work_dir: &Path,
    tools: &ToolSession,
    cancel: &Cancellation,
    abort: &AtomicBool,
    cache_dir: Option<&Path>,
) -> Result<JobOutput, Failure> {
    match spec {
        JobSpec::Single(single) => {
            let SingleJobSpec {
                step_index,
                step,
                inputs,
                reads,
                cache_key,
                allow_stdio_pipe,
            } = *single;
            let artifacts = execute_single_step(
                &step,
                &inputs,
                &reads,
                work_dir,
                tools,
                cancel,
                abort,
                cache_dir,
                cache_key.as_deref(),
                allow_stdio_pipe,
            )?;
            Ok(JobOutput::Single {
                step_index,
                artifacts,
            })
        }
        JobSpec::FusedOptLlc(fused) => {
            let FusedJobSpec {
                opt_index,
                llc_index,
                opt_step,
                llc_step,
                opt_inputs,
                pipe_args,
                opt_cache_key,
            } = *fused;
            let (opt_artifacts, llc_artifacts) = execute_fused_opt_llc(
                &opt_step,
                &llc_step,
                &opt_inputs,
                &pipe_args,
                work_dir,
                tools,
                cancel,
                abort,
                cache_dir,
                opt_cache_key.as_deref(),
            )?;
            Ok(JobOutput::Fused {
                opt_index,
                llc_index,
                opt_artifacts,
                llc_artifacts,
            })
        }
        #[cfg(test)]
        JobSpec::InjectPanic { step_index } => {
            let _ = fs::write(work_dir.join("partial.o"), b"partial");
            panic!("injected worker crash on step {step_index}");
        }
    }
}
