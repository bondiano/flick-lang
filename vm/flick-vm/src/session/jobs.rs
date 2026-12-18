//! Background job management (`:bg`, `:jobs`, `:kill`) for [`VmSession`].

use std::collections::BTreeMap;
use std::slice;
use std::sync::atomic::{AtomicBool, Ordering};
#[cfg(test)]
use std::sync::mpsc::Sender;
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};

use flick_core::ir::memory::{Name, Program};

use super::format::{describe_cause, extract_unhandled_effect, is_interrupt_cause, render_value};
use super::program::SessionProgram;
use super::{HandlerKind, VmSession};
use crate::reference::{
    Heap, HostMode, ProgramOutcome, SessionHandlerKind, SessionPersistentState, SessionRunSpec,
    SessionStepStatus, SuspendedSessionEval, Value, allocate_execution_id,
    build_session_layer_value, execute_session_step, shutdown_persistent_state, start_session_eval,
    step_session_eval,
};
use crate::sandbox::{SandboxConfig, check_program_capabilities};

/// Monotonic background job identifier (`1, 2, ...`).
pub type JobId = u64;

/// Lifecycle status of a background job.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JobStatus {
    Running,
    Done(String),
    Failed(String),
    Killed,
}

impl JobStatus {
    pub fn label(&self) -> &'static str {
        match self {
            Self::Running => "running",
            Self::Done(_) => "done",
            Self::Failed(_) => "failed",
            Self::Killed => "killed",
        }
    }
}

/// Snapshot of a background job for `:jobs`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JobInfo {
    pub id: JobId,
    pub label: String,
    pub status: JobStatus,
}

/// Result of stopping a job via `:kill <id>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KillOutcome {
    pub id: JobId,
    pub status: JobStatus,
    pub stdout: String,
    pub leak_error: Option<String>,
}

struct JobShared {
    status: JobStatus,
    stdout: String,
    leak_error: Option<String>,
}

pub(super) struct BgJob {
    id: JobId,
    label: String,
    interrupt: Arc<AtomicBool>,
    shared: Arc<Mutex<JobShared>>,
    thread: Option<JoinHandle<()>>,
}

/// Step slice for background jobs so live hot swaps are observed promptly
/// between safe points without restarting the background thread.
const BG_STEP_SLICE: u64 = 512;

struct BgLiveProgram {
    generation: u64,
    program: Program,
    swaps: Vec<(u64, Vec<Name>)>,
}

struct BgRunInput {
    #[cfg(test)]
    on_first_yield: Option<Sender<()>>,
    program: Program,
    initial_generation: u64,
    live: Arc<Mutex<BgLiveProgram>>,
    entry: Name,
    root_layer_name: Option<Name>,
    layer_globals: Vec<Name>,
    handler_globals: Vec<(Name, SessionHandlerKind)>,
    fuel: u64,
    host_mode: HostMode,
    sandbox: SandboxConfig,
    interrupt: Arc<AtomicBool>,
    shared: Arc<Mutex<JobShared>>,
}

pub(super) struct JobTable {
    #[cfg(test)]
    pub(super) on_first_yield: Option<Sender<()>>,
    next_id: JobId,
    jobs: BTreeMap<JobId, BgJob>,
    live: Arc<Mutex<BgLiveProgram>>,
}

impl Default for JobTable {
    fn default() -> Self {
        Self {
            #[cfg(test)]
            on_first_yield: None,
            next_id: 0,
            jobs: BTreeMap::new(),
            live: Arc::new(Mutex::new(BgLiveProgram {
                generation: 0,
                program: Program::default(),
                swaps: Vec::new(),
            })),
        }
    }
}

impl JobTable {
    pub(super) fn new() -> Self {
        Self::default()
    }

    /// Broadcasts a committed hot swap to all currently running background jobs
    /// so their next global read observes the updated definitions live.
    pub(super) fn notify_swap(&self, program: &Program, swapped: &[Name]) {
        if swapped.is_empty() {
            return;
        }
        if let Ok(mut live) = self.live.lock() {
            live.generation = live.generation.saturating_add(1);
            let generation = live.generation;
            live.program = program.clone();
            live.swaps.push((generation, swapped.to_vec()));
        }
    }

    pub(super) fn list(&self) -> Vec<JobInfo> {
        self.jobs
            .values()
            .map(|job| {
                let status = job.shared.lock().map_or_else(
                    |_| JobStatus::Failed("job state poisoned".to_owned()),
                    |s| s.status.clone(),
                );
                JobInfo {
                    id: job.id,
                    label: job.label.clone(),
                    status,
                }
            })
            .collect()
    }

    pub(super) fn kill(&mut self, id: JobId) -> Result<KillOutcome, String> {
        let Some(job) = self.jobs.get_mut(&id) else {
            return Err(format!("no background job `{id}`"));
        };
        job.interrupt.store(true, Ordering::Release);
        if let Some(handle) = job.thread.take() {
            let _ = handle.join();
        }
        let guard = job
            .shared
            .lock()
            .map_err(|_| "background job lock poisoned".to_owned())?;
        Ok(KillOutcome {
            id,
            status: guard.status.clone(),
            stdout: guard.stdout.clone(),
            leak_error: guard.leak_error.clone(),
        })
    }

    pub(super) fn kill_all(&mut self) -> Result<(), String> {
        let ids: Vec<JobId> = self.jobs.keys().copied().collect();
        let mut first_leak = None;
        for id in ids {
            let outcome = self.kill(id)?;
            if let Some(leak) = outcome.leak_error {
                first_leak.get_or_insert(leak);
            }
        }
        match first_leak {
            Some(err) => Err(err),
            None => Ok(()),
        }
    }
}

impl VmSession {
    /// Spawns a background task (`:bg <expr>`) on a dedicated thread with its own
    /// interrupt flag and returns its [`JobId`] immediately.
    pub fn spawn_bg(
        &mut self,
        incoming: &Program,
        entry: &Name,
        root: Option<&Name>,
        label: String,
    ) -> Result<JobId, String> {
        self.check_services(incoming, slice::from_ref(entry), root)?;
        check_program_capabilities(
            incoming,
            Some(slice::from_ref(entry)),
            self.sandbox.capabilities,
        )
        .map_err(|err| err.to_string())?;
        self.program.load(incoming);
        if let Some(err) = self.ensure_root_layer(root, None) {
            return Err(format!("failed to initialize host layer: {err:?}"));
        }
        let id = self.jobs.next_id + 1;
        self.jobs.next_id = id;
        let interrupt = Arc::new(AtomicBool::new(false));
        let shared = Arc::new(Mutex::new(JobShared {
            status: JobStatus::Running,
            stdout: String::new(),
            leak_error: None,
        }));
        let initial_generation = self.jobs.live.lock().map_or(0, |mut live| {
            live.program = self.program.program().clone();
            live.generation
        });
        let input = BgRunInput {
            #[cfg(test)]
            on_first_yield: self.jobs.on_first_yield.take(),
            program: self.program.program().clone(),
            initial_generation,
            live: Arc::clone(&self.jobs.live),
            entry: entry.clone(),
            root_layer_name: self.root_layer_name.clone().or_else(|| root.cloned()),
            layer_globals: self.layers.iter().map(|l| l.global.clone()).collect(),
            handler_globals: self
                .handlers
                .iter()
                .map(|h| (h.global.clone(), HandlerKind::into(h.kind)))
                .collect(),
            fuel: self.fuel,
            host_mode: self.host_mode,
            sandbox: self.sandbox.clone(),
            interrupt: Arc::clone(&interrupt),
            shared: Arc::clone(&shared),
        };
        let thread = thread::Builder::new()
            .name(format!("flick-repl-bg-{id}"))
            .spawn(move || run_bg_thread(&input))
            .map_err(|e| format!("failed to spawn background job thread: {e}"))?;
        self.jobs.jobs.insert(
            id,
            BgJob {
                id,
                label,
                interrupt,
                shared,
                thread: Some(thread),
            },
        );
        Ok(id)
    }

    /// Lists all tracked background jobs and their live status.
    pub fn list_jobs(&self) -> Vec<JobInfo> {
        self.jobs.list()
    }

    /// Interrupts background job `id` and waits for its LIFO scope finalizers to finish.
    pub fn kill_job(&mut self, id: JobId) -> Result<KillOutcome, String> {
        self.jobs.kill(id)
    }
}

fn run_bg_thread(input: &BgRunInput) {
    let mut heap = Heap::new();
    let execution = allocate_execution_id();
    let mut persistent = SessionPersistentState::default();
    let mut stdout = String::new();
    let mut root_layer: Option<Value> = None;
    let mut provided_layers: Vec<Value> = Vec::new();
    let mut handlers: Vec<(Value, SessionHandlerKind)> = Vec::new();
    let status = execute_bg_job(
        input,
        &mut heap,
        execution,
        &mut persistent,
        &mut stdout,
        &mut root_layer,
        &mut provided_layers,
        &mut handlers,
    );

    // Release all owned heap roots and verify zero leaks on background exit.
    let mut teardown_err: Option<String> = None;
    for (closure, _) in handlers {
        if let Err(err) = heap.drop_value(closure) {
            teardown_err.get_or_insert_with(|| err.to_string());
        }
    }
    for layer in provided_layers {
        if let Err(err) = heap.drop_value(layer) {
            teardown_err.get_or_insert_with(|| err.to_string());
        }
    }
    if let Some(root) = root_layer
        && let Err(err) = heap.drop_value(root)
    {
        teardown_err.get_or_insert_with(|| err.to_string());
    }
    if let Err(err) = shutdown_persistent_state(&mut heap, &mut persistent) {
        teardown_err.get_or_insert_with(|| err.to_string());
    }
    if let Err(leak) = heap.finish() {
        teardown_err.get_or_insert_with(|| leak.to_string());
    }
    if let Ok(mut guard) = input.shared.lock() {
        guard.status = status;
        guard.stdout = stdout;
        guard.leak_error = teardown_err;
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "isolates background job execution from heap teardown"
)]
#[allow(clippy::too_many_lines)]
fn execute_bg_job(
    input: &BgRunInput,
    heap: &mut Heap,
    execution: usize,
    persistent: &mut SessionPersistentState,
    stdout: &mut String,
    root_layer: &mut Option<Value>,
    provided_layers: &mut Vec<Value>,
    handlers: &mut Vec<(Value, SessionHandlerKind)>,
) -> JobStatus {
    let codes = SessionProgram::synthetic_codes();
    if let Some(root_name) = &input.root_layer_name
        && input.program.globals.iter().any(|g| &g.name == root_name)
    {
        let spec = SessionRunSpec {
            entry: root_name,
            await_task: false,
            root_layer: None,
            provided_layers: &[],
            handlers: &[],
            fuel: input.fuel,
            host_mode: input.host_mode,
            program_args: &[],
            external_interrupt: Some(Arc::clone(&input.interrupt)),
            synthetic_codes: codes,
            sandbox: &input.sandbox,
        };
        let report = execute_session_step(heap, &input.program, execution, persistent, &spec, None);
        stdout.push_str(&report.stdout);
        match report.outcome {
            ProgramOutcome::Returned(layer) => *root_layer = Some(layer),
            other => return classify_bg_failure(heap, other),
        }
    }
    for layer_name in &input.layer_globals {
        let reps: Vec<Value> = provided_layers.iter().map(Value::representation).collect();
        let spec = SessionRunSpec {
            entry: layer_name,
            await_task: false,
            root_layer: root_layer.as_ref(),
            provided_layers: &reps,
            handlers: &[],
            fuel: input.fuel,
            host_mode: input.host_mode,
            program_args: &[],
            external_interrupt: Some(Arc::clone(&input.interrupt)),
            synthetic_codes: codes,
            sandbox: &input.sandbox,
        };
        let report =
            build_session_layer_value(heap, &input.program, execution, persistent, &spec, None);
        stdout.push_str(&report.stdout);
        match report.outcome {
            ProgramOutcome::Returned(val) => provided_layers.push(val),
            other => return classify_bg_failure(heap, other),
        }
    }
    for (handler_name, kind) in &input.handler_globals {
        let reps: Vec<Value> = provided_layers.iter().map(Value::representation).collect();
        let spec = SessionRunSpec {
            entry: handler_name,
            await_task: false,
            root_layer: root_layer.as_ref(),
            provided_layers: &reps,
            handlers: &[],
            fuel: input.fuel,
            host_mode: input.host_mode,
            program_args: &[],
            external_interrupt: Some(Arc::clone(&input.interrupt)),
            synthetic_codes: codes,
            sandbox: &input.sandbox,
        };
        let report = execute_session_step(heap, &input.program, execution, persistent, &spec, None);
        stdout.push_str(&report.stdout);
        match report.outcome {
            ProgramOutcome::Returned(closure) => handlers.push((closure, *kind)),
            other => return classify_bg_failure(heap, other),
        }
    }
    let provided_reps: Vec<Value> = provided_layers.iter().map(Value::representation).collect();
    let handler_reps: Vec<(Value, SessionHandlerKind)> = handlers
        .iter()
        .map(|(v, k)| (v.representation(), *k))
        .collect();
    let spec = SessionRunSpec {
        entry: &input.entry,
        await_task: true,
        root_layer: root_layer.as_ref(),
        provided_layers: &provided_reps,
        handlers: &handler_reps,
        fuel: input.fuel,
        host_mode: input.host_mode,
        program_args: &[],
        external_interrupt: Some(Arc::clone(&input.interrupt)),
        synthetic_codes: codes,
        sandbox: &input.sandbox,
    };
    let mut current_program = input.program.clone();
    let mut seen_gen = input.initial_generation;
    let mut suspended = match start_session_eval(
        heap,
        &current_program,
        execution,
        persistent,
        &spec,
        false,
        None,
        None,
    ) {
        Ok(state) => Some(state),
        Err(report) => {
            stdout.push_str(&report.stdout);
            return classify_bg_failure(heap, report.outcome);
        }
    };
    #[cfg(test)]
    let mut on_first_yield = input.on_first_yield.clone();
    loop {
        match step_session_eval(
            heap,
            &current_program,
            persistent,
            &mut suspended,
            BG_STEP_SLICE,
            None,
        ) {
            SessionStepStatus::Yielded { .. } => {
                #[cfg(test)]
                if let Some(ready) = on_first_yield.take() {
                    let _ = ready.send(());
                }
                if let Err(err) = sync_bg_swaps(
                    &input.live,
                    &mut seen_gen,
                    &mut current_program,
                    heap,
                    persistent,
                    suspended.as_deref_mut(),
                ) {
                    return JobStatus::Failed(err);
                }
            }
            SessionStepStatus::Finished(report) => {
                stdout.push_str(&report.stdout);
                return match report.outcome {
                    ProgramOutcome::Returned(value) => {
                        let rendered =
                            render_value(heap, &value).unwrap_or_else(|_| "<value>".to_owned());
                        let _ = heap.drop_value(value);
                        JobStatus::Done(rendered)
                    }
                    other => classify_bg_failure(heap, other),
                };
            }
        }
    }
}

fn sync_bg_swaps(
    live: &Arc<Mutex<BgLiveProgram>>,
    seen_gen: &mut u64,
    current_program: &mut Program,
    heap: &mut Heap,
    persistent: &mut SessionPersistentState,
    suspended: Option<&mut SuspendedSessionEval>,
) -> Result<(), String> {
    let update = {
        let Ok(guard) = live.lock() else {
            return Ok(());
        };
        if guard.generation <= *seen_gen {
            return Ok(());
        }
        let mut names = Vec::new();
        for (generation, batch) in &guard.swaps {
            if *generation > *seen_gen {
                names.extend(batch.iter().cloned());
            }
        }
        (guard.generation, guard.program.clone(), names)
    };
    *seen_gen = update.0;
    *current_program = update.1;
    for name in &update.2 {
        if let Some(old_val) = persistent.globals.remove(name) {
            heap.drop_value(old_val).map_err(|e| e.to_string())?;
        }
    }
    if let Some(state) = suspended {
        state
            .invalidate_globals(heap, &update.2)
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn classify_bg_failure(heap: &mut Heap, outcome: ProgramOutcome) -> JobStatus {
    match outcome {
        ProgramOutcome::Returned(v) => {
            let _ = heap.drop_value(v);
            JobStatus::Done("()".to_owned())
        }
        ProgramOutcome::Raised(v) => {
            let msg = render_value(heap, &v).unwrap_or_else(|_| "<error>".to_owned());
            let _ = heap.drop_value(v);
            JobStatus::Failed(msg)
        }
        ProgramOutcome::Failed(cause) => {
            let status = if is_interrupt_cause(heap, &cause) {
                JobStatus::Killed
            } else if let Some((effect, op)) = extract_unhandled_effect(heap, &cause) {
                JobStatus::Failed(format!("unhandled effect {effect}.{op}"))
            } else {
                JobStatus::Failed(describe_cause(heap, &cause))
            };
            let _ = heap.drop_cause(cause);
            status
        }
        ProgramOutcome::Fault(err) => JobStatus::Failed(err.to_string()),
    }
}
