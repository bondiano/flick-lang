//! `--timings`: how long the phases of a command and its slowest modules
//! took, what the module cache reused and why it checked the others again,
//! and why the build cache missed, collected from the `tracing` events
//! the compiler and the commands emit. Without the flag nothing subscribes,
//! so each of those events costs a disabled callsite.

use std::fmt::Debug;
use std::io::{self, Write};
use std::mem;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use flick_core::project::CheckReport;
use serde::Serialize;
use tracing::field::{Field, Visit};
use tracing::subscriber::set_global_default;
use tracing::{Event, Subscriber, debug};
use tracing_subscriber::layer::{Context, Layer, SubscriberExt};
use tracing_subscriber::registry;

use crate::args::{DiagnosticsFormat, GlobalArguments};
use crate::child;
use written::Report;

#[cfg_attr(not(feature = "wasm-backends"), allow(dead_code))]
pub mod generation;
#[cfg(test)]
mod tests;
mod written;

use generation::Generation;

/// How the command that a report is of ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Status {
    Completed,
    /// It found an error, and the report has what it did until then.
    Failed,
    /// A signal ended it.
    Canceled,
}

impl Status {
    pub fn of(succeeded: bool) -> Self {
        if child::interrupted() {
            Self::Canceled
        } else if succeeded {
            Self::Completed
        } else {
            Self::Failed
        }
    }
}

/// What the events said since the last report.
#[derive(Default)]
struct Records {
    /// Each phase a command announced, with when it began.
    stages: Vec<(String, Instant)>,
    /// Work measured inside the stages, in microseconds.
    phases: Vec<(String, u64)>,
    /// Byte-count metrics collected inside stages.
    metrics: Vec<(String, u64)>,
    /// Numeric counters collected inside stages: `(label, value, take_max)`.
    counters: Vec<(String, u64, bool)>,
    specializations: Vec<(String, String, usize, usize)>,
    generations: Vec<Generation>,
    /// Modules checked, in microseconds.
    modules: Vec<(String, u64)>,
    /// What the module cache did with each module, sorted by name.
    reasons: Vec<(String, String)>,
    /// What each check of a project did, query by query.
    checks: Vec<CheckReport>,
    misses: Vec<String>,
    reruns: Vec<String>,
    /// Each cache entry or stored object refused as damaged, and why.
    rejected: Vec<String>,
    /// What the remote store refused or why it stopped being asked.
    remote: Vec<String>,
}

static ENABLED: AtomicBool = AtomicBool::new(false);

static RECORDS: Mutex<Records> = Mutex::new(Records {
    stages: Vec::new(),
    phases: Vec::new(),
    metrics: Vec::new(),
    counters: Vec::new(),
    specializations: Vec::new(),
    generations: Vec::new(),
    modules: Vec::new(),
    reasons: Vec::new(),
    checks: Vec::new(),
    misses: Vec::new(),
    reruns: Vec::new(),
    rejected: Vec::new(),
    remote: Vec::new(),
});

fn records() -> MutexGuard<'static, Records> {
    RECORDS.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Whether `--timings` collection is active for this process.
pub fn enabled() -> bool {
    ENABLED.load(Ordering::Relaxed)
}

/// Starts collecting: the events below are recorded from now on.
pub fn install() {
    ENABLED.store(true, Ordering::Relaxed);
    records()
        .stages
        .push(("Starting".to_owned(), Instant::now()));
    // a subscriber already set keeps its events: there is nothing to time
    let _ = set_global_default(registry().with(Collect));
}

/// Resets timing records for a bounded local compiler session request.
pub fn begin_session_request(collect: bool) {
    drop(collected());
    if collect {
        install();
    } else {
        ENABLED.store(false, Ordering::Relaxed);
    }
}

/// A phase of the command begins; it lasts until the next one or the report.
pub fn stage(label: &str) {
    debug!(stage = label);
}

/// Work inside a stage that took `elapsed`.
pub fn phase(label: &str, elapsed: Duration) {
    debug!(micros = micros(elapsed), "{label}");
}

/// Runs `work`, recorded as the phase `label` when `--timings` is on.
pub fn timed<T>(label: &str, work: impl FnOnce() -> T) -> T {
    let started = enabled().then(Instant::now);
    let result = work();
    if let Some(started) = started {
        phase(label, started.elapsed());
    }
    result
}

/// Per-definition counts from the specialization pass of a backend.
#[cfg(feature = "wasm-backends")]
pub fn specialization(name: String, key: String, hits: usize, builds: usize) {
    records().specializations.push((name, key, hits, builds));
}

/// One generation of a backend, with the time of its phases.
#[cfg(feature = "wasm-backends")]
pub fn generation(run: Generation) {
    records().generations.push(run);
}

/// What a check of a project did.
pub fn check(report: CheckReport) {
    records().checks.push(report);
}

/// Byte size metric recorded during a stage when `--timings` is enabled.
#[cfg_attr(not(feature = "wasm-backends"), allow(dead_code))]
pub fn bytes(label: &str, count: u64) {
    debug!(bytes = count, "{label}");
}

/// `duration` in whole microseconds, the unit of a timing event.
fn micros(duration: Duration) -> u64 {
    u64::try_from(duration.as_micros()).unwrap_or(u64::MAX)
}

struct Collect;

impl<S: Subscriber> Layer<S> for Collect {
    fn on_event(&self, event: &Event<'_>, _: Context<'_, S>) {
        let mut fields = Fields::default();
        event.record(&mut fields);
        let mut records = records();
        match fields {
            Fields {
                stage: Some(stage), ..
            } => records.stages.push((stage, Instant::now())),
            Fields {
                miss: Some(miss), ..
            } => records.misses.push(miss),
            Fields {
                rerun: Some(rerun), ..
            } => records.reruns.push(rerun),
            Fields {
                rejected: Some(rejected),
                ..
            } => records.rejected.push(rejected),
            Fields {
                remote: Some(remote),
                ..
            } => records.remote.push(remote),
            Fields {
                module: Some(module),
                reason: Some(reason),
                ..
            } => records.reasons.push((module, reason)),
            Fields {
                module: Some(module),
                micros: Some(micros),
                ..
            } => records.modules.push((module, micros)),
            Fields {
                message: Some(message),
                micros: Some(micros),
                ..
            } => records.phases.push((message, micros)),
            Fields {
                message: Some(message),
                bytes: Some(bytes),
                ..
            } => records.metrics.push((message, bytes)),
            Fields {
                counter: Some(counter),
                count: Some(count),
                ..
            } => records.counters.push((counter, count, false)),
            Fields {
                counter: Some(counter),
                max: Some(max),
                ..
            } => records.counters.push((counter, max, true)),
            Fields { .. } => {}
        }
    }
}

/// The fields of an event that say what was timed.
#[derive(Default)]
struct Fields {
    stage: Option<String>,
    miss: Option<String>,
    rerun: Option<String>,
    rejected: Option<String>,
    remote: Option<String>,
    module: Option<String>,
    reason: Option<String>,
    message: Option<String>,
    counter: Option<String>,
    micros: Option<u64>,
    bytes: Option<u64>,
    count: Option<u64>,
    max: Option<u64>,
}

impl Visit for Fields {
    fn record_u64(&mut self, field: &Field, value: u64) {
        match field.name() {
            "micros" => self.micros = Some(value),
            "bytes" => self.bytes = Some(value),
            "count" => self.count = Some(value),
            "max" => self.max = Some(value),
            _ => {}
        }
    }

    fn record_str(&mut self, field: &Field, value: &str) {
        self.record_debug(field, &format_args!("{value}"));
    }

    fn record_debug(&mut self, field: &Field, value: &dyn Debug) {
        let slot = match field.name() {
            "stage" => &mut self.stage,
            "miss" => &mut self.miss,
            "rerun" => &mut self.rerun,
            "rejected" => &mut self.rejected,
            "remote" => &mut self.remote,
            "module" => &mut self.module,
            "reason" => &mut self.reason,
            "message" => &mut self.message,
            "counter" => &mut self.counter,
            _ => return,
        };
        *slot = Some(format!("{value:?}"));
    }
}

/// What was collected since the last report, which starts anew.
fn collected() -> Records {
    mem::take(&mut *records())
}

/// Formats what was collected since the last report and clears the buffer.
pub fn take_formatted(global: &GlobalArguments, status: Status) -> Option<String> {
    if !global.timings {
        return None;
    }
    let collected = collected();
    // a watching command that reported its last run has nothing more to say
    if collected.stages.is_empty()
        && collected.modules.is_empty()
        && collected.reasons.is_empty()
        && collected.counters.is_empty()
    {
        return None;
    }
    let report = Report::of(collected, Instant::now(), status);
    let out = match global.diagnostics {
        DiagnosticsFormat::Human => report.human(),
        DiagnosticsFormat::Json => report.json(),
    };
    Some(out)
}

/// With `--timings`, writes what was collected since the last report on
/// stderr and starts anew: a watching command reports each of its runs,
/// and keeps the records of none.
pub fn report(global: &GlobalArguments, status: Status) {
    if let Some(out) = take_formatted(global, status) {
        // stderr closed: nothing useful left to do with the error
        let _ = io::stderr().lock().write_all(out.as_bytes());
    }
}

/// Forgets what was collected since the last report: what a watching
/// command started ran, and then waited for a change, which is no phase of
/// the run that follows.
pub fn discard() {
    drop(collected());
}
