//! `--timings`: how long the phases of a command and its slowest modules
//! took, what the module cache reused and why it checked the others again,
//! and why the build cache missed, collected from the `tracing` events
//! the compiler and the commands emit. Without the flag nothing subscribes,
//! so each of those events costs a disabled callsite.

use std::collections::BTreeMap;
use std::fmt::{Debug, Write as _};
use std::io::{self, Write as _};
use std::mem;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use flick_core::diagnostics::render::SCHEMA_VERSION;
use serde_json::json;
use tracing::field::{Field, Visit};
use tracing::subscriber::set_global_default;
use tracing::{Event, Subscriber, debug};
use tracing_subscriber::layer::{Context, Layer, SubscriberExt};
use tracing_subscriber::registry;

use crate::args::{DiagnosticsFormat, GlobalArguments};

/// How many of the slowest modules a person reads.
const SLOWEST: usize = 10;

/// How many of the modules checked again a person reads the reasons of.
const EXPLAINED: usize = 20;

/// What the events said since the last report.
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
    /// Modules checked, in microseconds.
    modules: Vec<(String, u64)>,
    /// What the module cache did with each module, sorted by name.
    reasons: Vec<(String, String)>,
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
    modules: Vec::new(),
    reasons: Vec::new(),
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

/// Per-definition counts from the selected Go specialization pass.
#[cfg(feature = "wasm-backends")]
pub fn specialization(name: String, key: String, hits: usize, builds: usize) {
    records().specializations.push((name, key, hits, builds));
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

/// What a command took, each time in microseconds.
#[derive(Debug, PartialEq)]
struct Report {
    stages: Vec<(String, u64)>,
    phases: Vec<(String, u64)>,
    metrics: Vec<(String, u64)>,
    counters: Vec<(String, u64)>,
    specializations: Vec<(String, String, usize, usize)>,
    /// The slowest first.
    modules: Vec<(String, u64)>,
    reasons: Vec<(String, String)>,
    misses: Vec<String>,
    reruns: Vec<String>,
    rejected: Vec<String>,
    remote: Vec<String>,
}

impl Report {
    /// The records of a command that ended at `end`.
    fn of(records: Records, end: Instant) -> Self {
        let ends = (records.stages.iter().skip(1))
            .map(|(_, began)| *began)
            .chain([end]);
        let stages = (records.stages.iter().zip(ends))
            .map(|((label, began), end)| {
                (label.clone(), micros(end.saturating_duration_since(*began)))
            })
            .collect();
        let mut modules = records.modules;
        modules.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let mut aggregated: BTreeMap<String, u64> = BTreeMap::new();
        for (label, value, take_max) in records.counters {
            aggregated
                .entry(label)
                .and_modify(|existing| {
                    *existing = if take_max {
                        (*existing).max(value)
                    } else {
                        existing.saturating_add(value)
                    };
                })
                .or_insert(value);
        }
        Self {
            stages,
            phases: records.phases,
            metrics: records.metrics,
            counters: aggregated.into_iter().collect(),
            specializations: records.specializations,
            modules,
            reasons: records.reasons,
            misses: records.misses,
            reruns: records.reruns,
            rejected: records.rejected,
            remote: records.remote,
        }
    }

    fn human(&self) -> String {
        let mut out = String::from("Timings\n");
        let line = |out: &mut String, (label, micros): &(String, u64)| {
            let millis = Duration::from_micros(*micros).as_secs_f64() * 1000.0;
            let _ = writeln!(out, "{millis:>10.1} ms  {label}");
        };
        self.stages.iter().for_each(|stage| line(&mut out, stage));
        if !self.phases.is_empty() {
            out.push_str("Within them\n");
            self.phases.iter().for_each(|phase| line(&mut out, phase));
        }
        if !self.metrics.is_empty() {
            out.push_str("Sizes\n");
            for (label, bytes) in &self.metrics {
                let _ = writeln!(out, "{bytes:>10} B   {label}");
            }
        }
        if !self.counters.is_empty() {
            out.push_str("Counters\n");
            for (label, count) in &self.counters {
                let _ = writeln!(out, "{count:>10}     {label}");
            }
        }
        if !self.modules.is_empty() {
            let _ = writeln!(out, "Slowest of {} modules checked", self.modules.len());
            (self.modules.iter().take(SLOWEST)).for_each(|module| line(&mut out, module));
        }
        if !self.reasons.is_empty() {
            let kept = |reason: &str| self.reasons.iter().filter(|(_, r)| r == reason).count();
            let (reused, restored) = (kept("reused"), kept("taken from the store"));
            let checked = self.reasons.len() - reused - restored;
            let _ = writeln!(
                out,
                "Module cache: {reused} reused, {restored} taken from the store, {checked} checked"
            );
            let explained =
                (self.reasons.iter()).filter(|(_, r)| r != "reused" && r != "taken from the store");
            for (module, reason) in explained.take(EXPLAINED) {
                let _ = writeln!(out, "  {module}: {reason}");
            }
            if checked > EXPLAINED {
                let _ = writeln!(out, "  and {} more", checked - EXPLAINED);
            }
        }
        for (def, key, hits, builds) in &self.specializations {
            let _ = writeln!(
                out,
                "Go specialization {def}: {hits} reused, {builds} built [{key}]"
            );
        }
        for miss in &self.misses {
            let _ = writeln!(out, "Build cache missed: {miss}");
        }
        for rerun in &self.reruns {
            let _ = writeln!(out, "The tests ran: {rerun}");
        }
        for rejected in &self.rejected {
            let _ = writeln!(out, "Rejected as damaged: {rejected}");
        }
        for remote in &self.remote {
            let _ = writeln!(out, "Remote store: {remote}");
        }
        out
    }

    /// One event of the `--diagnostics json` stream.
    fn json(&self) -> String {
        let timed = |key: &'static str, list: &[(String, u64)]| -> Vec<serde_json::Value> {
            (list.iter())
                .map(|(name, micros)| json!({ key: name, "micros": micros }))
                .collect()
        };
        let event = json!({
            "schema-version": SCHEMA_VERSION,
            "type": "timings",
            "stages": timed("label", &self.stages),
            "phases": timed("label", &self.phases),
            "metrics": (self.metrics.iter())
                .map(|(label, bytes)| json!({ "label": label, "bytes": bytes }))
                .collect::<Vec<_>>(),
            "counters": (self.counters.iter())
                .map(|(label, count)| json!({ "label": label, "count": count }))
                .collect::<Vec<_>>(),
            "specializations": self.specializations.iter().map(|(def,key,hits,builds)| json!({"definition":def,"request":key,"reused":hits,"built":builds})).collect::<Vec<_>>(),
            "modules": timed("module", &self.modules),
            "module-cache": (self.reasons.iter())
                .map(|(module, reason)| json!({ "module": module, "reason": reason }))
                .collect::<Vec<_>>(),
            "cache-misses": self.misses,
            "test-runs": self.reruns,
            "rejected": self.rejected,
            "remote-store": self.remote,
        });
        format!("{event}\n")
    }
}

/// What was collected since the last report, which starts anew.
fn collected() -> Records {
    let empty = Records {
        stages: Vec::new(),
        phases: Vec::new(),
        metrics: Vec::new(),
        counters: Vec::new(),
        specializations: Vec::new(),
        modules: Vec::new(),
        reasons: Vec::new(),
        misses: Vec::new(),
        reruns: Vec::new(),
        rejected: Vec::new(),
        remote: Vec::new(),
    };
    mem::replace(&mut *records(), empty)
}

/// Formats what was collected since the last report and clears the buffer.
pub fn take_formatted(global: &GlobalArguments) -> Option<String> {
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
    let report = Report::of(collected, Instant::now());
    let out = match global.diagnostics {
        DiagnosticsFormat::Human => report.human(),
        DiagnosticsFormat::Json => report.json(),
    };
    Some(out)
}

/// With `--timings`, writes what was collected since the last report on
/// stderr and starts anew: a watching command reports each of its runs,
/// and keeps the records of none.
pub fn report(global: &GlobalArguments) {
    if let Some(out) = take_formatted(global) {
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

#[cfg(test)]
mod tests {
    use std::time::{Duration, Instant};

    use super::{Records, Report};

    #[test]
    fn a_stage_lasts_until_the_next_and_the_slowest_module_leads() {
        let began = Instant::now();
        let at = |millis| began + Duration::from_millis(millis);
        let records = Records {
            stages: vec![
                ("Starting".to_owned(), at(0)),
                ("Checking".to_owned(), at(2)),
            ],
            phases: vec![("built-in modules checked".to_owned(), 1500)],
            metrics: Vec::new(),
            counters: Vec::new(),
            specializations: Vec::new(),
            modules: vec![("A".to_owned(), 10), ("B".to_owned(), 4000)],
            reasons: vec![
                ("A".to_owned(), "source".to_owned()),
                ("B".to_owned(), "reused".to_owned()),
                ("C".to_owned(), "import A ← source".to_owned()),
            ],
            misses: vec!["`config` differs".to_owned()],
            reruns: vec!["`[test] inputs` declares none".to_owned()],
            rejected: vec!["build-artifacts-cbor-v1 a.entry: shorter than its checksum".to_owned()],
            remote: vec!["unreachable: timed out; asked nothing more".to_owned()],
        };
        let report = Report::of(records, at(7));
        assert_eq!(
            report.stages,
            [("Starting".to_owned(), 2000), ("Checking".to_owned(), 5000)]
        );
        assert_eq!(
            report.human(),
            "Timings
       2.0 ms  Starting
       5.0 ms  Checking
Within them
       1.5 ms  built-in modules checked
Slowest of 2 modules checked
       4.0 ms  B
       0.0 ms  A
Module cache: 1 reused, 0 taken from the store, 2 checked
  A: source
  C: import A ← source
Build cache missed: `config` differs
The tests ran: `[test] inputs` declares none
Rejected as damaged: build-artifacts-cbor-v1 a.entry: shorter than its checksum
Remote store: unreachable: timed out; asked nothing more
"
        );
        let json: serde_json::Value = serde_json::from_str(&report.json()).expect("one object");
        assert_eq!(json["type"], "timings");
        assert_eq!(json["modules"][0]["module"], "B");
        assert_eq!(json["stages"][1]["micros"], 5000);
        assert_eq!(json["module-cache"][1]["module"], "B");
        assert_eq!(json["module-cache"][1]["reason"], "reused");
    }

    #[test]
    fn counters_aggregate_sums_and_maximums_deterministically() {
        let began = Instant::now();
        let records = Records {
            stages: vec![("Checking".to_owned(), began)],
            phases: Vec::new(),
            metrics: Vec::new(),
            counters: vec![
                ("solver.steps".to_owned(), 12, false),
                ("solver.steps".to_owned(), 8, false),
                ("solver.max_depth".to_owned(), 4, true),
                ("solver.max_depth".to_owned(), 9, true),
                ("solver.max_depth".to_owned(), 6, true),
            ],
            specializations: Vec::new(),
            modules: Vec::new(),
            reasons: Vec::new(),
            misses: Vec::new(),
            reruns: Vec::new(),
            rejected: Vec::new(),
            remote: Vec::new(),
        };
        let report = Report::of(records, began + Duration::from_millis(1));
        assert_eq!(
            report.counters,
            vec![
                ("solver.max_depth".to_owned(), 9),
                ("solver.steps".to_owned(), 20),
            ]
        );
        assert!(
            report.human().contains(
                "Counters\n         9     solver.max_depth\n        20     solver.steps\n"
            )
        );
        let json: serde_json::Value = serde_json::from_str(&report.json()).expect("one object");
        assert_eq!(
            json["counters"],
            serde_json::json!([
                { "label": "solver.max_depth", "count": 9 },
                { "label": "solver.steps", "count": 20 }
            ])
        );
    }
}
