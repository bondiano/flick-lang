//! The report of `--timings`, for a person and as JSON.

use std::collections::BTreeMap;
use std::fmt::Write;
use std::time::{Duration, Instant};

use flick_core::diagnostics::render::SCHEMA_VERSION;
use flick_core::project::{CheckReport, InterfaceChange, QueryCount};
use serde_json::json;

use super::generation::Generation;
use super::{Records, Status, micros};

/// How many of the slowest modules a person reads.
const SLOWEST: usize = 10;

/// How many of the modules checked again, and of the changed interfaces, a
/// person reads about.
const EXPLAINED: usize = 20;

/// What a command took, each time in microseconds.
#[derive(Debug, PartialEq)]
pub(super) struct Report {
    status: Status,
    pub(super) stages: Vec<(String, u64)>,
    phases: Vec<(String, u64)>,
    metrics: Vec<(String, u64)>,
    pub(super) counters: Vec<(String, u64)>,
    specializations: Vec<(String, String, usize, usize)>,
    generations: Vec<Generation>,
    /// The slowest first.
    modules: Vec<(String, u64)>,
    reasons: Vec<(String, String)>,
    checks: Vec<CheckReport>,
    misses: Vec<String>,
    reruns: Vec<String>,
    rejected: Vec<String>,
    remote: Vec<String>,
}

impl Report {
    /// The records of a command that ended at `end`.
    pub(super) fn of(records: Records, end: Instant, status: Status) -> Self {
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
            status,
            stages,
            phases: records.phases,
            metrics: records.metrics,
            counters: aggregated.into_iter().collect(),
            specializations: records.specializations,
            generations: records.generations,
            modules,
            reasons: records.reasons,
            checks: records.checks,
            misses: records.misses,
            reruns: records.reruns,
            rejected: records.rejected,
            remote: records.remote,
        }
    }

    pub(super) fn human(&self) -> String {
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
        for generation in &self.generations {
            out.push_str(&generation.human());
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
        self.checks
            .iter()
            .for_each(|check| queries(&mut out, check));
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
    pub(super) fn json(&self) -> String {
        let timed = |key: &'static str, list: &[(String, u64)]| -> Vec<serde_json::Value> {
            (list.iter())
                .map(|(name, micros)| json!({ key: name, "micros": micros }))
                .collect()
        };
        let event = json!({
            "schema-version": SCHEMA_VERSION,
            "type": "timings",
            "status": self.status,
            "stages": timed("label", &self.stages),
            "phases": timed("label", &self.phases),
            "metrics": (self.metrics.iter())
                .map(|(label, bytes)| json!({ "label": label, "bytes": bytes }))
                .collect::<Vec<_>>(),
            "counters": (self.counters.iter())
                .map(|(label, count)| json!({ "label": label, "count": count }))
                .collect::<Vec<_>>(),
            "specializations": self.specializations.iter().map(|(def,key,hits,builds)| json!({"definition":def,"request":key,"reused":hits,"built":builds})).collect::<Vec<_>>(),
            "generations": self.generations.iter().map(Generation::json).collect::<Vec<_>>(),
            "modules": timed("module", &self.modules),
            "module-cache": (self.reasons.iter())
                .map(|(module, reason)| json!({ "module": module, "reason": reason }))
                .collect::<Vec<_>>(),
            "checks": self.checks,
            "cache-misses": self.misses,
            "test-runs": self.reruns,
            "rejected": self.rejected,
            "remote-store": self.remote,
        });
        format!("{event}\n")
    }
}

/// How much of a check stood, and which interfaces it found changed.
fn queries(out: &mut String, check: &CheckReport) {
    let sum = |input: bool, of: fn(&QueryCount) -> u64| -> u64 {
        let queries = check.queries.iter().filter(|q| q.input == input);
        queries.map(of).sum()
    };
    let _ = writeln!(
        out,
        "Inputs: {} new or changed of {}",
        sum(true, |q| q.ran - q.same),
        sum(true, |q| q.ran)
    );
    let _ = writeln!(
        out,
        "Queries: {} ran, {} of them gave the answer of before; {} confirmed, {} returned to an \
         earlier answer; {} values loaded",
        sum(false, |q| q.ran),
        sum(false, |q| q.same),
        sum(false, |q| q.confirmed),
        sum(false, |q| q.returned),
        sum(false, |q| q.loaded)
    );
    for change in check.interfaces.iter().take(EXPLAINED) {
        let InterfaceChange {
            module,
            added,
            changed,
            removed,
            types,
        } = change;
        let names = [('+', added), ('~', changed), ('-', removed)];
        let mut names: Vec<String> = (names.iter())
            .flat_map(|(mark, names)| names.iter().map(move |name| format!("{mark}{name}")))
            .collect();
        if *types {
            names.push("types".to_owned());
        }
        let _ = writeln!(out, "  interface of {module}: {}", names.join(" "));
    }
    if check.interfaces.len() > EXPLAINED {
        let _ = writeln!(out, "  and {} more", check.interfaces.len() - EXPLAINED);
    }
}
