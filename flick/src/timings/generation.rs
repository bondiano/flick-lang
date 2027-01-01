//! One generation of a backend in the report: how long its calls took and how
//! long they ran, and the phases and counters that the backend named.

use std::fmt::Write as _;
use std::time::Duration;

use flick_backend::spans::{PhaseTime, SpanReport};
use flick_backend::{CallTimings, StageTimings};
use serde_json::{Value, json};

use super::micros;

/// The measurements of one generation, all of one run.
#[derive(Debug, PartialEq)]
pub struct Generation {
    /// The digest of the request and when it was answered: runs with the same
    /// beginning had the same request.
    run: String,
    elapsed: Duration,
    cpu: Option<Duration>,
    calls: Vec<(&'static str, Duration, Option<Duration>)>,
    spans: Option<SpanReport>,
}

impl Generation {
    /// `request` is the key of what was generated, `at` the time since 1970.
    pub fn of(request: &str, at: Duration, stages: &StageTimings) -> Self {
        let calls = [
            ("check-target", &stages.check_target_call),
            ("generate", &stages.generate_first_call),
            ("replay", &stages.generate_replay_call),
        ];
        let call = |(name, call): (_, &Option<CallTimings>)| {
            call.as_ref().map(|call| (name, call.guest, call.cpu))
        };
        let first = stages.generate_first_call.as_ref();
        Self {
            run: format!("{}-{}", &request[..16], at.as_millis()),
            elapsed: stages.total,
            cpu: stages.guest_cpu(),
            calls: calls.into_iter().filter_map(call).collect(),
            spans: (first.and_then(|call| call.spans.clone()))
                .filter(|spans| !spans.phases.is_empty()),
        }
    }

    pub(super) fn human(&self) -> String {
        let millis = |time: Duration| time.as_secs_f64() * 1000.0;
        let mut out = format!("Generation {}: {:.1} ms", self.run, millis(self.elapsed));
        if let Some(cpu) = self.cpu {
            let (cpu, calls) = (millis(cpu), self.calls.len());
            let _ = write!(out, ", {cpu:.1} ms of a processor in {calls} calls");
        }
        out.push('\n');
        let Some(spans) = &self.spans else {
            return out;
        };
        for phase in phases(spans) {
            let (own, grown) = (millis(phase.own), phase.grown / 1024);
            let (name, spans) = (label(phase), phase.spans);
            let _ = writeln!(out, "{own:>10.1} ms {grown:>7} KiB {spans:>7} x  {name}");
        }
        for (name, count) in spans.counters.iter().filter(|(_, count)| *count > 0) {
            let _ = writeln!(out, "{count:>10}     {name}");
        }
        out
    }

    pub(super) fn json(&self) -> Value {
        let call = |(name, guest, cpu): &(&str, Duration, Option<Duration>)| json!({ "call": name, "micros": micros(*guest), "cpu-micros": cpu.map(micros) });
        let phase = |phase: &PhaseTime| {
            json!({
                "label": label(phase),
                "spans": phase.spans,
                "micros": micros(phase.own),
                "bytes": phase.grown,
            })
        };
        let (phases, counters) = self.spans.as_ref().map_or_else(Default::default, |spans| {
            let counter = |(name, count): &(String, u64)| json!({ "label": name, "count": count });
            let counters: Vec<_> = spans.counters.iter().map(counter).collect();
            (phases(spans).map(phase).collect::<Vec<_>>(), counters)
        });
        json!({
            "run": self.run,
            "micros": micros(self.elapsed),
            "cpu-micros": self.cpu.map(micros),
            "calls": self.calls.iter().map(call).collect::<Vec<_>>(),
            "phases": phases,
            "counters": counters,
        })
    }
}

/// The phases that began, and the time outside them.
fn phases(spans: &SpanReport) -> impl Iterator<Item = &PhaseTime> {
    let began = spans.phases.iter().filter(|phase| phase.spans > 0);
    began.chain([&spans.rest])
}

fn label(phase: &PhaseTime) -> &str {
    if phase.name.is_empty() {
        "outside the phases"
    } else {
        &phase.name
    }
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use flick_backend::spans::{PhaseTime, SpanReport};
    use flick_backend::{CallTimings, StageTimings};

    use super::Generation;

    fn ms(n: u64) -> Duration {
        Duration::from_millis(n)
    }

    /// Two calls of 100 ms at once, 90 ms of a processor each, in 110 ms.
    fn parallel(cpu: Option<Duration>) -> Generation {
        let phase = |name: &str, spans, own| PhaseTime {
            name: name.into(),
            spans,
            own,
            grown: 65_536,
        };
        let call = CallTimings {
            guest: ms(100),
            cpu: Some(ms(90)),
            ..CallTimings::default()
        };
        let stages = StageTimings {
            total: ms(110),
            generate_first_call: Some(CallTimings {
                spans: Some(SpanReport {
                    phases: vec![phase("print", 2, ms(70)), phase("map", 0, ms(0))],
                    rest: phase("", 0, ms(30)),
                    counters: vec![("calls inlined".into(), 4), ("evaluated".into(), 0)],
                }),
                ..call.clone()
            }),
            generate_replay_call: Some(CallTimings { cpu, ..call }),
            ..StageTimings::default()
        };
        Generation::of("0123456789abcdef0123", Duration::from_secs(7), &stages)
    }

    #[test]
    fn what_passed_and_what_the_threads_ran_are_two_numbers() {
        insta::assert_snapshot!(parallel(Some(ms(90))).human(), @r"
        Generation 0123456789abcdef-7000: 110.0 ms, 180.0 ms of a processor in 2 calls
              70.0 ms      64 KiB       2 x  print
              30.0 ms      64 KiB       0 x  outside the phases
                 4     calls inlined
        ");
        let report = parallel(Some(ms(90))).json();
        assert_eq!(report["micros"], 110_000);
        assert_eq!(report["cpu-micros"], 180_000);
        assert_eq!(report["calls"][1]["cpu-micros"], 90_000);
        assert_eq!(report["phases"][1]["label"], "outside the phases");
    }

    #[test]
    fn a_call_whose_clock_is_unknown_leaves_the_sum_unknown() {
        let report = parallel(None).json();
        assert!(report["cpu-micros"].is_null());
        assert!(!parallel(None).human().contains("processor"));
    }
}
