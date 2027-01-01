use std::time::Duration;

use super::{PhaseTime, SpanLog, SpanReport, Spans};

fn ms(n: u64) -> Duration {
    Duration::from_millis(n)
}

fn log() -> SpanLog {
    let mut log = SpanLog::default();
    let names = ["outer", "inner"].map(str::to_owned).to_vec();
    log.begin(names, vec!["turns".into()], ms(1))
        .expect("names");
    log
}

fn phase(name: &str, spans: u64, own: u64, grown: u64) -> PhaseTime {
    PhaseTime {
        name: name.into(),
        spans,
        own: ms(own),
        grown,
    }
}

/// `outer` 2..32 with `inner` 5..15 and 15..22, one of them with an `outer` of
/// its own 17..20, and 8 ms after them.
#[test]
fn the_time_of_a_phase_inside_another_is_counted_once() {
    let mut log = log();
    log.enter(0, ms(2)).expect("outer");
    log.grew(10);
    log.enter(1, ms(5)).expect("inner");
    log.grew(100);
    log.leave(ms(15)).expect("open");
    log.enter(1, ms(15)).expect("inner");
    log.enter(0, ms(17)).expect("outer in inner");
    log.grew(1);
    log.leave(ms(20)).expect("open");
    log.leave(ms(22)).expect("open");
    log.count(0, 3).expect("named");
    log.count(0, 4).expect("named");
    log.leave(ms(32)).expect("open");
    let report = log.end(ms(40));
    // 30 ms from its start to its end, 17 of them in `inner`, and 3 in it again
    assert_eq!(
        report.phases,
        [
            phase("outer", 2, 30 - 17 + 3, 11),
            phase("inner", 2, 17 - 3, 100)
        ]
    );
    assert_eq!(report.rest, phase("", 0, 2 + 8, 0));
    assert_eq!(report.total(), ms(40));
    assert_eq!(report.counters, [("turns".to_owned(), 7)]);
}

#[test]
fn a_call_that_stops_inside_a_phase_still_adds_up() {
    let mut log = log();
    log.enter(1, ms(4)).expect("inner");
    let report = log.end(ms(9));
    assert_eq!(report.phases[1], phase("inner", 1, 5, 0));
    assert_eq!(report.total(), ms(9));
}

#[test]
fn a_clock_that_goes_back_takes_no_time_away() {
    let mut log = log();
    log.enter(0, ms(10)).expect("outer");
    log.leave(ms(8)).expect("open");
    let report = log.end(ms(12));
    assert_eq!(report.total(), ms(12));
}

#[test]
fn what_a_component_reports_is_checked() {
    assert!(log().begin(Vec::new(), Vec::new(), ms(1)).is_err());
    assert!(log().enter(2, ms(1)).is_err());
    assert!(log().leave(ms(1)).is_err());
    assert!(log().count(1, 1).is_err());
    let mut deep = log();
    for _ in 0..64 {
        deep.enter(0, ms(1)).expect("not too deep");
    }
    assert!(deep.enter(0, ms(1)).is_err());
    let long = vec!["x".repeat(65)];
    assert!(SpanLog::default().begin(long, Vec::new(), ms(0)).is_err());
    let many = vec![String::new(); 65];
    assert!(SpanLog::default().begin(many, Vec::new(), ms(0)).is_err());
    assert!(!().begin(&["outer"], &[]));
}

#[test]
fn two_calls_of_a_component_are_one_report_by_the_names_of_their_phases() {
    let mut both = SpanReport {
        phases: vec![phase("read", 1, 2, 8), phase("print", 1, 2, 8)],
        rest: phase("", 0, 1, 4),
        counters: vec![("turns".into(), 3)],
    };
    both.add(SpanReport {
        phases: vec![phase("print", 2, 5, 1), phase("map", 1, 5, 0)],
        rest: phase("", 0, 2, 0),
        counters: vec![("turns".into(), u64::MAX), ("stops".into(), 1)],
    });
    let sum = SpanReport {
        phases: vec![
            phase("read", 1, 2, 8),
            phase("print", 3, 7, 9),
            phase("map", 1, 5, 0),
        ],
        rest: phase("", 0, 3, 4),
        counters: vec![("turns".into(), u64::MAX), ("stops".into(), 1)],
    };
    assert_eq!(both, sum);
}
