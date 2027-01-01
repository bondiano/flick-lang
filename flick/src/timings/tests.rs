use std::time::{Duration, Instant};

use flick_core::project::{CheckReport, InterfaceChange, QueryCount};

use super::{Records, Report, Status};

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
        checks: vec![CheckReport {
            queries: vec![
                QueryCount {
                    query: "source".to_owned(),
                    input: true,
                    ran: 3,
                    same: 1,
                    ..QueryCount::default()
                },
                QueryCount {
                    query: "module".to_owned(),
                    ran: 2,
                    confirmed: 1,
                    ..QueryCount::default()
                },
                QueryCount {
                    query: "exported".to_owned(),
                    ran: 1,
                    same: 1,
                    ..QueryCount::default()
                },
            ],
            interfaces: vec![InterfaceChange {
                module: "A".to_owned(),
                added: vec!["new".to_owned()],
                changed: vec!["x".to_owned()],
                types: true,
                ..InterfaceChange::default()
            }],
            ..CheckReport::default()
        }],
        ..Records::default()
    };
    let report = Report::of(records, at(7), Status::Failed);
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
Inputs: 2 new or changed of 3
Queries: 3 ran, 1 of them gave the answer of before; 1 confirmed, 0 returned to an earlier answer; 0 values loaded
  interface of A: +new ~x types
Build cache missed: `config` differs
The tests ran: `[test] inputs` declares none
Rejected as damaged: build-artifacts-cbor-v1 a.entry: shorter than its checksum
Remote store: unreachable: timed out; asked nothing more
"
    );
    let json: serde_json::Value = serde_json::from_str(&report.json()).expect("one object");
    assert_eq!(json["type"], "timings");
    assert_eq!(json["status"], "failed");
    assert_eq!(json["checks"][0]["queries"][1]["confirmed"], 1);
    assert_eq!(json["checks"][0]["interfaces"][0]["added"][0], "new");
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
        counters: vec![
            ("solver.steps".to_owned(), 12, false),
            ("solver.steps".to_owned(), 8, false),
            ("solver.max_depth".to_owned(), 4, true),
            ("solver.max_depth".to_owned(), 9, true),
            ("solver.max_depth".to_owned(), 6, true),
        ],
        ..Records::default()
    };
    let report = Report::of(records, began + Duration::from_millis(1), Status::Completed);
    assert_eq!(
        report.counters,
        vec![
            ("solver.max_depth".to_owned(), 9),
            ("solver.steps".to_owned(), 20),
        ]
    );
    assert!(
        report
            .human()
            .contains("Counters\n         9     solver.max_depth\n        20     solver.steps\n")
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
