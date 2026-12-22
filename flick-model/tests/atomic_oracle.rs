//! Golden history, failing-control, seeded replay, minimization, and litmus
//! oracle conformance tests (`#1292`).

use std::fs;
use std::path::Path;

use flick_model::atomic_oracle::scenarios::{ScenarioKind, replay_decisions, run_seeded_scenario};
use flick_model::atomic_oracle::{
    FailureKind, History, LitmusKind, LitmusVerdict, ORACLE_VERSION, OracleVerdict,
    check_linearizability, check_litmus_outcome, minimize_discrepant_history,
};

fn load_fixture(name: &str) -> History {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/atomic_oracle")
        .join(name);
    let raw = fs::read_to_string(&path).expect("fixture readable");
    serde_json::from_str(&raw).expect("valid history json")
}

#[test]
fn golden_valid_concurrent_history_linearizes_1292() {
    let history = load_fixture("golden_valid_concurrent.json");
    assert_eq!(history.oracle_version, ORACLE_VERSION);
    let verdict = check_linearizability(&history);
    assert_eq!(
        verdict,
        OracleVerdict::Linearizable {
            // writer_b (id 1, prev 0) MUST linearize before writer_a (id 0, prev 1)!
            witness: vec![1, 0, 2, 3, 4, 5, 6, 7, 8]
        }
    );
}

#[test]
fn failing_control_histories_are_rejected_and_minimizable_1292() {
    for (file, expected_kind) in [
        (
            "control_lost_rmw.json",
            FailureKind::LostRmwOrOrderViolation,
        ),
        ("control_torn_snapshot.json", FailureKind::TornSnapshot),
        ("control_stale_token.json", FailureKind::StaleTokenAccepted),
        (
            "control_premature_reclaim.json",
            FailureKind::PrematureRetirement,
        ),
    ] {
        let history = load_fixture(file);
        let verdict = check_linearizability(&history);
        assert!(
            matches!(verdict, OracleVerdict::NonLinearizable { kind, .. } if kind == expected_kind),
            "fixture `{file}` expected {expected_kind:?}, got {verdict:?}"
        );
        let minimized = minimize_discrepant_history(&history);
        assert!(
            minimized.events.len() <= history.events.len(),
            "minimizer must not grow history"
        );
        assert!(
            matches!(
                check_linearizability(&minimized),
                OracleVerdict::NonLinearizable { .. }
            ),
            "minimized `{file}` must preserve discrepancy"
        );
    }
}

#[test]
fn seeded_scenarios_force_aba_paused_reader_and_retry_and_replay_identically_1292() {
    for scenario in [
        ScenarioKind::TwoWriterFetchAdd,
        ScenarioKind::ForcedAba,
        ScenarioKind::PausedReaderChurn,
        ScenarioKind::CallbackRetryConflict,
    ] {
        for seed in [1_u64, 7, 42, 1292] {
            let history = run_seeded_scenario(seed, scenario);
            assert!(
                !history.schedule_decisions.is_empty(),
                "scenario {scenario:?} must record scheduling decisions"
            );
            assert!(
                matches!(
                    check_linearizability(&history),
                    OracleVerdict::Linearizable { .. }
                ),
                "seeded {scenario:?} (seed={seed}) must linearize"
            );
            let replayed = replay_decisions(seed, scenario, &history.schedule_decisions)
                .expect("decision replay succeeds");
            assert_eq!(
                history, replayed,
                "replayed {scenario:?} (seed={seed}) must match bit-for-bit"
            );
        }
    }
}

#[test]
fn litmus_oracle_validates_allowed_and_forbidden_ordering_outcomes_1292() {
    // Acquire/Release message passing: (1, 0) is strictly forbidden.
    assert_eq!(
        check_litmus_outcome(LitmusKind::MessagePassingAcqRel, (0, 0)),
        LitmusVerdict::AllowedStrong
    );
    assert_eq!(
        check_litmus_outcome(LitmusKind::MessagePassingAcqRel, (1, 42)),
        LitmusVerdict::AllowedStrong
    );
    assert_eq!(
        check_litmus_outcome(LitmusKind::MessagePassingAcqRel, (1, 0)),
        LitmusVerdict::Forbidden
    );

    // Store buffering under SeqCst forbids (0, 0).
    assert_eq!(
        check_litmus_outcome(LitmusKind::StoreBufferingSeqCst, (1, 0)),
        LitmusVerdict::AllowedStrong
    );
    assert_eq!(
        check_litmus_outcome(LitmusKind::StoreBufferingSeqCst, (0, 0)),
        LitmusVerdict::Forbidden
    );

    // Store buffering under Relaxed permits (0, 0) as weak behavior while also
    // accepting strong outcomes from SeqCst-strengthened backends.
    assert_eq!(
        check_litmus_outcome(LitmusKind::StoreBufferingRelaxed, (0, 0)),
        LitmusVerdict::AllowedWeak
    );
    assert_eq!(
        check_litmus_outcome(LitmusKind::StoreBufferingRelaxed, (1, 1)),
        LitmusVerdict::AllowedStrong
    );
}
