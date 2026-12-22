//! Seeded deterministic schedule generator and replayer for controlled atomic
//! histories (`#1292`): forced ABA, paused reader across churn, callback retry
//! conflict, and concurrent two-writer `fetch_add`.

use std::collections::BTreeMap;

use super::{
    AtomicHistoryOp, EvidenceCategory, History, HistoryEvent, MemoryOrderTag, ModifyMode,
    ORACLE_VERSION, ScheduleDecision,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScenarioKind {
    TwoWriterFetchAdd,
    ForcedAba,
    PausedReaderChurn,
    CallbackRetryConflict,
}

struct XorShift64(u64);

impl XorShift64 {
    const fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9E37_79B9_7F4A_7C15
        } else {
            seed
        })
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
}

/// Runs a controlled scenario under deterministic PRNG `seed`, recording every
/// scheduling decision so [`replay_decisions`] can reproduce the exact history.
#[must_use]
pub fn run_seeded_scenario(seed: u64, scenario: ScenarioKind) -> History {
    let mut rng = XorShift64::new(seed);
    let decisions = match scenario {
        ScenarioKind::TwoWriterFetchAdd => schedule_fetch_add(&mut rng),
        ScenarioKind::ForcedAba => schedule_forced_aba(),
        ScenarioKind::PausedReaderChurn => schedule_paused_reader(&mut rng),
        ScenarioKind::CallbackRetryConflict => schedule_callback_retry(),
    };
    let mut history = replay_decisions(seed, scenario, &decisions).expect("valid seeded schedule");
    history.seed = seed;
    history
}

fn schedule_fetch_add(rng: &mut XorShift64) -> Vec<ScheduleDecision> {
    let mut left = 4_usize;
    let mut right = 4_usize;
    let mut out = Vec::new();
    let mut step = 0;
    while left > 0 || right > 0 {
        let pick_left = if left == 0 {
            false
        } else if right == 0 {
            true
        } else {
            (rng.next_u64() & 1) == 0
        };
        let actor = if pick_left {
            left -= 1;
            "writer_a"
        } else {
            right -= 1;
            "writer_b"
        };
        out.push(ScheduleDecision {
            step,
            actor: actor.into(),
            action: "fetch_add".into(),
        });
        step += 1;
    }
    out
}

fn schedule_forced_aba() -> Vec<ScheduleDecision> {
    [
        ("reader", "load_t0"),
        ("writer", "store_b"),
        ("writer", "store_a"),
        ("reader", "stale_cas_t0"),
        ("reader", "fresh_cas_t2"),
    ]
    .into_iter()
    .enumerate()
    .map(|(step, (actor, action))| ScheduleDecision {
        step,
        actor: actor.into(),
        action: action.into(),
    })
    .collect()
}

fn schedule_paused_reader(rng: &mut XorShift64) -> Vec<ScheduleDecision> {
    let churn = 4 + (rng.next_u64() % 4) as usize;
    let mut out = vec![ScheduleDecision {
        step: 0,
        actor: "paused_reader".into(),
        action: "load_v0".into(),
    }];
    for i in 0..churn {
        out.push(ScheduleDecision {
            step: i + 1,
            actor: "writer".into(),
            action: format!("publish_{}", i + 1),
        });
    }
    out.push(ScheduleDecision {
        step: churn + 1,
        actor: "paused_reader".into(),
        action: "use_v0".into(),
    });
    out
}

fn schedule_callback_retry() -> Vec<ScheduleDecision> {
    [
        ("writer", "publish_10"),
        ("try_modify", "conflict_once"),
        ("modify_retry", "attempt1_conflict"),
        ("modify_retry", "attempt2_commit"),
    ]
    .into_iter()
    .enumerate()
    .map(|(step, (actor, action))| ScheduleDecision {
        step,
        actor: actor.into(),
        action: action.into(),
    })
    .collect()
}

/// Replays recorded [`ScheduleDecision`]s deterministically to reconstruct the
/// exact [`History`].
pub fn replay_decisions(
    seed: u64,
    scenario: ScenarioKind,
    decisions: &[ScheduleDecision],
) -> Result<History, String> {
    match scenario {
        ScenarioKind::TwoWriterFetchAdd => replay_fetch_add(seed, decisions),
        ScenarioKind::ForcedAba => Ok(replay_forced_aba(seed, decisions)),
        ScenarioKind::PausedReaderChurn => replay_paused_reader(seed, decisions),
        ScenarioKind::CallbackRetryConflict => Ok(replay_callback_retry(seed, decisions)),
    }
}

fn replay_fetch_add(seed: u64, decisions: &[ScheduleDecision]) -> Result<History, String> {
    let mut initial_scalars = BTreeMap::new();
    initial_scalars.insert("hits".into(), 0);
    let mut val = 0_i64;
    let mut events = Vec::new();
    for (i, d) in decisions.iter().enumerate() {
        if d.action != "fetch_add" {
            return Err(format!("unexpected action `{}`", d.action));
        }
        let prev = val;
        val += 1;
        // Overlapping intervals let concurrent writers linearize in scheduler order.
        events.push(HistoryEvent {
            id: i,
            actor: d.actor.clone(),
            invoke_seq: (i as u64).saturating_sub(1),
            return_seq: i as u64 + 1,
            op: AtomicHistoryOp::ScalarFetchAdd {
                field: "hits".into(),
                order: MemoryOrderTag::SeqCst,
                delta: 1,
                previous: prev,
            },
        });
    }
    events.push(HistoryEvent {
        id: decisions.len(),
        actor: "main".into(),
        invoke_seq: decisions.len() as u64 + 2,
        return_seq: decisions.len() as u64 + 3,
        op: AtomicHistoryOp::ScalarLoad {
            field: "hits".into(),
            order: MemoryOrderTag::SeqCst,
            observed: val,
        },
    });
    Ok(History {
        oracle_version: ORACLE_VERSION.into(),
        seed,
        profile: "reference-model".into(),
        category: EvidenceCategory::ControlledSchedule,
        require_coherent_pairs: false,
        initial_scalars,
        initial_snapshots: BTreeMap::new(),
        events,
        schedule_decisions: decisions.to_vec(),
    })
}

fn replay_forced_aba(seed: u64, decisions: &[ScheduleDecision]) -> History {
    let mut initial_snapshots = BTreeMap::new();
    initial_snapshots.insert("cfg".into(), (1, 1));
    let events = vec![
        HistoryEvent {
            id: 0,
            actor: "reader".into(),
            invoke_seq: 0,
            return_seq: 1,
            op: AtomicHistoryOp::SnapshotLoad {
                cell: "cfg".into(),
                observed_version: 0,
                observed_pair: (1, 1),
            },
        },
        HistoryEvent {
            id: 1,
            actor: "writer".into(),
            invoke_seq: 2,
            return_seq: 3,
            op: AtomicHistoryOp::SnapshotStore {
                cell: "cfg".into(),
                value: (2, 2),
                published_version: 1,
            },
        },
        HistoryEvent {
            id: 2,
            actor: "writer".into(),
            invoke_seq: 4,
            return_seq: 5,
            op: AtomicHistoryOp::SnapshotStore {
                cell: "cfg".into(),
                value: (1, 1),
                published_version: 2,
            },
        },
        HistoryEvent {
            id: 3,
            actor: "reader".into(),
            invoke_seq: 6,
            return_seq: 7,
            op: AtomicHistoryOp::SnapshotCas {
                cell: "cfg".into(),
                expected_version: 0,
                desired: (3, 3),
                committed: false,
                result_version: 2,
                result_pair: (1, 1),
            },
        },
        HistoryEvent {
            id: 4,
            actor: "reader".into(),
            invoke_seq: 8,
            return_seq: 9,
            op: AtomicHistoryOp::SnapshotCas {
                cell: "cfg".into(),
                expected_version: 2,
                desired: (3, 3),
                committed: true,
                result_version: 3,
                result_pair: (3, 3),
            },
        },
    ];
    History {
        oracle_version: ORACLE_VERSION.into(),
        seed,
        profile: "reference-model".into(),
        category: EvidenceCategory::ControlledSchedule,
        require_coherent_pairs: true,
        initial_scalars: BTreeMap::new(),
        initial_snapshots,
        events,
        schedule_decisions: decisions.to_vec(),
    }
}

fn replay_paused_reader(seed: u64, decisions: &[ScheduleDecision]) -> Result<History, String> {
    let mut initial_snapshots = BTreeMap::new();
    initial_snapshots.insert("doc".into(), (0, 0));
    let mut events = Vec::new();
    let mut ver = 0_u64;
    let mut seq = 0_u64;
    for (idx, d) in decisions.iter().enumerate() {
        let op = if d.action == "load_v0" {
            AtomicHistoryOp::SnapshotLoad {
                cell: "doc".into(),
                observed_version: 0,
                observed_pair: (0, 0),
            }
        } else if d.action == "use_v0" {
            AtomicHistoryOp::SnapshotReaderUse {
                cell: "doc".into(),
                token_version: 0,
                observed_pair: (0, 0),
                retired_already: false,
            }
        } else if d.action.starts_with("publish_") {
            ver += 1;
            let n = i64::try_from(ver).unwrap_or(i64::MAX);
            AtomicHistoryOp::SnapshotStore {
                cell: "doc".into(),
                value: (n, n),
                published_version: ver,
            }
        } else {
            return Err(format!("unexpected paused-reader action `{}`", d.action));
        };
        events.push(HistoryEvent {
            id: idx,
            actor: d.actor.clone(),
            invoke_seq: seq,
            return_seq: seq + 1,
            op,
        });
        seq += 2;
    }
    Ok(History {
        oracle_version: ORACLE_VERSION.into(),
        seed,
        profile: "reference-model".into(),
        category: EvidenceCategory::ControlledSchedule,
        require_coherent_pairs: true,
        initial_scalars: BTreeMap::new(),
        initial_snapshots,
        events,
        schedule_decisions: decisions.to_vec(),
    })
}

fn replay_callback_retry(seed: u64, decisions: &[ScheduleDecision]) -> History {
    let mut initial_snapshots = BTreeMap::new();
    initial_snapshots.insert("counter".into(), (0, 0));
    let events = vec![
        HistoryEvent {
            id: 0,
            actor: "writer".into(),
            invoke_seq: 0,
            return_seq: 1,
            op: AtomicHistoryOp::SnapshotStore {
                cell: "counter".into(),
                value: (10, 10),
                published_version: 1,
            },
        },
        HistoryEvent {
            id: 1,
            actor: "try_modify".into(),
            invoke_seq: 2,
            return_seq: 3,
            op: AtomicHistoryOp::SnapshotModifyAttempt {
                cell: "counter".into(),
                mode: ModifyMode::OneShot,
                attempt: 1,
                read_version: 0,
                desired: (1, 1),
                committed: false,
                result_version: 1,
            },
        },
        HistoryEvent {
            id: 2,
            actor: "modify_retry".into(),
            invoke_seq: 4,
            return_seq: 5,
            op: AtomicHistoryOp::SnapshotModifyAttempt {
                cell: "counter".into(),
                mode: ModifyMode::Retry,
                attempt: 1,
                read_version: 0,
                desired: (1, 1),
                committed: false,
                result_version: 1,
            },
        },
        HistoryEvent {
            id: 3,
            actor: "modify_retry".into(),
            invoke_seq: 6,
            return_seq: 7,
            op: AtomicHistoryOp::SnapshotModifyAttempt {
                cell: "counter".into(),
                mode: ModifyMode::Retry,
                attempt: 2,
                read_version: 1,
                desired: (11, 11),
                committed: true,
                result_version: 2,
            },
        },
    ];
    History {
        oracle_version: ORACLE_VERSION.into(),
        seed,
        profile: "reference-model".into(),
        category: EvidenceCategory::ControlledSchedule,
        require_coherent_pairs: true,
        initial_scalars: BTreeMap::new(),
        initial_snapshots,
        events,
        schedule_decisions: decisions.to_vec(),
    }
}
