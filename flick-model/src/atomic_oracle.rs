//! Versioned sequential reference oracle and replay engine for atomic scalar
//! and `AtomicRef` snapshot histories (`#1292`).
//!
//! Judges actual concurrent traces against their linearization, real-time
//! precedence, versioned-token, reclamation, and memory-ordering obligations.
//! Model checking, controlled schedules, litmus evidence, and stress runs are
//! separately attributed via [`EvidenceCategory`].

pub mod scenarios;

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

/// Semantic version of the oracle schema and judgment rules.
pub const ORACLE_VERSION: &str = "0.1.0";

/// Distinct evidence class so model checking, controlled schedules, litmus
/// outcomes, and stress loops are never conflated.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EvidenceCategory {
    ModelChecking,
    ControlledSchedule,
    Litmus,
    Stress,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MemoryOrderTag {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ModifyMode {
    OneShot,
    Retry,
}

/// One atomic operation invocation/return pair recorded in a history.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum AtomicHistoryOp {
    ScalarLoad {
        field: String,
        order: MemoryOrderTag,
        observed: i64,
    },
    ScalarStore {
        field: String,
        order: MemoryOrderTag,
        value: i64,
    },
    ScalarSwap {
        field: String,
        order: MemoryOrderTag,
        value: i64,
        previous: i64,
    },
    ScalarFetchAdd {
        field: String,
        order: MemoryOrderTag,
        delta: i64,
        previous: i64,
    },
    ScalarCompareExchange {
        field: String,
        success_order: MemoryOrderTag,
        failure_order: MemoryOrderTag,
        expected: i64,
        desired: i64,
        committed: bool,
        observed: i64,
    },
    SnapshotLoad {
        cell: String,
        observed_version: u64,
        observed_pair: (i64, i64),
    },
    SnapshotStore {
        cell: String,
        value: (i64, i64),
        published_version: u64,
    },
    SnapshotCas {
        cell: String,
        expected_version: u64,
        desired: (i64, i64),
        committed: bool,
        result_version: u64,
        result_pair: (i64, i64),
    },
    SnapshotReaderUse {
        cell: String,
        token_version: u64,
        observed_pair: (i64, i64),
        retired_already: bool,
    },
    SnapshotModifyAttempt {
        cell: String,
        mode: ModifyMode,
        attempt: u32,
        read_version: u64,
        desired: (i64, i64),
        committed: bool,
        result_version: u64,
    },
}

/// A single timed operation in a concurrent history. Real-time precedence
/// requires event `a` to linearize before `b` whenever `a.return_seq < b.invoke_seq`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HistoryEvent {
    pub id: usize,
    pub actor: String,
    pub invoke_seq: u64,
    pub return_seq: u64,
    pub op: AtomicHistoryOp,
}

/// Recorded scheduler choice for deterministic replay from a seed/trace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScheduleDecision {
    pub step: usize,
    pub actor: String,
    pub action: String,
}

/// Complete versioned history checked by the sequential oracle.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct History {
    pub oracle_version: String,
    pub seed: u64,
    pub profile: String,
    pub category: EvidenceCategory,
    #[serde(default)]
    pub require_coherent_pairs: bool,
    #[serde(default)]
    pub initial_scalars: BTreeMap<String, i64>,
    #[serde(default)]
    pub initial_snapshots: BTreeMap<String, (i64, i64)>,
    pub events: Vec<HistoryEvent>,
    #[serde(default)]
    pub schedule_decisions: Vec<ScheduleDecision>,
}

/// Specific class of discrepancy detected by the oracle.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FailureKind {
    VersionMismatch,
    TornSnapshot,
    PrematureRetirement,
    StaleTokenAccepted,
    LostRmwOrOrderViolation,
}

/// Judgment returned by [`check_linearizability`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OracleVerdict {
    Linearizable {
        witness: Vec<usize>,
    },
    NonLinearizable {
        kind: FailureKind,
        explanation: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SnapshotState {
    current_version: u64,
    history: BTreeMap<u64, (i64, i64)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct RefState {
    scalars: BTreeMap<String, i64>,
    snapshots: BTreeMap<String, SnapshotState>,
}

impl RefState {
    fn from_history(h: &History) -> Self {
        let snapshots = h
            .initial_snapshots
            .iter()
            .map(|(cell, &pair)| {
                let mut history = BTreeMap::new();
                history.insert(0, pair);
                (
                    cell.clone(),
                    SnapshotState {
                        current_version: 0,
                        history,
                    },
                )
            })
            .collect();
        Self {
            scalars: h.initial_scalars.clone(),
            snapshots,
        }
    }

    fn try_step(&self, op: &AtomicHistoryOp) -> Option<Self> {
        let mut next = self.clone();
        match op {
            AtomicHistoryOp::ScalarLoad { .. }
            | AtomicHistoryOp::ScalarStore { .. }
            | AtomicHistoryOp::ScalarSwap { .. }
            | AtomicHistoryOp::ScalarFetchAdd { .. }
            | AtomicHistoryOp::ScalarCompareExchange { .. } => {
                next.apply_scalar(op).then_some(next)
            }
            AtomicHistoryOp::SnapshotLoad { .. }
            | AtomicHistoryOp::SnapshotStore { .. }
            | AtomicHistoryOp::SnapshotCas { .. }
            | AtomicHistoryOp::SnapshotReaderUse { .. }
            | AtomicHistoryOp::SnapshotModifyAttempt { .. } => {
                next.apply_snapshot(op).then_some(next)
            }
        }
    }

    fn apply_scalar(&mut self, op: &AtomicHistoryOp) -> bool {
        match op {
            AtomicHistoryOp::ScalarLoad {
                field, observed, ..
            } => self.scalars.get(field) == Some(observed),
            AtomicHistoryOp::ScalarStore { field, value, .. } => {
                let Some(slot) = self.scalars.get_mut(field) else {
                    return false;
                };
                *slot = *value;
                true
            }
            AtomicHistoryOp::ScalarSwap {
                field,
                value,
                previous,
                ..
            } => {
                let Some(slot) = self.scalars.get_mut(field) else {
                    return false;
                };
                if *slot != *previous {
                    return false;
                }
                *slot = *value;
                true
            }
            AtomicHistoryOp::ScalarFetchAdd {
                field,
                delta,
                previous,
                ..
            } => {
                let Some(slot) = self.scalars.get_mut(field) else {
                    return false;
                };
                if *slot != *previous {
                    return false;
                }
                *slot = slot.wrapping_add(*delta);
                true
            }
            AtomicHistoryOp::ScalarCompareExchange {
                field,
                expected,
                desired,
                committed,
                observed,
                ..
            } => {
                let Some(slot) = self.scalars.get_mut(field) else {
                    return false;
                };
                if *slot != *observed {
                    return false;
                }
                if *committed {
                    if *slot != *expected {
                        return false;
                    }
                    *slot = *desired;
                    true
                } else {
                    *slot != *expected
                }
            }
            _ => unreachable!("non-scalar op"),
        }
    }

    fn apply_snapshot(&mut self, op: &AtomicHistoryOp) -> bool {
        match op {
            AtomicHistoryOp::SnapshotLoad {
                cell,
                observed_version,
                observed_pair,
            } => self.snapshots.get(cell).is_some_and(|snap| {
                snap.current_version == *observed_version
                    && snap.history.get(&snap.current_version) == Some(observed_pair)
            }),
            AtomicHistoryOp::SnapshotStore {
                cell,
                value,
                published_version,
            } => {
                let Some(snap) = self.snapshots.get_mut(cell) else {
                    return false;
                };
                let expected_ver = snap.current_version + 1;
                if *published_version != expected_ver {
                    return false;
                }
                snap.current_version = expected_ver;
                snap.history.insert(expected_ver, *value);
                true
            }
            AtomicHistoryOp::SnapshotCas {
                cell,
                expected_version,
                desired,
                committed,
                result_version,
                result_pair,
            } => {
                let Some(snap) = self.snapshots.get_mut(cell) else {
                    return false;
                };
                if *committed {
                    let new_ver = snap.current_version + 1;
                    if snap.current_version != *expected_version
                        || *result_version != new_ver
                        || *result_pair != *desired
                    {
                        return false;
                    }
                    snap.current_version = new_ver;
                    snap.history.insert(new_ver, *desired);
                    true
                } else {
                    snap.current_version != *expected_version
                        && *result_version == snap.current_version
                        && snap.history.get(&snap.current_version) == Some(result_pair)
                }
            }
            AtomicHistoryOp::SnapshotReaderUse {
                cell,
                token_version,
                observed_pair,
                retired_already,
            } => {
                !*retired_already
                    && self
                        .snapshots
                        .get(cell)
                        .and_then(|s| s.history.get(token_version))
                        == Some(observed_pair)
            }
            AtomicHistoryOp::SnapshotModifyAttempt {
                cell,
                read_version,
                desired,
                committed,
                result_version,
                ..
            } => {
                let Some(snap) = self.snapshots.get_mut(cell) else {
                    return false;
                };
                if *committed {
                    let new_ver = snap.current_version + 1;
                    if snap.current_version != *read_version || *result_version != new_ver {
                        return false;
                    }
                    snap.current_version = new_ver;
                    snap.history.insert(new_ver, *desired);
                    true
                } else {
                    snap.current_version != *read_version && *result_version == snap.current_version
                }
            }
            _ => unreachable!("non-snapshot op"),
        }
    }
}

fn check_structural_invariants(history: &History) -> Option<OracleVerdict> {
    if history.oracle_version != ORACLE_VERSION {
        return Some(OracleVerdict::NonLinearizable {
            kind: FailureKind::VersionMismatch,
            explanation: format!(
                "history oracle_version `{}` does not match `{ORACLE_VERSION}`",
                history.oracle_version
            ),
        });
    }
    for event in &history.events {
        match &event.op {
            AtomicHistoryOp::SnapshotReaderUse {
                retired_already: true,
                cell,
                token_version,
                ..
            } => {
                return Some(OracleVerdict::NonLinearizable {
                    kind: FailureKind::PrematureRetirement,
                    explanation: format!(
                        "event {} on `{cell}` observed prematurely retired snapshot version {token_version}",
                        event.id
                    ),
                });
            }
            AtomicHistoryOp::SnapshotLoad {
                cell,
                observed_pair: (a, b),
                ..
            }
            | AtomicHistoryOp::SnapshotCas {
                cell,
                result_pair: (a, b),
                ..
            }
            | AtomicHistoryOp::SnapshotReaderUse {
                cell,
                observed_pair: (a, b),
                ..
            } if history.require_coherent_pairs && a != b => {
                return Some(OracleVerdict::NonLinearizable {
                    kind: FailureKind::TornSnapshot,
                    explanation: format!(
                        "event {} on `{cell}` observed torn snapshot pair ({a}, {b})",
                        event.id
                    ),
                });
            }
            _ => {}
        }
    }
    None
}

/// Checks whether `history` admits a sequential linearization honoring
/// real-time precedence (`a.return_seq < b.invoke_seq => a before b`).
#[must_use]
pub fn check_linearizability(history: &History) -> OracleVerdict {
    if let Some(early) = check_structural_invariants(history) {
        return early;
    }
    let n = history.events.len();
    let initial = RefState::from_history(history);
    let mut done = vec![false; n];
    let mut witness = Vec::with_capacity(n);

    if dfs_linearize(&history.events, &initial, &mut done, &mut witness) {
        return OracleVerdict::Linearizable { witness };
    }

    let has_stale_cas = history.events.iter().any(|e| {
        matches!(
            e.op,
            AtomicHistoryOp::SnapshotCas {
                committed: true,
                ..
            } | AtomicHistoryOp::SnapshotModifyAttempt {
                committed: true,
                ..
            }
        )
    });
    let has_scalar_rmw = history.events.iter().any(|e| {
        matches!(
            e.op,
            AtomicHistoryOp::ScalarFetchAdd { .. }
                | AtomicHistoryOp::ScalarSwap { .. }
                | AtomicHistoryOp::ScalarCompareExchange { .. }
        )
    });
    let kind = if has_stale_cas && !has_scalar_rmw {
        FailureKind::StaleTokenAccepted
    } else {
        FailureKind::LostRmwOrOrderViolation
    };
    OracleVerdict::NonLinearizable {
        kind,
        explanation: format!(
            "no sequential linearization exists for {} events respecting real-time precedence",
            history.events.len()
        ),
    }
}

fn dfs_linearize(
    events: &[HistoryEvent],
    state: &RefState,
    done: &mut [bool],
    witness: &mut Vec<usize>,
) -> bool {
    if witness.len() == events.len() {
        return true;
    }
    // Try every unlinearized event whose real-time predecessors are already linearized.
    for (idx, ev) in events.iter().enumerate() {
        if done[idx] {
            continue;
        }
        let blocked = events
            .iter()
            .enumerate()
            .any(|(other_idx, other)| !done[other_idx] && other.return_seq < ev.invoke_seq);
        if blocked {
            continue;
        }
        if let Some(next_state) = state.try_step(&ev.op) {
            done[idx] = true;
            witness.push(ev.id);
            if dfs_linearize(events, &next_state, done, witness) {
                return true;
            }
            witness.pop();
            done[idx] = false;
        }
    }
    false
}

/// Minimizes a failing history by greedily dropping events that do not change
/// the non-linearizable verdict, preserving a compact regression fixture.
#[must_use]
pub fn minimize_discrepant_history(history: &History) -> History {
    let mut current = history.clone();
    if matches!(
        check_linearizability(&current),
        OracleVerdict::Linearizable { .. }
    ) {
        return current;
    }
    let mut i = 0;
    while i < current.events.len() {
        if current.events.len() <= 1 {
            break;
        }
        let mut candidate = current.clone();
        candidate.events.remove(i);
        if matches!(
            check_linearizability(&candidate),
            OracleVerdict::NonLinearizable { .. }
        ) {
            current = candidate;
        } else {
            i += 1;
        }
    }
    current
}

/// Classic ordering litmus specifications.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LitmusKind {
    /// Writer: `data = 42 (Relaxed); ready = 1 (Release)`.
    /// Reader: `r1 = ready (Acquire); r2 = if r1 == 1 { data (Relaxed) } else { 0 }`.
    /// Outcome `(1, 0)` is forbidden.
    MessagePassingAcqRel,
    /// T1: `x = 1 (SeqCst); r1 = y (SeqCst)`.
    /// T2: `y = 1 (SeqCst); r2 = x (SeqCst)`.
    /// Outcome `(0, 0)` is forbidden under `SeqCst`.
    StoreBufferingSeqCst,
    /// T1: `x = 1 (Relaxed); r1 = y (Relaxed)`.
    /// T2: `y = 1 (Relaxed); r2 = x (Relaxed)`.
    /// `(0, 0)` is allowed as weak behavior, without requiring a `SeqCst`
    /// scheduler to exhibit it.
    StoreBufferingRelaxed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LitmusVerdict {
    AllowedStrong,
    AllowedWeak,
    Forbidden,
}

/// Evaluates an observed litmus outcome against its allowed/forbidden table.
#[must_use]
pub const fn check_litmus_outcome(kind: LitmusKind, outcome: (i64, i64)) -> LitmusVerdict {
    match kind {
        LitmusKind::MessagePassingAcqRel => match outcome {
            (0, 0 | 42) | (1, 42) => LitmusVerdict::AllowedStrong,
            _ => LitmusVerdict::Forbidden,
        },
        LitmusKind::StoreBufferingSeqCst => match outcome {
            (1, 0 | 1) | (0, 1) => LitmusVerdict::AllowedStrong,
            _ => LitmusVerdict::Forbidden,
        },
        LitmusKind::StoreBufferingRelaxed => match outcome {
            (1, 0 | 1) | (0, 1) => LitmusVerdict::AllowedStrong,
            (0, 0) => LitmusVerdict::AllowedWeak,
            _ => LitmusVerdict::Forbidden,
        },
    }
}
