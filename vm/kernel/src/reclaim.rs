//! Verified protected-acquire and epoch-based quiescent reclamation protocol
//! for counted/native `AtomicRef` snapshot publication (`#1290`).
//!
//! Strictly `#![forbid(unsafe_code)]` and `wasm32`-clean. Every state
//! transition validates that:
//! - no slot protected by an active reader (or retired at an epoch `>=` any
//!   active reader's pin epoch) is ever reclaimed prematurely,
//! - once all covering readers exit or are cancelled (quiescence), retired
//!   slots are deterministically reclaimed and accounted for,
//! - physical slot reuse always advances the slot's monotonic publication
//!   version so stale `(slot_id, version)` tokens cannot commit after reuse.

use std::collections::{BTreeMap, VecDeque};
use std::fmt::Debug;

/// Stable identifier of a registered reader protection guard.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ReaderId(pub u64);

/// Physical publication slot index (may be reused only after quiescent
/// reclamation, always with a strictly larger [`Version`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SlotId(pub u64);

/// Monotonic global epoch counter advanced on each publication retirement.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Epoch(pub u64);

/// Monotonic publication version distinguishing every publication across
/// `A -> B -> A` and across physical slot reuse.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Version(pub u64);

/// Opaque snapshot token acquired by a reader.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct SnapshotToken {
    pub slot: SlotId,
    pub version: Version,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PublicationSlot<T> {
    slot: SlotId,
    version: Version,
    value: T,
    retired_at: Option<Epoch>,
    reclaimed: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ReaderPin {
    epoch: Epoch,
    token: SnapshotToken,
}

/// Accounting snapshot of the reclaimer's slots, readers, and epochs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReclaimStats {
    pub total_publications: u64,
    pub live_slots: usize,
    pub retired_pending: usize,
    pub reclaimed_slots: u64,
    pub reused_slots: u64,
    pub active_readers: usize,
    pub cancelled_readers: u64,
    pub current_epoch: Epoch,
    pub current_version: Version,
}

/// Errors returned on protocol violations (e.g., reading after exit/cancel).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReclaimError {
    UnknownReader(ReaderId),
    SlotReclaimedPrematurely(SlotId),
    VersionMismatch {
        slot: SlotId,
        expected: Version,
        actual: Version,
    },
}

/// Deterministic, replayable schedule actions for paused-reader / writer-churn
/// / cancellation / slot-reuse conformance tests.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScheduleStep<T> {
    ReaderEnterAndLoad { label: String },
    ReaderRead { label: String, expected: T },
    ReaderCasExpectConflict { label: String, desired: T },
    ReaderCasExpectCommit { label: String, desired: T },
    ReaderExit { label: String },
    ReaderCancel { label: String },
    WriterPublish { value: T },
    WriterChurn { values: Vec<T> },
    Reclaim,
}

/// Observable event emitted during [`replay_schedule`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScheduleEvent {
    Loaded {
        label: String,
        token: SnapshotToken,
        epoch: Epoch,
    },
    ReadOk {
        label: String,
        token: SnapshotToken,
    },
    CasCommitted {
        label: String,
        new_token: SnapshotToken,
    },
    CasConflict {
        label: String,
        stale: SnapshotToken,
        observed: SnapshotToken,
    },
    ReaderExited {
        label: String,
    },
    ReaderCancelled {
        label: String,
    },
    Published {
        token: SnapshotToken,
        retired: SlotId,
        reused_slot: bool,
    },
    Reclaimed {
        count: usize,
        remaining_retired: usize,
    },
}

/// Epoch-based quiescent reclaimer with protected-acquire reader pinning and
/// versioned physical slot reuse.
#[derive(Debug)]
pub struct SnapshotReclaimer<T> {
    slots: BTreeMap<SlotId, PublicationSlot<T>>,
    free_slots: VecDeque<SlotId>,
    retired: VecDeque<SlotId>,
    readers: BTreeMap<ReaderId, ReaderPin>,
    current: SnapshotToken,
    current_epoch: Epoch,
    next_version: u64,
    next_slot_id: u64,
    next_reader_id: u64,
    total_publications: u64,
    reclaimed_slots: u64,
    reused_slots: u64,
    cancelled_readers: u64,
}

impl<T: Clone + PartialEq + Debug> SnapshotReclaimer<T> {
    /// Creates a reclaimer initialized with publication version `0`.
    #[must_use]
    pub fn new(initial: T) -> Self {
        let slot = SlotId(0);
        let version = Version(0);
        let mut slots = BTreeMap::new();
        slots.insert(
            slot,
            PublicationSlot {
                slot,
                version,
                value: initial,
                retired_at: None,
                reclaimed: false,
            },
        );
        Self {
            slots,
            free_slots: VecDeque::new(),
            retired: VecDeque::new(),
            readers: BTreeMap::new(),
            current: SnapshotToken { slot, version },
            current_epoch: Epoch(0),
            next_version: 1,
            next_slot_id: 1,
            next_reader_id: 1,
            total_publications: 1,
            reclaimed_slots: 0,
            reused_slots: 0,
            cancelled_readers: 0,
        }
    }

    /// Protected-acquire load: pins a new reader at `current_epoch` and records
    /// the loaded [`SnapshotToken`] before returning it.
    pub fn reader_enter_and_load(&mut self) -> (ReaderId, SnapshotToken) {
        let id = ReaderId(self.next_reader_id);
        self.next_reader_id += 1;
        let token = self.current;
        self.readers.insert(
            id,
            ReaderPin {
                epoch: self.current_epoch,
                token,
            },
        );
        self.assert_invariants();
        (id, token)
    }

    /// Reads the value protected by an active reader guard.
    pub fn reader_read(&self, id: ReaderId) -> Result<&T, ReclaimError> {
        let pin = self
            .readers
            .get(&id)
            .ok_or(ReclaimError::UnknownReader(id))?;
        let slot = self
            .slots
            .get(&pin.token.slot)
            .ok_or(ReclaimError::SlotReclaimedPrematurely(pin.token.slot))?;
        if slot.reclaimed {
            return Err(ReclaimError::SlotReclaimedPrematurely(pin.token.slot));
        }
        if slot.version != pin.token.version {
            return Err(ReclaimError::VersionMismatch {
                slot: pin.token.slot,
                expected: pin.token.version,
                actual: slot.version,
            });
        }
        Ok(&slot.value)
    }

    /// Normal reader exit: releases the reader's epoch and slot protection.
    pub fn reader_exit(&mut self, id: ReaderId) -> Result<(), ReclaimError> {
        self.readers
            .remove(&id)
            .ok_or(ReclaimError::UnknownReader(id))?;
        self.assert_invariants();
        Ok(())
    }

    /// Cancelled/interrupted reader exit: releases protection and records
    /// cancellation in accounting.
    pub fn reader_cancel(&mut self, id: ReaderId) -> Result<(), ReclaimError> {
        self.readers
            .remove(&id)
            .ok_or(ReclaimError::UnknownReader(id))?;
        self.cancelled_readers += 1;
        self.assert_invariants();
        Ok(())
    }

    /// Publishes a fresh snapshot, retiring the previous slot at `current_epoch`
    /// and advancing `current_epoch`. Reuses a reclaimed physical slot when one
    /// is available, always with a strictly larger [`Version`].
    pub fn writer_publish(&mut self, value: T) -> (SnapshotToken, SlotId, bool) {
        let (slot_id, reused) = if let Some(recycled) = self.free_slots.pop_front() {
            self.reused_slots += 1;
            (recycled, true)
        } else {
            let fresh = SlotId(self.next_slot_id);
            self.next_slot_id += 1;
            (fresh, false)
        };
        let version = Version(self.next_version);
        self.next_version += 1;
        let previous_slot = self.current.slot;
        let retire_epoch = self.current_epoch;
        if let Some(prev) = self.slots.get_mut(&previous_slot) {
            prev.retired_at = Some(retire_epoch);
        }
        self.retired.push_back(previous_slot);
        self.slots.insert(
            slot_id,
            PublicationSlot {
                slot: slot_id,
                version,
                value,
                retired_at: None,
                reclaimed: false,
            },
        );
        let new_token = SnapshotToken {
            slot: slot_id,
            version,
        };
        self.current = new_token;
        self.current_epoch = Epoch(self.current_epoch.0 + 1);
        self.total_publications += 1;
        self.assert_invariants();
        (new_token, previous_slot, reused)
    }

    /// Versioned CAS: succeeds iff `expected` matches both the current slot ID
    /// and its exact publication version (rejecting stale tokens after ABA or
    /// physical slot reuse).
    pub fn compare_exchange(
        &mut self,
        expected: SnapshotToken,
        desired: T,
    ) -> Result<SnapshotToken, SnapshotToken> {
        if self.current != expected {
            return Err(self.current);
        }
        let (new_token, _, _) = self.writer_publish(desired);
        Ok(new_token)
    }

    /// Reclaims every retired slot whose `retired_at` epoch strictly precedes
    /// the minimum active reader epoch (or all retired slots at quiescence).
    /// Returns the number of slots reclaimed in this pass.
    pub fn reclaim(&mut self) -> usize {
        let min_active_epoch = self.readers.values().map(|pin| pin.epoch).min();
        let mut kept = VecDeque::with_capacity(self.retired.len());
        let mut reclaimed_now = 0;

        while let Some(slot_id) = self.retired.pop_front() {
            let pinned_directly = self.readers.values().any(|pin| pin.token.slot == slot_id);
            let safe_epoch = match (
                self.slots.get(&slot_id).and_then(|s| s.retired_at),
                min_active_epoch,
            ) {
                (Some(_), None) => true,
                (Some(retired_at), Some(min_epoch)) => retired_at < min_epoch,
                (None, _) => false,
            };
            if !pinned_directly && safe_epoch {
                if let Some(entry) = self.slots.get_mut(&slot_id) {
                    entry.reclaimed = true;
                }
                self.slots.remove(&slot_id);
                self.free_slots.push_back(slot_id);
                self.reclaimed_slots += 1;
                reclaimed_now += 1;
            } else {
                kept.push_back(slot_id);
            }
        }
        self.retired = kept;
        self.assert_invariants();
        reclaimed_now
    }

    #[must_use]
    pub fn current_token(&self) -> SnapshotToken {
        self.current
    }

    #[must_use]
    pub fn stats(&self) -> ReclaimStats {
        ReclaimStats {
            total_publications: self.total_publications,
            live_slots: self.slots.len(),
            retired_pending: self.retired.len(),
            reclaimed_slots: self.reclaimed_slots,
            reused_slots: self.reused_slots,
            active_readers: self.readers.len(),
            cancelled_readers: self.cancelled_readers,
            current_epoch: self.current_epoch,
            current_version: self.current.version,
        }
    }

    fn assert_invariants(&self) {
        // 1. Current live publication is always present and never retired.
        let current_slot = self
            .slots
            .get(&self.current.slot)
            .expect("current publication slot must remain live");
        assert_eq!(current_slot.version, self.current.version);
        assert!(current_slot.retired_at.is_none());
        assert!(!current_slot.reclaimed);

        // 2. Every active reader's protected slot is live and has its exact version.
        for pin in self.readers.values() {
            let slot = self
                .slots
                .get(&pin.token.slot)
                .expect("active reader slot must never be reclaimed");
            assert!(!slot.reclaimed);
            assert_eq!(slot.version, pin.token.version);
        }

        // 3. Exact slot conservation: current (1) + retired_pending == live_slots,
        //    and live_slots + reclaimed_slots == total_publications.
        assert_eq!(self.slots.len(), 1 + self.retired.len());
        assert_eq!(
            self.slots.len() as u64 + self.reclaimed_slots,
            self.total_publications
        );
    }
}

/// Replays a deterministic paused-reader / writer-churn / cancellation schedule
/// and returns the final accounting stats together with every recorded event.
pub fn replay_schedule<T: Clone + PartialEq + Debug>(
    initial: T,
    steps: &[ScheduleStep<T>],
) -> Result<(ReclaimStats, Vec<ScheduleEvent>), String> {
    let mut reclaimer = SnapshotReclaimer::new(initial);
    let mut handles: BTreeMap<String, (ReaderId, SnapshotToken)> = BTreeMap::new();
    let mut events = Vec::new();
    for step in steps {
        apply_step(&mut reclaimer, &mut handles, &mut events, step)?;
    }
    Ok((reclaimer.stats(), events))
}

fn lookup_reader(
    handles: &BTreeMap<String, (ReaderId, SnapshotToken)>,
    label: &str,
) -> Result<(ReaderId, SnapshotToken), String> {
    handles
        .get(label)
        .copied()
        .ok_or_else(|| format!("unknown reader label `{label}`"))
}

fn apply_cas_step<T: Clone + PartialEq + Debug>(
    reclaimer: &mut SnapshotReclaimer<T>,
    handles: &BTreeMap<String, (ReaderId, SnapshotToken)>,
    events: &mut Vec<ScheduleEvent>,
    label: &str,
    desired: &T,
    expect_commit: bool,
) -> Result<(), String> {
    let (_, token) = lookup_reader(handles, label)?;
    match (
        reclaimer.compare_exchange(token, desired.clone()),
        expect_commit,
    ) {
        (Ok(new_token), true) => {
            events.push(ScheduleEvent::CasCommitted {
                label: label.to_owned(),
                new_token,
            });
            Ok(())
        }
        (Err(observed), false) => {
            events.push(ScheduleEvent::CasConflict {
                label: label.to_owned(),
                stale: token,
                observed,
            });
            Ok(())
        }
        (Ok(committed), false) => Err(format!(
            "expected conflict for reader `{label}` token {token:?}, committed {committed:?}"
        )),
        (Err(observed), true) => Err(format!(
            "expected commit for reader `{label}` token {token:?}, conflict {observed:?}"
        )),
    }
}

fn apply_step<T: Clone + PartialEq + Debug>(
    reclaimer: &mut SnapshotReclaimer<T>,
    handles: &mut BTreeMap<String, (ReaderId, SnapshotToken)>,
    events: &mut Vec<ScheduleEvent>,
    step: &ScheduleStep<T>,
) -> Result<(), String> {
    match step {
        ScheduleStep::ReaderEnterAndLoad { label } => {
            let (id, token) = reclaimer.reader_enter_and_load();
            let epoch = reclaimer.stats().current_epoch;
            handles.insert(label.clone(), (id, token));
            events.push(ScheduleEvent::Loaded {
                label: label.clone(),
                token,
                epoch,
            });
        }
        ScheduleStep::ReaderRead { label, expected } => {
            let (id, token) = lookup_reader(handles, label)?;
            let actual = reclaimer
                .reader_read(id)
                .map_err(|e| format!("reader `{label}` read failed: {e:?}"))?;
            if actual != expected {
                return Err(format!(
                    "reader `{label}` observed {actual:?}, expected {expected:?}"
                ));
            }
            events.push(ScheduleEvent::ReadOk {
                label: label.clone(),
                token,
            });
        }
        ScheduleStep::ReaderCasExpectConflict { label, desired } => {
            apply_cas_step(reclaimer, handles, events, label, desired, false)?;
        }
        ScheduleStep::ReaderCasExpectCommit { label, desired } => {
            apply_cas_step(reclaimer, handles, events, label, desired, true)?;
        }
        ScheduleStep::ReaderExit { label } => {
            let (id, _) = lookup_reader(handles, label)?;
            reclaimer
                .reader_exit(id)
                .map_err(|e| format!("reader `{label}` exit failed: {e:?}"))?;
            events.push(ScheduleEvent::ReaderExited {
                label: label.clone(),
            });
        }
        ScheduleStep::ReaderCancel { label } => {
            let (id, _) = lookup_reader(handles, label)?;
            reclaimer
                .reader_cancel(id)
                .map_err(|e| format!("reader `{label}` cancel failed: {e:?}"))?;
            events.push(ScheduleEvent::ReaderCancelled {
                label: label.clone(),
            });
        }
        ScheduleStep::WriterPublish { value } => {
            let (token, retired, reused_slot) = reclaimer.writer_publish(value.clone());
            events.push(ScheduleEvent::Published {
                token,
                retired,
                reused_slot,
            });
        }
        ScheduleStep::WriterChurn { values } => {
            for value in values {
                let (token, retired, reused_slot) = reclaimer.writer_publish(value.clone());
                events.push(ScheduleEvent::Published {
                    token,
                    retired,
                    reused_slot,
                });
            }
        }
        ScheduleStep::Reclaim => {
            let count = reclaimer.reclaim();
            events.push(ScheduleEvent::Reclaimed {
                count,
                remaining_retired: reclaimer.stats().retired_pending,
            });
        }
    }
    Ok(())
}
