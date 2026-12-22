//! Replayable paused-reader, writer-churn, cancellation, and versioned
//! slot-reuse tests for `flick_vm_kernel::reclaim` (`#1290`).

use flick_vm_kernel::reclaim::{
    Epoch, ReclaimError, ScheduleEvent, ScheduleStep, SnapshotReclaimer, Version, replay_schedule,
};

#[test]
fn paused_reader_survives_churn_and_quiescence_reclaims_all_1290() {
    let churn: Vec<String> = (1..=500).map(|i| format!("v{i}")).collect();
    let schedule = vec![
        ScheduleStep::ReaderEnterAndLoad {
            label: "paused".into(),
        },
        ScheduleStep::WriterChurn { values: churn },
        // Reclamation while reader is pinned at epoch 0 must reclaim 0 slots.
        ScheduleStep::Reclaim,
        // Paused reader still reads its original snapshot intact after 500 replacements.
        ScheduleStep::ReaderRead {
            label: "paused".into(),
            expected: "v0".into(),
        },
        // Stale token cannot commit.
        ScheduleStep::ReaderCasExpectConflict {
            label: "paused".into(),
            desired: "stale".into(),
        },
        ScheduleStep::ReaderExit {
            label: "paused".into(),
        },
        // Quiescence releases all 500 retired snapshots deterministically.
        ScheduleStep::Reclaim,
    ];

    let (stats, events) = replay_schedule("v0".to_owned(), &schedule).expect("schedule succeeds");
    // Replaying the same schedule yields identical stats and event trace.
    let (stats2, events2) = replay_schedule("v0".to_owned(), &schedule).expect("replay identical");
    assert_eq!(stats, stats2);
    assert_eq!(events, events2);

    // First reclaim happened while paused reader held epoch 0: 0 reclaimed.
    let reclaims: Vec<(usize, usize)> = events
        .iter()
        .filter_map(|e| match *e {
            ScheduleEvent::Reclaimed {
                count,
                remaining_retired,
            } => Some((count, remaining_retired)),
            _ => None,
        })
        .collect();
    assert_eq!(reclaims, vec![(0, 500), (500, 0)]);
    assert_eq!(stats.total_publications, 501);
    assert_eq!(stats.live_slots, 1);
    assert_eq!(stats.retired_pending, 0);
    assert_eq!(stats.reclaimed_slots, 500);
    assert_eq!(stats.active_readers, 0);
}

#[test]
fn delayed_reader_cancellation_and_versioned_slot_reuse_1290() {
    let schedule = vec![
        ScheduleStep::ReaderEnterAndLoad {
            label: "r_old".into(),
        },
        ScheduleStep::WriterPublish { value: 1 },
        ScheduleStep::WriterPublish { value: 2 },
        ScheduleStep::ReaderEnterAndLoad {
            label: "r_mid".into(),
        },
        ScheduleStep::WriterPublish { value: 3 },
        // Both readers active: r_old pins epoch 0 -> nothing reclaimed.
        ScheduleStep::Reclaim,
        // Cancel r_old: epoch advances to r_mid's epoch (2), so slots retired at
        // epochs 0 and 1 can be reclaimed while epoch 2's retired slot stays alive.
        ScheduleStep::ReaderCancel {
            label: "r_old".into(),
        },
        ScheduleStep::Reclaim,
        // r_mid still reads value 2 intact even after older slots were reclaimed.
        ScheduleStep::ReaderRead {
            label: "r_mid".into(),
            expected: 2,
        },
        // New publication reuses a reclaimed physical slot with a fresh version!
        ScheduleStep::WriterPublish { value: 4 },
        // Stale token from cancelled r_old cannot commit even after its physical slot was reused.
        ScheduleStep::ReaderCasExpectConflict {
            label: "r_old".into(),
            desired: 99,
        },
        // Exit r_mid -> quiescence reclaims remaining retired slots.
        ScheduleStep::ReaderExit {
            label: "r_mid".into(),
        },
        ScheduleStep::Reclaim,
        // Fresh reader commits via CAS.
        ScheduleStep::ReaderEnterAndLoad {
            label: "r_fresh".into(),
        },
        ScheduleStep::ReaderCasExpectCommit {
            label: "r_fresh".into(),
            desired: 5,
        },
        ScheduleStep::ReaderExit {
            label: "r_fresh".into(),
        },
        ScheduleStep::Reclaim,
    ];

    let (stats, events) = replay_schedule(0_i32, &schedule).expect("schedule succeeds");
    let reclaims: Vec<(usize, usize)> = events
        .iter()
        .filter_map(|e| match *e {
            ScheduleEvent::Reclaimed {
                count,
                remaining_retired,
            } => Some((count, remaining_retired)),
            _ => None,
        })
        .collect();
    // Pass 1: 0 reclaimed (3 retired). Pass 2: 2 reclaimed (epochs 0,1 < 2), 1 kept.
    // Pass 3 (quiescence): 2 reclaimed (epochs 2,3). Pass 4: 1 reclaimed (CAS retired).
    assert_eq!(reclaims, vec![(0, 3), (2, 1), (2, 0), (1, 0)]);
    assert_eq!(stats.cancelled_readers, 1);
    assert!(
        stats.reused_slots >= 1,
        "expected physical slot reuse after reclamation, got {stats:?}"
    );
    assert_eq!(stats.live_slots, 1);
    assert_eq!(stats.retired_pending, 0);
    assert_eq!(stats.current_version, Version(5));
    assert_eq!(stats.current_epoch, Epoch(5));
}

#[test]
fn reading_after_exit_or_cancel_is_rejected_1290() {
    let mut rec = SnapshotReclaimer::new("init");
    let (r1, _) = rec.reader_enter_and_load();
    rec.reader_cancel(r1).expect("cancel succeeds");
    assert_eq!(rec.reader_read(r1), Err(ReclaimError::UnknownReader(r1)));
}
