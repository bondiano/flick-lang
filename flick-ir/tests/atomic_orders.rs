//! Exhaustive memory-order legality and strengthening lattice tests (`#1287`).

use flick_ir::{AtomicAccess, StorageOrder};

const ALL_ORDERS: [StorageOrder; 5] = [
    StorageOrder::Relaxed,
    StorageOrder::Acquire,
    StorageOrder::Release,
    StorageOrder::AcqRel,
    StorageOrder::SeqCst,
];

#[test]
fn atomic_order_legality_matrix_is_exact_1287() {
    use StorageOrder::{AcqRel, Acquire, Relaxed, Release, SeqCst};

    // Loads & Observe: 3 legal (Relaxed, Acquire, SeqCst), 2 illegal (Release, AcqRel).
    let legal_loads: Vec<_> = ALL_ORDERS
        .into_iter()
        .filter(|&o| AtomicAccess::Load(o).valid_order())
        .collect();
    assert_eq!(legal_loads, vec![Relaxed, Acquire, SeqCst]);
    for o in ALL_ORDERS {
        assert_eq!(
            AtomicAccess::Load(o).valid_order(),
            AtomicAccess::Observe(o).valid_order()
        );
    }

    // Stores & Publish: 3 legal (Relaxed, Release, SeqCst), 2 illegal (Acquire, AcqRel).
    let legal_stores: Vec<_> = ALL_ORDERS
        .into_iter()
        .filter(|&o| AtomicAccess::Store(o).valid_order())
        .collect();
    assert_eq!(legal_stores, vec![Relaxed, Release, SeqCst]);
    for o in ALL_ORDERS {
        assert_eq!(
            AtomicAccess::Store(o).valid_order(),
            AtomicAccess::Publish(o).valid_order()
        );
    }

    // RMW (FetchAdd): all 5 legal.
    for o in ALL_ORDERS {
        assert!(AtomicAccess::FetchAdd(o).valid_order());
    }

    // CAS & ComparePublish: exact 9 legal (success, failure) pairs out of 25.
    let mut legal_cas = Vec::new();
    for s in ALL_ORDERS {
        for f in ALL_ORDERS {
            let valid = AtomicAccess::CompareExchange {
                success: s,
                failure: f,
            }
            .valid_order();
            assert_eq!(
                valid,
                AtomicAccess::ComparePublish {
                    success: s,
                    failure: f
                }
                .valid_order()
            );
            if valid {
                legal_cas.push((s, f));
            }
        }
    }
    assert_eq!(
        legal_cas,
        vec![
            (Relaxed, Relaxed),
            (Acquire, Relaxed),
            (Acquire, Acquire),
            (Release, Relaxed),
            (AcqRel, Relaxed),
            (AcqRel, Acquire),
            (SeqCst, Relaxed),
            (SeqCst, Acquire),
            (SeqCst, SeqCst),
        ]
    );
}

#[test]
fn lowering_strengthening_never_weakens_requested_order_1287() {
    use StorageOrder::{AcqRel, Acquire, Relaxed, Release, SeqCst};

    // Every order strengthens to itself and to SeqCst.
    for o in ALL_ORDERS {
        assert!(o.strengthens_to(o));
        assert!(o.strengthens_to(SeqCst));
    }
    // Acquire and Release are incomparable; neither strengthens to the other.
    assert!(!Acquire.strengthens_to(Release));
    assert!(!Release.strengthens_to(Acquire));
    assert!(Acquire.strengthens_to(AcqRel));
    assert!(Release.strengthens_to(AcqRel));
    // Never weaken a stronger order to a weaker one.
    assert!(!SeqCst.strengthens_to(AcqRel));
    assert!(!AcqRel.strengthens_to(Acquire));
    assert!(!AcqRel.strengthens_to(Release));
    assert!(!Acquire.strengthens_to(Relaxed));
    assert!(!Release.strengthens_to(Relaxed));
}
