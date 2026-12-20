use super::*;
use proptest::prelude::*;

#[test]
fn non_dup_and_obligation_accounting() {
    let mut env = UsageEnv::default();
    env.bind(1, Ty::Owner(Permission::Linear));
    env.bind(2, Ty::Owner(Permission::Affine));
    env.bind(3, Ty::Scalar);

    assert_eq!(
        env.check_scope_exit(),
        Err(OwnershipError::UnconsumedLinear(1))
    );
    assert!(env.use_binding(1).is_ok());
    assert_eq!(env.use_binding(1), Err(OwnershipError::UseAfterMove(1)));
    // Affine binding 2 may be dropped without moving; unrestricted 3 may be reused.
    assert!(env.use_binding(3).is_ok());
    assert!(env.use_binding(3).is_ok());
    assert!(env.check_scope_exit().is_ok());
}

#[test]
fn once_cardinality_and_branch_join() {
    let mut env = UsageEnv::default();
    env.bind(1, Ty::Owner(Permission::Linear));
    let mut bad = env.clone();
    assert_eq!(
        bad.capture_into(&[1], Cardinality::Reusable),
        Err(OwnershipError::OnceCapturedAsReusable { binding: 1 })
    );
    assert!(env.capture_into(&[1], Cardinality::Once).is_ok());
    assert!(coerce_cardinality(Cardinality::Reusable, Cardinality::Once).is_ok());
    assert_eq!(
        coerce_cardinality(Cardinality::Once, Cardinality::Reusable),
        Err(OwnershipError::CannotWidenOnceToReusable)
    );

    let mut left = UsageEnv::default();
    left.bind(10, Ty::Owner(Permission::Linear));
    left.bind(11, Ty::Owner(Permission::Affine));
    let mut right = left.clone();
    assert!(left.use_binding(10).is_ok());
    assert_eq!(
        UsageEnv::join_branches(&left, &right),
        Err(OwnershipError::UnconsumedLinear(10))
    );
    assert!(right.use_binding(10).is_ok());
    assert!(left.use_binding(11).is_ok());
    let joined = UsageEnv::join_branches(&left, &right).expect("affine mismatch is MaybeMoved");
    assert_eq!(joined.state(10), Some(MoveState::Moved));
    assert_eq!(joined.state(11), Some(MoveState::MaybeMoved));
    assert!(joined.check_scope_exit().is_ok());
}

#[test]
fn loans_confinement_and_atomic_handoff() {
    let mut env = UsageEnv::default();
    env.bind(1, Ty::Owner(Permission::Affine));
    let (loan1, prev1) = env.enter_borrow(1, false, 7).expect("shared loan");
    assert_eq!(
        env.enter_borrow(1, true, 8),
        Err(OwnershipError::ConflictingBorrow(1))
    );
    let (_, prev2) = env.enter_borrow(1, false, 8).expect("nested shared loan");
    assert_eq!(
        env.exit_borrow(1, 7, prev1, &loan1),
        Err(OwnershipError::LoanEscapesRegion { region: 7 })
    );
    assert!(env.exit_borrow(1, 8, prev2, &Ty::Scalar).is_ok());
    assert!(env.exit_borrow(1, 7, prev1, &Ty::Scalar).is_ok());
    assert_eq!(env.state(1), Some(MoveState::Live));

    let mut store = ResourceStore::default();
    let r = store.alloc(Permission::Linear);
    assert!(store.step(Event::ArmErrdefer { id: r }).is_ok());
    assert_eq!(
        store.step(Event::TransferToDefer { id: r }),
        Err(OwnershipError::CompetingCleanup(r))
    );
    assert!(store.step(Event::ErrdeferDisarmNormal { id: r }).is_ok());
    assert!(store.step(Event::TransferToChannel { id: r }).is_ok());
    assert!(store.step(Event::ChannelRejectOrCancel { id: r }).is_ok());
    assert!(store.step(Event::DischargeCaller { id: r }).is_ok());
    assert!(store.well_formed());
    assert!(store.all_linear_discharged());
}

fn event_strategy(id: u32) -> impl Strategy<Value = Event> {
    prop_oneof![
        (0u32..4, any::<bool>()).prop_map(move |(region, exclusive)| Event::EnterLoan {
            id,
            region,
            exclusive,
        }),
        Just(Event::ExitLoan { id }),
        Just(Event::TransferToTask { id }),
        Just(Event::TransferToChannel { id }),
        Just(Event::ChannelAccept { id }),
        Just(Event::ChannelRejectOrCancel { id }),
        Just(Event::TransferToDefer { id }),
        Just(Event::ArmErrdefer { id }),
        Just(Event::ErrdeferDisarmNormal { id }),
        Just(Event::ErrdeferTriggerAbnormal { id }),
        Just(Event::RunCleanup { id }),
        Just(Event::DischargeCaller { id }),
    ]
}

proptest! {
    #[test]
    fn random_event_traces_preserve_well_formedness_and_single_authority(
        events in prop::collection::vec(event_strategy(0), 0..40)
    ) {
        let mut store = ResourceStore::default();
        let id = store.alloc(Permission::Linear);
        prop_assert!(store.well_formed());
        for event in events {
            let before = store.get(id).cloned();
            let res = store.step(event);
            prop_assert!(store.well_formed());
            if let (Some(b), Some(after)) = (before, store.get(id)) {
                if res.is_ok() && !b.loans.is_empty() {
                    // Loans block any authority change.
                    prop_assert_eq!(after.authority, b.authority);
                }
                if b.authority == Authority::Discharged {
                    // Once discharged, no further transition can resurrect the handle.
                    prop_assert!(res.is_err());
                }
            }
        }
    }
}

#[test]
fn exclusive_loans_of_other_owners_nest() {
    let mut env = UsageEnv::default();
    for id in 1..=3 {
        env.bind(id, Ty::Owner(Permission::Affine));
    }
    let (_, prev1) = env.enter_borrow(1, true, 7).expect("outer loan");
    let (_, prev2) = env
        .enter_borrow(2, true, 8)
        .expect("a loan of another owner inside it");
    let (inner, prev3) = env.enter_borrow(3, true, 9).expect("three levels deep");
    for (id, region) in [(1, 10), (2, 10)] {
        assert_eq!(
            env.enter_borrow(id, true, region),
            Err(OwnershipError::ConflictingBorrow(id))
        );
        assert_eq!(
            env.use_binding(id),
            Err(OwnershipError::UseWhileBorrowed(id))
        );
    }
    assert_eq!(
        env.exit_borrow(3, 9, prev3, &inner),
        Err(OwnershipError::LoanEscapesRegion { region: 9 })
    );
    assert!(env.exit_borrow(3, 9, prev3, &Ty::Scalar).is_ok());
    assert!(env.exit_borrow(2, 8, prev2, &Ty::Scalar).is_ok());
    assert!(env.exit_borrow(1, 7, prev1, &Ty::Scalar).is_ok());
    assert_eq!(env.state(1), Some(MoveState::Live));
}

#[test]
fn a_field_loan_freezes_even_a_duplicable_binding() {
    let view = Ty::Loan {
        region: 1,
        inner: Box::new(Ty::Scalar),
    };
    let mut env = UsageEnv::default();
    env.bind(1, view.clone());
    assert!(env.use_binding(1).is_ok(), "a view is duplicable");
    let prev = env
        .enter_field_borrow(1, true, 7)
        .expect("exclusive field loan");
    assert_eq!(env.state(1), Some(MoveState::Lending { region: 7 }));
    assert_eq!(env.use_binding(1), Err(OwnershipError::UseWhileBorrowed(1)));
    assert_eq!(
        env.enter_field_borrow(1, false, 8),
        Err(OwnershipError::ConflictingBorrow(1))
    );
    assert_eq!(
        env.enter_borrow(1, true, 8).map(|(_, prev)| prev),
        Err(OwnershipError::ConflictingBorrow(1))
    );
    env.exit_borrow(1, 7, prev, &Ty::Scalar).expect("loan ends");
    assert_eq!(env.use_binding(1), Ok(view));
}

#[test]
fn a_shared_field_loan_keeps_its_binding_readable() {
    let mut env = UsageEnv::default();
    env.bind(
        1,
        Ty::Loan {
            region: 1,
            inner: Box::new(Ty::Scalar),
        },
    );
    let prev = env
        .enter_field_borrow(1, false, 7)
        .expect("shared field loan");
    assert!(env.use_binding(1).is_ok());
    let nested = env
        .enter_field_borrow(1, false, 8)
        .expect("nested shared loan");
    assert_eq!(
        env.enter_field_borrow(1, true, 9),
        Err(OwnershipError::ConflictingBorrow(1))
    );
    env.exit_borrow(1, 8, nested, &Ty::Scalar)
        .expect("inner loan ends");
    env.exit_borrow(1, 7, prev, &Ty::Scalar)
        .expect("outer loan ends");
    assert_eq!(env.state(1), Some(MoveState::Live));
}
