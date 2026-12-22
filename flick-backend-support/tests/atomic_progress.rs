//! Machine-readable progress contract and preflight profile fixture tests (`#1291`).

use flick_backend_support::atomic_progress::{
    AtomicOperation, AtomicProfile, AtomicRepr, PreflightOutcome, ProgressGuarantee,
    ProgressRequirement, claim_for, preflight, profile_report_json,
};

#[test]
fn go_profile_advertises_lock_free_scalar_rmw_and_conditional_generic_modify_1291() {
    // Positive lock-free entries: Go 32/64-bit scalar RMW, Bool, and AtomicRef.load.
    for (op, repr) in [
        (AtomicOperation::ScalarFetchAddSub, AtomicRepr::Int32),
        (AtomicOperation::ScalarFetchAddSub, AtomicRepr::Int64),
        (AtomicOperation::ScalarFetchAddSub, AtomicRepr::UInt64),
        (AtomicOperation::ScalarCompareExchange, AtomicRepr::Bool),
        (AtomicOperation::SnapshotLoad, AtomicRepr::SnapshotPointer),
    ] {
        let out = preflight(
            AtomicProfile::GoNative,
            op,
            repr,
            ProgressRequirement::LockFreeStrict,
        );
        assert!(
            matches!(
                out,
                PreflightOutcome::Satisfied(ref c)
                    if c.progress == ProgressGuarantee::LockFree && c.semantic_atomicity
            ),
            "expected lock-free satisfaction for ({op:?}, {repr:?}), got {out:?}"
        );
    }

    // Negative: generic retry callback & allocating snapshot writes NEVER inherit
    // unconditional lock-free progress.
    for op in [
        AtomicOperation::SnapshotStore,
        AtomicOperation::SnapshotCompareExchange,
        AtomicOperation::SnapshotTryModify,
        AtomicOperation::SnapshotModifyRetry,
    ] {
        let strict = preflight(
            AtomicProfile::GoNative,
            op,
            AtomicRepr::SnapshotPointer,
            ProgressRequirement::LockFreeStrict,
        );
        assert!(
            matches!(strict, PreflightOutcome::Rejected { .. }),
            "generic/allocating {op:?} must reject strict lock-free, got {strict:?}"
        );
        let fallback = preflight(
            AtomicProfile::GoNative,
            op,
            AtomicRepr::SnapshotPointer,
            ProgressRequirement::LockFreeOrFallback,
        );
        assert!(
            matches!(
                fallback,
                PreflightOutcome::SatisfiedWithFallback { ref notice, .. }
                    if notice.contains("fallback notice:")
            ),
            "expected visible fallback notice for {op:?}, got {fallback:?}"
        );
    }
}

#[test]
fn cooperative_and_unsupported_profiles_reject_strict_lock_free_before_execution_1291() {
    for coop in [AtomicProfile::JsCooperative, AtomicProfile::VmCooperative] {
        // Semantic atomicity holds.
        assert!(matches!(
            preflight(
                coop,
                AtomicOperation::ScalarFetchAddSub,
                AtomicRepr::Int32,
                ProgressRequirement::SemanticAtomic
            ),
            PreflightOutcome::Satisfied(_)
        ));
        // Explicit lock-free fails preflight before execution.
        assert!(matches!(
            preflight(
                coop,
                AtomicOperation::ScalarFetchAddSub,
                AtomicRepr::Int32,
                ProgressRequirement::LockFreeStrict
            ),
            PreflightOutcome::Rejected { ref reason, .. } if reason.contains("cooperative")
        ));
        // Permitted fallback is explicitly visible in inspection output.
        assert!(matches!(
            preflight(
                coop,
                AtomicOperation::ScalarFetchAddSub,
                AtomicRepr::Int32,
                ProgressRequirement::LockFreeOrFallback
            ),
            PreflightOutcome::SatisfiedWithFallback { ref notice, .. }
                if notice.contains("cooperative")
        ));
    }

    // Wasm profile rejects all atomic requirements cleanly.
    for req in [
        ProgressRequirement::SemanticAtomic,
        ProgressRequirement::LockFreeStrict,
        ProgressRequirement::LockFreeOrFallback,
    ] {
        assert!(matches!(
            preflight(
                AtomicProfile::WasmCore,
                AtomicOperation::ScalarFetchAddSub,
                AtomicRepr::Int32,
                req
            ),
            PreflightOutcome::Rejected { ref claim, .. }
                if claim.progress == ProgressGuarantee::Unsupported && !claim.semantic_atomicity
        ));
    }
}

#[test]
fn machine_readable_json_report_includes_alignment_width_assumptions_and_evidence_1291() {
    let report = profile_report_json(AtomicProfile::GoNative);
    assert_eq!(report["profile"], "flick/go");
    assert_eq!(report["execution_model"], "preemptive-multithreaded-gc");
    let claims = report["claims"].as_array().expect("claims array");
    assert!(!claims.is_empty());
    let i64_add = claim_for(
        AtomicProfile::GoNative,
        AtomicOperation::ScalarFetchAddSub,
        AtomicRepr::Int64,
    )
    .to_json();
    assert_eq!(i64_add["width_bits"], 64);
    assert_eq!(i64_add["alignment_bytes"], 8);
    assert_eq!(i64_add["progress"], "lock-free");
    assert!(
        !i64_add["assumptions"]
            .as_array()
            .expect("assumptions array")
            .is_empty()
    );
    assert!(
        !i64_add["evidence"]
            .as_str()
            .expect("evidence string")
            .is_empty()
    );
}
