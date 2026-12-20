//! Snapshot and structural invariant tests for the Engine opcode metadata table.
//!
//! Pins the exact pre-refactor HTTP worker-safe set and native pure-region set
//! so refactoring consumers onto [`super::opcode_meta::INSTR_META`] preserves
//! 100% behavioral parity.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use super::opcode::Instr;
use super::opcode_meta::{ALL_KINDS, ControlFlow, INSTR_META, InstrKind, Purity, WorkerSafety};

#[test]
fn table_indices_and_discriminants_align_with_all_kinds() {
    assert_eq!(ALL_KINDS.len(), INSTR_META.len());
    for (idx, &kind) in ALL_KINDS.iter().enumerate() {
        assert_eq!(kind as usize, idx, "discriminant mismatch for {kind:?}");
        let sample = kind.sample(0);
        assert_eq!(sample.kind(), kind, "sample().kind() mismatch for {kind:?}");
        assert_eq!(sample.meta(), kind.meta(), "meta() mismatch for {kind:?}");
    }
}

#[test]
fn every_opcode_has_unique_non_empty_disassembly_mnemonic() {
    let mut seen = BTreeSet::new();
    for &kind in ALL_KINDS {
        let name = kind.meta().name;
        assert!(!name.is_empty(), "{kind:?} has empty mnemonic");
        assert!(
            seen.insert(name),
            "duplicate disassembly mnemonic `{name}` on {kind:?}"
        );
    }
}

const EXPECTED_WORKER_LOCAL: &[InstrKind] = &[
    InstrKind::Literal,
    InstrKind::String,
    InstrKind::BigInt,
    InstrKind::Label,
    InstrKind::ServiceTag,
    InstrKind::ReadOwnerEvidence,
    InstrKind::Dup,
    InstrKind::Move,
    InstrKind::Drop,
    InstrKind::Binary,
    InstrKind::Compute,
    InstrKind::Not,
    InstrKind::Neg,
    InstrKind::IntBit,
    InstrKind::StringPredicate,
    InstrKind::Construct,
    InstrKind::DropReuse,
    InstrKind::Reuse,
    InstrKind::ReuseRecord,
    InstrKind::BoxAggregate,
    InstrKind::UnboxBorrow,
    InstrKind::UnboxConsume,
    InstrKind::Project,
    InstrKind::ProjectOwned,
    InstrKind::UnpackOwned,
    InstrKind::Record,
    InstrKind::Field,
    InstrKind::FieldSlot,
    InstrKind::Update,
    InstrKind::Match,
    InstrKind::MatchFlag,
    InstrKind::MatchBranch,
    InstrKind::Apply,
    InstrKind::TailApply,
    InstrKind::Dictionary,
    InstrKind::Method,
    InstrKind::Structure,
    InstrKind::VarMake,
    InstrKind::VarGet,
    InstrKind::VarSet,
    InstrKind::ReadCell,
    InstrKind::WriteCell,
    InstrKind::UpdateCell,
    InstrKind::LoopExit,
    InstrKind::UnwrapOption,
    InstrKind::Try,
    InstrKind::Handle,
    InstrKind::ScopeRun,
    InstrKind::ScopeCurrent,
    InstrKind::ScopeAddFinalizer,
    InstrKind::ScopeAddFinalizerExit,
    InstrKind::ScopeAddClose,
    InstrKind::AcquireRelease,
    InstrKind::Bracket,
    InstrKind::Uninterruptible,
    InstrKind::Await,
    InstrKind::Yield,
    InstrKind::SeqOpen,
    InstrKind::SeqNext,
    InstrKind::SeqOfList,
    InstrKind::SeqToList,
    InstrKind::EffectExit,
    InstrKind::EffectCatchDefect,
    InstrKind::LayerSucceed,
    InstrKind::LayerMerge,
    InstrKind::LayerRun,
    InstrKind::Recovery,
    InstrKind::FromResult,
    InstrKind::Raise,
    InstrKind::Die,
    InstrKind::FailureRethrow,
    InstrKind::ListSortBy,
    InstrKind::ListCb,
    InstrKind::MatchFail,
    InstrKind::Return,
    InstrKind::ReturnUnit,
    InstrKind::ReturnMulti,
    InstrKind::Branch,
    InstrKind::CompareBranch,
    InstrKind::ListGetBranch,
    InstrKind::StringCharCodeAtBranch,
    InstrKind::CompareOrdBranch,
    InstrKind::SeqNextBranch,
    InstrKind::HamtGetBranch,
    InstrKind::SwitchTag,
    InstrKind::Jump,
];

#[test]
fn worker_safe_classification_matches_pre_refactor_snapshot() {
    let expected_walk: BTreeSet<InstrKind> = BTreeSet::from([
        InstrKind::Call,
        InstrKind::TailCall,
        InstrKind::Closure,
        InstrKind::Task,
        InstrKind::Loop,
        InstrKind::FunctionBoundary,
        InstrKind::Within,
        InstrKind::WithOwnerEvidence,
        InstrKind::GenerateStrict,
        InstrKind::GenerateLazy,
        InstrKind::Global,
        InstrKind::LoadPool,
        InstrKind::ClosureSpec,
        InstrKind::GuardInlined,
        InstrKind::TryCall,
        InstrKind::CallDirect,
        InstrKind::TailCallDirect,
    ]);

    let expected_conditional: BTreeSet<InstrKind> = BTreeSet::from([
        InstrKind::Primitive,
        InstrKind::HostService,
        InstrKind::HostIntrinsic,
        InstrKind::AsyncOp,
        InstrKind::Perform,
        InstrKind::PerformScalar,
        InstrKind::PerformUnitMemo,
    ]);

    let expected_local: BTreeSet<InstrKind> = EXPECTED_WORKER_LOCAL.iter().copied().collect();

    let mut expected_denied: BTreeMap<InstrKind, &'static str> = BTreeMap::from([
        (InstrKind::Cli, "a command-line operation"),
        (InstrKind::LocalArray, "a local array"),
        (InstrKind::Arena, "a budgeted arena"),
        (InstrKind::LayerOp, "a dynamic context or scope operation"),
        (InstrKind::RefMake, "a `Ref`"),
        (InstrKind::RefGet, "a `Ref`"),
        (InstrKind::RefSet, "a `Ref`"),
        (InstrKind::RefModify, "a `Ref`"),
        (InstrKind::RefSame, "a `Ref`"),
        (InstrKind::LazyMake, "a lazy value"),
        (InstrKind::LazyForce, "a lazy value"),
        (InstrKind::ArenaMake, "an arena"),
        (InstrKind::ArenaAlloc, "an arena"),
        (InstrKind::ArenaGet, "an arena"),
    ]);
    #[cfg(not(target_arch = "wasm32"))]
    expected_denied.insert(InstrKind::NativeFfi, "a native C FFI call");
    #[cfg(feature = "vm-plugins")]
    expected_denied.insert(InstrKind::Plugin, "an operation not audited for workers");

    let mut actual_walk = BTreeSet::new();
    let mut actual_cond = BTreeSet::new();
    let mut actual_local = BTreeSet::new();
    let mut actual_denied = BTreeMap::new();

    for &kind in ALL_KINDS {
        match kind.meta().worker {
            WorkerSafety::WalkTargets => {
                actual_walk.insert(kind);
            }
            WorkerSafety::Conditional => {
                actual_cond.insert(kind);
            }
            WorkerSafety::Local => {
                actual_local.insert(kind);
            }
            WorkerSafety::Denied(reason) => {
                actual_denied.insert(kind, reason);
            }
        }
    }

    assert_eq!(
        actual_walk, expected_walk,
        "WorkerSafety::WalkTargets drifted"
    );
    assert_eq!(
        actual_cond, expected_conditional,
        "WorkerSafety::Conditional drifted"
    );
    assert_eq!(actual_local, expected_local, "WorkerSafety::Local drifted");
    assert_eq!(
        actual_denied, expected_denied,
        "WorkerSafety::Denied drifted"
    );
}

#[test]
fn pure_instruction_set_matches_pre_refactor_snapshot() {
    let expected_pure: BTreeSet<InstrKind> = BTreeSet::from([
        InstrKind::Literal,
        InstrKind::String,
        InstrKind::Dup,
        InstrKind::Drop,
        InstrKind::Binary,
        InstrKind::Compute,
        InstrKind::Not,
        InstrKind::Neg,
        InstrKind::IntBit,
        InstrKind::Construct,
        InstrKind::DropReuse,
        InstrKind::Reuse,
        InstrKind::ReuseRecord,
        InstrKind::BoxAggregate,
        InstrKind::UnboxBorrow,
        InstrKind::UnboxConsume,
        InstrKind::Project,
        InstrKind::ProjectOwned,
        InstrKind::Record,
        InstrKind::Field,
        InstrKind::FieldSlot,
        InstrKind::Update,
        InstrKind::Match,
        InstrKind::MatchFlag,
        InstrKind::MatchBranch,
        InstrKind::Closure,
        InstrKind::ClosureSpec,
        InstrKind::Move,
        InstrKind::Jump,
        InstrKind::GuardInlined,
        InstrKind::UnpackOwned,
        InstrKind::Dictionary,
        InstrKind::Method,
        InstrKind::LoadPool,
        InstrKind::VarMake,
        InstrKind::VarGet,
        InstrKind::VarSet,
        InstrKind::ReadCell,
        InstrKind::WriteCell,
        InstrKind::UpdateCell,
        InstrKind::RefSame,
        InstrKind::SeqOpen,
        InstrKind::SeqNext,
        InstrKind::Branch,
        InstrKind::CompareBranch,
        InstrKind::ListGetBranch,
        InstrKind::StringCharCodeAtBranch,
        InstrKind::CompareOrdBranch,
        InstrKind::SeqNextBranch,
        InstrKind::SwitchTag,
        InstrKind::Return,
        InstrKind::ReturnUnit,
        InstrKind::Loop,
        InstrKind::LoopExit,
        InstrKind::Call,
        InstrKind::TailCall,
        InstrKind::CallDirect,
        InstrKind::TailCallDirect,
        InstrKind::Apply,
        InstrKind::TailApply,
        InstrKind::Global,
        InstrKind::StringPredicate,
        InstrKind::MatchFail,
    ]);

    let expected_cond: BTreeSet<InstrKind> =
        BTreeSet::from([InstrKind::HostIntrinsic, InstrKind::Primitive]);

    let actual_pure: BTreeSet<InstrKind> = ALL_KINDS
        .iter()
        .copied()
        .filter(|k| k.meta().purity == Purity::Pure)
        .collect();
    let actual_cond: BTreeSet<InstrKind> = ALL_KINDS
        .iter()
        .copied()
        .filter(|k| k.meta().purity == Purity::ConditionalIntrinsic)
        .collect();

    assert_eq!(actual_pure, expected_pure, "Purity::Pure set drifted");
    assert_eq!(
        actual_cond, expected_cond,
        "Purity::ConditionalIntrinsic set drifted"
    );
}

#[test]
fn pc_targets_and_walk_targets_agree_with_metadata() {
    for &kind in ALL_KINDS {
        let sample = kind.sample(5);
        let mut pcs = Vec::new();
        sample.for_each_pc_target(|pc| pcs.push(pc));
        let expects_pcs = matches!(
            kind.meta().control,
            ControlFlow::Branch | ControlFlow::GuardJump
        );
        assert_eq!(
            !pcs.is_empty(),
            expects_pcs,
            "{kind:?} PC target presence disagrees with ControlFlow::{:?}",
            kind.meta().control
        );

        let mut has_target_ref = matches!(sample, Instr::LoadPool { .. });
        sample.for_each_code_ref(|_| has_target_ref = true);
        sample.for_each_global_ref(|_| has_target_ref = true);
        assert_eq!(
            has_target_ref,
            kind.meta().worker == WorkerSafety::WalkTargets,
            "{kind:?} target-ref presence disagrees with WorkerSafety::{:?}",
            kind.meta().worker
        );
    }
}

#[test]
fn remap_slots_and_pcs_shifts_every_visited_operand_for_all_kinds() {
    for &kind in ALL_KINDS {
        let sample = kind.sample(5);
        let mut reads_before = Vec::new();
        let mut writes_before = Vec::new();
        let mut pcs_before = Vec::new();
        sample.for_each_read_slot(|s| reads_before.push(s));
        sample.for_each_write_slot(|s| writes_before.push(s));
        sample.for_each_pc_target(|p| pcs_before.push(p));

        if !matches!(
            sample,
            Instr::UnpackOwned { .. } | Instr::CallDirect(_) | Instr::TailCallDirect(_)
        ) {
            let expected_writes: Vec<usize> = sample.single_dst().into_iter().collect();
            assert_eq!(
                writes_before, expected_writes,
                "{kind:?} for_each_write_slot disagrees with single_dst"
            );
        }

        let remapped = sample.remap_slots_and_pcs(|s| s + 100, |p| p + 50);
        assert_eq!(remapped.kind(), kind);
        let mut reads_after = Vec::new();
        let mut writes_after = Vec::new();
        let mut pcs_after = Vec::new();
        remapped.for_each_read_slot(|s| reads_after.push(s));
        remapped.for_each_write_slot(|s| writes_after.push(s));
        remapped.for_each_pc_target(|p| pcs_after.push(p));

        assert_eq!(
            reads_after,
            reads_before.iter().map(|s| s + 100).collect::<Vec<_>>(),
            "{kind:?} read slots not remapped consistently"
        );
        assert_eq!(
            writes_after,
            writes_before.iter().map(|s| s + 100).collect::<Vec<_>>(),
            "{kind:?} write slots not remapped consistently"
        );
        assert_eq!(
            pcs_after,
            pcs_before.iter().map(|p| p + 50).collect::<Vec<_>>(),
            "{kind:?} PC targets not remapped consistently"
        );

        let mut in_place = sample.clone();
        in_place.remap_pc_targets_in_place(|p| p + 50);
        let mut pcs_in_place = Vec::new();
        in_place.for_each_pc_target(|p| pcs_in_place.push(p));
        assert_eq!(
            pcs_in_place, pcs_after,
            "{kind:?} remap_pc_targets_in_place disagrees with remap_slots_and_pcs"
        );
    }
}

#[test]
fn closure_spec_zero_hit_pc_sentinel_is_preserved() {
    let sample = InstrKind::ClosureSpec.sample(0);
    let mut pcs = Vec::new();
    sample.for_each_pc_target(|p| pcs.push(p));
    assert!(
        pcs.is_empty(),
        "ClosureSpec hit_pc == 0 must not be visited"
    );

    let remapped = sample.remap_slots_and_pcs(|s| s + 10, |p| p + 50);
    let mut remapped_pcs = Vec::new();
    remapped.for_each_pc_target(|p| remapped_pcs.push(p));
    assert!(
        remapped_pcs.is_empty(),
        "ClosureSpec hit_pc == 0 must stay 0"
    );
}

#[test]
fn opcode_table_and_visitors_have_zero_wildcard_arms() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    for file in [
        "opcode_meta.rs",
        "opcode_visit.rs",
        "opcode_pc.rs",
        "opcode_refs.rs",
        "opcode_remap.rs",
        "opcode_sample.rs",
    ] {
        let src = fs::read_to_string(dir.join(file)).expect("read opcode module");
        assert!(
            !src.contains("_ =>"),
            "{file} must not contain `_ =>` wildcard match arms"
        );
    }
}
