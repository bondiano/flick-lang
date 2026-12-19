//! Exhaustive sample instruction constructor keyed by [`InstrKind`].
//!
//! Shared by bytecode fuzzing (`sandbox::bytecode_fuzz`), Lean constructor
//! parity tests (`lean_cert_tests`), and opcode-table invariant tests. Every
//! [`InstrKind`] variant is matched explicitly with no wildcard arm.

use flick_core::ir::memory::{
    ArenaIntrinsic, AsyncIntrinsic, CliIntrinsic, HostServiceIntrinsic, Intrinsic, LayerIntrinsic,
    ListCallbackIntrinsic, LocalArrayIntrinsic, ValueRep,
};
use flick_core::ir::{BinOp, Pat};
use flick_core::numeric::Num;
use flick_core::types::OpClass;

use super::opcode::{
    ClosureSpecOp, CompiledHandlerOp, DirectCallOp, Immediate, Instr, TryCallOp, ValueSource,
};
use super::opcode_meta::InstrKind;

impl InstrKind {
    /// Builds a sample [`Instr`] for this kind.
    ///
    /// When `seed == 0`, table indices (`code`, `global`, `tag`, `field`,
    /// `loop_id`, `op_id`, `pool_id`) are `0` so the sample renders cleanly
    /// against minimal 1-entry test images (e.g. `lean_cert_tests`).
    /// When `seed > 0`, slots, PCs, arities, and table indices vary with `seed`
    /// for bytecode verifier fuzzing.
    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive sample constructor over every InstrKind"
    )]
    pub fn sample(self, seed: usize) -> Instr {
        let fuzz = seed != 0;
        let dst = if fuzz { seed % 8 } else { 0 };
        let s1 = if fuzz { seed.wrapping_add(1) % 16 } else { 1 };
        let s2 = if fuzz { seed.wrapping_add(2) % 16 } else { 2 };
        let s3 = if fuzz { seed.wrapping_add(3) % 16 } else { 3 };
        let idx = |modulus: usize| if fuzz { seed % modulus } else { 0 };
        let pc1 = if fuzz { seed % 32 } else { 2 };
        let pc2 = if fuzz { seed.wrapping_add(1) % 32 } else { 3 };
        let pat = || Box::new(Pat::Wild);
        let vs1 = ValueSource::Slot(s1);
        let vs2 = ValueSource::Cell(s2);
        let args_var = || {
            if fuzz { vec![s1; seed % 5] } else { vec![s1] }
        };
        let args_zero_or_fuzz = || {
            if fuzz { vec![s1; seed % 5] } else { Vec::new() }
        };

        match self {
            Self::Literal => Instr::Literal {
                dst,
                value: Immediate::Int(-1),
            },
            Self::String => Instr::String {
                dst,
                value: "s".into(),
            },
            Self::BigInt => Instr::BigInt {
                dst,
                value: "1".into(),
            },
            Self::Label => Instr::Label {
                dst,
                value: "a".into(),
            },
            Self::ServiceTag => Instr::ServiceTag {
                dst,
                key: "k".into(),
            },
            Self::ReadOwnerEvidence => Instr::ReadOwnerEvidence { dst },
            Self::Dup => Instr::Dup { src: s1, dst },
            Self::Drop => Instr::Drop { src: s1 },
            Self::Binary => Instr::Binary {
                dst,
                op: BinOp::Concat,
                left: s1,
                right: s2,
            },
            Self::Compute => Instr::Compute {
                dst,
                op: BinOp::Concat,
                left: vs1,
                right: vs2,
            },
            Self::Not => Instr::Not { dst, src: s1 },
            Self::Neg => Instr::Neg {
                dst,
                num: Num::Int,
                src: s1,
            },
            Self::IntBit => Instr::IntBit {
                dst,
                op: super::opcode::BitOp::BitAnd,
                left: ValueSource::Slot(s1),
                right: Some(ValueSource::Slot(s2)),
            },
            Self::Primitive => Instr::Primitive {
                dst,
                kind: Intrinsic::StringLength,
                args: args_var(),
            },
            Self::StringPredicate => Instr::StringPredicate {
                dst,
                kind: Intrinsic::StringIncludes,
                needle: s1,
                subject: s2,
            },
            Self::HostIntrinsic => Instr::HostIntrinsic {
                dst,
                kind: Intrinsic::Show,
                src: s1,
            },
            Self::HostService => Instr::HostService {
                dst,
                op: HostServiceIntrinsic::FileOpen,
                args: args_var(),
            },
            Self::Cli => Instr::Cli {
                dst,
                op: CliIntrinsic::Command,
                args: args_var(),
            },
            Self::ListSortBy => Instr::ListSortBy {
                dst,
                cmp: s1,
                list: s2,
            },
            Self::ListCb => Instr::ListCb {
                dst,
                op: ListCallbackIntrinsic::MapIndexed,
                args: args_var(),
            },
            #[cfg(not(target_arch = "wasm32"))]
            Self::NativeFfi => Instr::NativeFfi {
                dst,
                call: idx(16),
                args: args_var(),
            },
            #[cfg(feature = "vm-plugins")]
            Self::Plugin => Instr::Plugin {
                dst,
                plugin: "p".into(),
                name: "f".into(),
                intrinsic: false,
                args: args_var(),
            },
            Self::Construct => Instr::Construct {
                dst,
                tag: idx(16),
                fields: vec![s1],
                dicts: Vec::new(),
                rep: ValueRep::Cell,
                layout: None,
            },
            Self::DropReuse => Instr::DropReuse { dst, object: s1 },
            Self::Reuse => Instr::Reuse {
                dst,
                object: s1,
                tag: idx(16),
                fields: args_zero_or_fuzz(),
                dicts: Vec::new(),
                layout: None,
            },
            Self::ReuseRecord => Instr::ReuseRecord {
                dst,
                object: s1,
                fields: vec![("x".into(), s2)],
            },
            Self::BoxAggregate => Instr::BoxAggregate {
                dst,
                value: s1,
                layout: None,
            },
            Self::UnboxBorrow => Instr::UnboxBorrow { dst, object: s1 },
            Self::UnboxConsume => Instr::UnboxConsume { dst, object: s1 },
            Self::Project => Instr::Project {
                dst,
                object: s1,
                field: idx(8),
            },
            Self::ProjectOwned => Instr::ProjectOwned {
                dst,
                object: s1,
                field: idx(8),
            },
            Self::Record => Instr::Record {
                dst,
                fields: vec![("x".into(), s1)],
            },
            Self::Field => Instr::Field {
                site: idx(8),
                dst,
                object: s1,
                field: "x".into(),
            },
            Self::FieldSlot => Instr::FieldSlot {
                dst,
                object: s1,
                field: "x".into(),
                slot: 0,
            },
            Self::Update => Instr::Update {
                dst,
                object: s1,
                labels: vec!["x".into()],
                values: vec![s2],
            },
            Self::Match => Instr::Match {
                dst,
                object: s1,
                pattern: pat(),
            },
            Self::MatchFlag => Instr::MatchFlag {
                dst,
                object: s1,
                pattern: pat(),
            },
            Self::MatchBranch => Instr::MatchBranch {
                object: s1,
                pattern: pat(),
                then_pc: pc1,
                else_pc: pc2,
            },
            Self::Closure => Instr::Closure {
                dst,
                code: idx(16),
                captures: args_zero_or_fuzz(),
            },
            Self::ClosureSpec => Instr::ClosureSpec(Box::new(ClosureSpecOp {
                dst,
                base_code: idx(16),
                spec_code: idx(16),
                captures: vec![s1],
                guard_globals: vec![(idx(16), idx(16))],
                kept_captures: vec![0],
                hoisted: vec![(0, idx(16))],
                hit_pc: if fuzz { pc1 } else { 0 },
            })),
            Self::Apply => Instr::Apply {
                dst,
                function: s1,
                argument: s2,
            },
            Self::TailApply => Instr::TailApply {
                dst,
                function: s1,
                argument: s2,
            },
            Self::Call => Instr::Call {
                dst,
                code: idx(16),
                args: args_zero_or_fuzz(),
            },
            Self::TailCall => Instr::TailCall {
                dst,
                code: idx(16),
                args: if fuzz {
                    vec![0; (seed % 12) + 1]
                } else {
                    Vec::new()
                },
            },
            Self::Global => Instr::Global {
                dst,
                global: idx(16),
            },
            Self::Dictionary => Instr::Dictionary {
                dst,
                entries: vec![(idx(16), s1, true)],
            },
            Self::Method => Instr::Method {
                dst,
                dictionary: s1,
                field: idx(16),
            },
            Self::Structure => Instr::Structure {
                dst,
                object: s1,
                expected: 2,
            },
            Self::LoadPool => Instr::LoadPool {
                dst,
                pool_id: idx(16),
                hit_pc: pc1,
            },
            Self::VarMake => Instr::VarMake { dst, src: s1 },
            Self::VarGet => Instr::VarGet { dst, var: s1 },
            Self::VarSet => Instr::VarSet {
                dst,
                var: s1,
                value: s2,
            },
            Self::ReadCell => Instr::ReadCell { dst, var: s1 },
            Self::WriteCell => Instr::WriteCell { var: s1, value: s2 },
            Self::UpdateCell => Instr::UpdateCell {
                var: s1,
                op: BinOp::Concat,
                right: if fuzz {
                    vs2
                } else {
                    ValueSource::Immediate(Immediate::Unit)
                },
            },
            Self::Loop => Instr::Loop {
                dst,
                id: idx(16),
                code: idx(16),
                args: args_zero_or_fuzz(),
            },
            Self::LoopExit => Instr::LoopExit {
                id: idx(16),
                value: Some(s1),
            },
            Self::FunctionBoundary => Instr::FunctionBoundary {
                dst,
                code: idx(16),
                args: args_zero_or_fuzz(),
            },
            Self::UnwrapOption => Instr::UnwrapOption { dst, option: s1 },
            Self::Try => Instr::Try {
                dst,
                body: s1,
                selector: s2,
            },
            Self::Handle => Instr::Handle {
                dst,
                body: s1,
                operations: vec![CompiledHandlerOp {
                    op_id: idx(16),
                    class: OpClass::Control,
                    dicts: if fuzz { seed } else { 0 },
                    arity: if fuzz { usize::MAX } else { 1 },
                    function: s2,
                }],
                ret: fuzz.then_some(s1),
                errors: Some(s3),
            },
            Self::Perform => Instr::Perform {
                dst,
                op_id: idx(16),
                dicts: if fuzz { vec![s1] } else { Vec::new() },
                args: vec![s1],
            },
            Self::ScopeRun => Instr::ScopeRun { dst, body: s1 },
            Self::ScopeCurrent => Instr::ScopeCurrent { dst, unit: s1 },
            Self::ScopeAddFinalizer => Instr::ScopeAddFinalizer { dst, task: s1 },
            Self::ScopeAddFinalizerExit => Instr::ScopeAddFinalizerExit { dst, func: s1 },
            Self::ScopeAddClose => Instr::ScopeAddClose { dst, func: s1 },
            Self::AcquireRelease => Instr::AcquireRelease {
                dst,
                acquire: s1,
                release: s2,
            },
            Self::Bracket => Instr::Bracket {
                dst,
                acquire: s1,
                use_fn: s2,
                release: s3,
            },
            Self::Uninterruptible => Instr::Uninterruptible { dst, task: s1 },
            Self::Task => Instr::Task {
                dst,
                code: idx(16),
                captures: args_zero_or_fuzz(),
            },
            Self::Await => Instr::Await { dst, task: s1 },
            Self::Within => Instr::Within {
                dst,
                owner: s1,
                code: idx(16),
                args: args_zero_or_fuzz(),
            },
            Self::WithOwnerEvidence => Instr::WithOwnerEvidence {
                dst,
                owner: s1,
                code: idx(16),
                args: args_zero_or_fuzz(),
            },
            Self::GenerateStrict => Instr::GenerateStrict {
                dst,
                code: idx(16),
                args: args_zero_or_fuzz(),
            },
            Self::GenerateLazy => Instr::GenerateLazy {
                dst,
                code: idx(16),
                captures: args_zero_or_fuzz(),
                limit: fuzz.then_some(s1),
            },
            Self::Yield => Instr::Yield { dst, value: s1 },
            Self::SeqOpen => Instr::SeqOpen { dst, source: s1 },
            Self::SeqNext => Instr::SeqNext { dst, iterator: s1 },
            Self::SeqOfList => Instr::SeqOfList { dst, list: s1 },
            Self::SeqToList => Instr::SeqToList { dst, seq: s1 },
            Self::RefMake => Instr::RefMake { dst, src: s1 },
            Self::RefGet => Instr::RefGet { dst, cell: s1 },
            Self::RefSet => Instr::RefSet {
                dst,
                cell: s1,
                value: s2,
            },
            Self::RefModify => Instr::RefModify {
                dst,
                cell: s1,
                func: s2,
            },
            Self::RefSame => Instr::RefSame {
                dst,
                left: s1,
                right: s2,
            },
            Self::ArenaMake => Instr::ArenaMake { dst, unit: s1 },
            Self::ArenaAlloc => Instr::ArenaAlloc {
                dst,
                arena: s1,
                value: s2,
            },
            Self::ArenaGet => Instr::ArenaGet { dst, view: s1 },
            Self::LazyMake => Instr::LazyMake {
                dst,
                task: s1,
                local: true,
            },
            Self::LazyForce => Instr::LazyForce { dst, lazy: s1 },
            Self::EffectExit => Instr::EffectExit { dst, task: s1 },
            Self::EffectCatchDefect => Instr::EffectCatchDefect {
                dst,
                handler: s1,
                task: s2,
            },
            Self::LayerSucceed => Instr::LayerSucceed {
                dst,
                tag: s1,
                implementation: s2,
            },
            Self::LayerMerge => Instr::LayerMerge {
                dst,
                left: s1,
                right: s2,
            },
            Self::LayerRun => Instr::LayerRun {
                dst,
                layer: s1,
                body: s2,
            },
            Self::AsyncOp => Instr::AsyncOp {
                dst,
                op: AsyncIntrinsic::FiberSpawn,
                args: args_var(),
            },
            Self::LocalArray => Instr::LocalArray {
                dst,
                op: LocalArrayIntrinsic::Store,
                args: vec![s1, s2, s3],
            },
            Self::Arena => Instr::Arena {
                dst,
                op: ArenaIntrinsic::Write,
                args: vec![s1, s2, s3],
            },
            Self::LayerOp => Instr::LayerOp {
                dst,
                op: LayerIntrinsic::ContextEmpty,
                args: args_zero_or_fuzz(),
            },
            Self::Recovery => Instr::Recovery {
                dst,
                selected: fuzz.then_some(s1),
            },
            Self::FromResult => Instr::FromResult { dst, src: s1 },
            Self::Raise => Instr::Raise { src: s1 },
            Self::Die => Instr::Die { src: s1 },
            Self::FailureRethrow => Instr::FailureRethrow { src: s1 },
            Self::MatchFail => Instr::MatchFail,
            Self::Return => Instr::Return { value: s1 },
            Self::ReturnUnit => Instr::ReturnUnit,
            Self::Branch => Instr::Branch {
                condition: s1,
                then_pc: pc1,
                else_pc: pc2,
            },
            Self::CompareBranch => Instr::CompareBranch {
                op: BinOp::Lt,
                left: vs1,
                right: if fuzz { vs2 } else { vs1 },
                then_pc: pc1,
                else_pc: pc2,
            },
            Self::Move => Instr::Move { dst, src: s1 },
            Self::Jump => Instr::Jump { target: pc1 },
            Self::GuardInlined => Instr::GuardInlined {
                callee: Some((dst, idx(16))),
                miss_pc: pc1,
            },
            Self::UnpackOwned => Instr::UnpackOwned {
                object: s1,
                reuse_dst: fuzz.then_some(s2),
                dsts: vec![(0, dst)],
                hit_pc: pc1,
            },
            Self::PerformScalar => Instr::PerformScalar {
                dst,
                op_id: idx(16),
                arg: s1,
            },
            Self::TryCall => Instr::TryCall(Box::new(TryCallOp {
                dst,
                body_code: idx(16),
                callee_code: idx(16),
                callee_captures: None,
                guard_globals: vec![(idx(16), idx(16))],
                args: vec![s1],
                sel_code: idx(16),
                sel_captures: if fuzz { vec![s2] } else { Vec::new() },
                hit_pc: pc1,
            })),
            Self::PerformUnitMemo => Instr::PerformUnitMemo {
                dst,
                op_id: idx(16),
                unit: s1,
            },
            Self::CallDirect => Instr::CallDirect(Box::new(DirectCallOp {
                dsts: vec![dst],
                code: idx(16),
                args: vec![s1],
                guard_globals: vec![(idx(16), idx(16))],
                hit_pc: pc1,
            })),
            Self::TailCallDirect => Instr::TailCallDirect(Box::new(DirectCallOp {
                dsts: vec![dst],
                code: idx(16),
                args: vec![s1],
                guard_globals: vec![(idx(16), idx(16))],
                hit_pc: pc1,
            })),
            Self::ReturnMulti => Instr::ReturnMulti {
                values: vec![s1, s2],
            },
            Self::ListGetBranch => Instr::ListGetBranch {
                dst: fuzz.then_some(dst),
                index: s1,
                list: s2,
                some_pc: pc1,
                none_pc: pc2,
            },
            Self::StringCharCodeAtBranch => Instr::StringCharCodeAtBranch {
                dst: fuzz.then_some(dst),
                index: s1,
                string: s2,
                some_pc: pc1,
                none_pc: pc2,
            },
            Self::CompareOrdBranch => Instr::CompareOrdBranch {
                left: s1,
                right: s2,
                lt_pc: pc1,
                eq_pc: pc2,
                gt_pc: pc1,
            },
            Self::SeqNextBranch => Instr::SeqNextBranch {
                dst: fuzz.then_some(dst),
                iterator: s1,
                some_pc: pc1,
                none_pc: pc2,
                fallback_pc: pc1,
            },
        }
    }
}
