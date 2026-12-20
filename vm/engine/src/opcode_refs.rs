//! Exhaustive discriminant, function-code, and global-index visitors for [`Instr`].
//!
//! Every match lists every [`Instr`] variant explicitly with no wildcard arm so
//! adding a new instruction forces updating its discriminant and reference visitors.

use super::opcode::Instr;
use super::opcode_meta::InstrKind;

impl Instr {
    /// Returns the 1-to-1 [`InstrKind`] discriminant for this instruction.
    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive match over every Instr variant"
    )]
    pub const fn kind(&self) -> InstrKind {
        match self {
            Self::Literal { .. } => InstrKind::Literal,
            Self::String { .. } => InstrKind::String,
            Self::BigInt { .. } => InstrKind::BigInt,
            Self::Label { .. } => InstrKind::Label,
            Self::ServiceTag { .. } => InstrKind::ServiceTag,
            Self::ReadOwnerEvidence { .. } => InstrKind::ReadOwnerEvidence,
            Self::Dup { .. } => InstrKind::Dup,
            Self::Drop { .. } => InstrKind::Drop,
            Self::Binary { .. } => InstrKind::Binary,
            Self::Compute { .. } => InstrKind::Compute,
            Self::Not { .. } => InstrKind::Not,
            Self::Neg { .. } => InstrKind::Neg,
            Self::IntBit { .. } => InstrKind::IntBit,
            Self::Primitive { .. } => InstrKind::Primitive,
            Self::StringPredicate { .. } => InstrKind::StringPredicate,
            Self::HostIntrinsic { .. } => InstrKind::HostIntrinsic,
            Self::HostService { .. } => InstrKind::HostService,
            Self::Cli { .. } => InstrKind::Cli,
            Self::ListSortBy { .. } => InstrKind::ListSortBy,
            Self::ListCb { .. } => InstrKind::ListCb,
            #[cfg(not(target_arch = "wasm32"))]
            Self::NativeFfi { .. } => InstrKind::NativeFfi,
            #[cfg(feature = "vm-plugins")]
            Self::Plugin { .. } => InstrKind::Plugin,
            Self::Construct { .. } => InstrKind::Construct,
            Self::DropReuse { .. } => InstrKind::DropReuse,
            Self::Reuse { .. } => InstrKind::Reuse,
            Self::ReuseRecord { .. } => InstrKind::ReuseRecord,
            Self::BoxAggregate { .. } => InstrKind::BoxAggregate,
            Self::UnboxBorrow { .. } => InstrKind::UnboxBorrow,
            Self::UnboxConsume { .. } => InstrKind::UnboxConsume,
            Self::Project { .. } => InstrKind::Project,
            Self::ProjectOwned { .. } => InstrKind::ProjectOwned,
            Self::Record { .. } => InstrKind::Record,
            Self::Field { .. } => InstrKind::Field,
            Self::FieldSlot { .. } => InstrKind::FieldSlot,
            Self::Update { .. } => InstrKind::Update,
            Self::Match { .. } => InstrKind::Match,
            Self::MatchFlag { .. } => InstrKind::MatchFlag,
            Self::MatchBranch { .. } => InstrKind::MatchBranch,
            Self::Closure { .. } => InstrKind::Closure,
            Self::ClosureSpec(_) => InstrKind::ClosureSpec,
            Self::Apply { .. } => InstrKind::Apply,
            Self::TailApply { .. } => InstrKind::TailApply,
            Self::Call { .. } => InstrKind::Call,
            Self::TailCall { .. } => InstrKind::TailCall,
            Self::Global { .. } => InstrKind::Global,
            Self::Dictionary { .. } => InstrKind::Dictionary,
            Self::Method { .. } => InstrKind::Method,
            Self::Structure { .. } => InstrKind::Structure,
            Self::LoadPool { .. } => InstrKind::LoadPool,
            Self::VarMake { .. } => InstrKind::VarMake,
            Self::VarGet { .. } => InstrKind::VarGet,
            Self::VarSet { .. } => InstrKind::VarSet,
            Self::ReadCell { .. } => InstrKind::ReadCell,
            Self::WriteCell { .. } => InstrKind::WriteCell,
            Self::UpdateCell { .. } => InstrKind::UpdateCell,
            Self::Loop { .. } => InstrKind::Loop,
            Self::LoopExit { .. } => InstrKind::LoopExit,
            Self::FunctionBoundary { .. } => InstrKind::FunctionBoundary,
            Self::UnwrapOption { .. } => InstrKind::UnwrapOption,
            Self::Try { .. } => InstrKind::Try,
            Self::Handle { .. } => InstrKind::Handle,
            Self::Perform { .. } => InstrKind::Perform,
            Self::ScopeRun { .. } => InstrKind::ScopeRun,
            Self::ScopeCurrent { .. } => InstrKind::ScopeCurrent,
            Self::ScopeAddFinalizer { .. } => InstrKind::ScopeAddFinalizer,
            Self::ScopeAddFinalizerExit { .. } => InstrKind::ScopeAddFinalizerExit,
            Self::ScopeAddClose { .. } => InstrKind::ScopeAddClose,
            Self::AcquireRelease { .. } => InstrKind::AcquireRelease,
            Self::Bracket { .. } => InstrKind::Bracket,
            Self::Uninterruptible { .. } => InstrKind::Uninterruptible,
            Self::Task { .. } => InstrKind::Task,
            Self::Await { .. } => InstrKind::Await,
            Self::Within { .. } => InstrKind::Within,
            Self::WithOwnerEvidence { .. } => InstrKind::WithOwnerEvidence,
            Self::GenerateStrict { .. } => InstrKind::GenerateStrict,
            Self::GenerateLazy { .. } => InstrKind::GenerateLazy,
            Self::Yield { .. } => InstrKind::Yield,
            Self::SeqOpen { .. } => InstrKind::SeqOpen,
            Self::SeqNext { .. } => InstrKind::SeqNext,
            Self::SeqOfList { .. } => InstrKind::SeqOfList,
            Self::SeqToList { .. } => InstrKind::SeqToList,
            Self::RefMake { .. } => InstrKind::RefMake,
            Self::RefGet { .. } => InstrKind::RefGet,
            Self::RefSet { .. } => InstrKind::RefSet,
            Self::RefModify { .. } => InstrKind::RefModify,
            Self::RefSame { .. } => InstrKind::RefSame,
            Self::ArenaMake { .. } => InstrKind::ArenaMake,
            Self::ArenaAlloc { .. } => InstrKind::ArenaAlloc,
            Self::ArenaGet { .. } => InstrKind::ArenaGet,
            Self::LazyMake { .. } => InstrKind::LazyMake,
            Self::LazyForce { .. } => InstrKind::LazyForce,
            Self::EffectExit { .. } => InstrKind::EffectExit,
            Self::EffectCatchDefect { .. } => InstrKind::EffectCatchDefect,
            Self::LayerSucceed { .. } => InstrKind::LayerSucceed,
            Self::LayerMerge { .. } => InstrKind::LayerMerge,
            Self::LayerRun { .. } => InstrKind::LayerRun,
            Self::AsyncOp { .. } => InstrKind::AsyncOp,
            Self::LocalArray { .. } => InstrKind::LocalArray,
            Self::Arena { .. } => InstrKind::Arena,
            Self::LayerOp { .. } => InstrKind::LayerOp,
            Self::Recovery { .. } => InstrKind::Recovery,
            Self::FromResult { .. } => InstrKind::FromResult,
            Self::Raise { .. } => InstrKind::Raise,
            Self::Die { .. } => InstrKind::Die,
            Self::FailureRethrow { .. } => InstrKind::FailureRethrow,
            Self::MatchFail => InstrKind::MatchFail,
            Self::Return { .. } => InstrKind::Return,
            Self::ReturnUnit => InstrKind::ReturnUnit,
            Self::Branch { .. } => InstrKind::Branch,
            Self::CompareBranch { .. } => InstrKind::CompareBranch,
            Self::Move { .. } => InstrKind::Move,
            Self::Jump { .. } => InstrKind::Jump,
            Self::GuardInlined { .. } => InstrKind::GuardInlined,
            Self::UnpackOwned { .. } => InstrKind::UnpackOwned,
            Self::PerformScalar { .. } => InstrKind::PerformScalar,
            Self::TryCall(_) => InstrKind::TryCall,
            Self::PerformUnitMemo { .. } => InstrKind::PerformUnitMemo,
            Self::CallDirect(_) => InstrKind::CallDirect,
            Self::TailCallDirect(_) => InstrKind::TailCallDirect,
            Self::ReturnMulti { .. } => InstrKind::ReturnMulti,
            Self::ListGetBranch { .. } => InstrKind::ListGetBranch,
            Self::StringCharCodeAtBranch { .. } => InstrKind::StringCharCodeAtBranch,
            Self::CompareOrdBranch { .. } => InstrKind::CompareOrdBranch,
            Self::SeqNextBranch { .. } => InstrKind::SeqNextBranch,
            Self::HamtGetBranch { .. } => InstrKind::HamtGetBranch,
            Self::SwitchTag(_) => InstrKind::SwitchTag,
        }
    }

    /// Invokes `f` for every compiled function code index referenced directly by
    /// this instruction.
    pub fn for_each_code_ref(&self, mut f: impl FnMut(usize)) {
        self.for_each_code_ref_dyn(&mut f);
    }

    #[cfg_attr(target_arch = "wasm32", inline(never))]
    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive match over every Instr variant"
    )]
    fn for_each_code_ref_dyn(&self, f: &mut dyn FnMut(usize)) {
        match self {
            Self::Call { code, .. }
            | Self::TailCall { code, .. }
            | Self::Closure { code, .. }
            | Self::Task { code, .. }
            | Self::Loop { code, .. }
            | Self::FunctionBoundary { code, .. }
            | Self::Within { code, .. }
            | Self::WithOwnerEvidence { code, .. }
            | Self::GenerateStrict { code, .. }
            | Self::GenerateLazy { code, .. } => f(*code),
            Self::ClosureSpec(op) => {
                f(op.base_code);
                f(op.spec_code);
            }
            Self::GuardInlined { callee, .. } => {
                if let Some((_, expected_code)) = callee {
                    f(*expected_code);
                }
            }
            Self::TryCall(op) => {
                f(op.body_code);
                f(op.callee_code);
                f(op.sel_code);
            }
            Self::CallDirect(op) | Self::TailCallDirect(op) => {
                f(op.code);
            }
            Self::Literal { .. }
            | Self::String { .. }
            | Self::BigInt { .. }
            | Self::Label { .. }
            | Self::ServiceTag { .. }
            | Self::ReadOwnerEvidence { .. }
            | Self::Dup { .. }
            | Self::Drop { .. }
            | Self::Binary { .. }
            | Self::Compute { .. }
            | Self::Not { .. }
            | Self::Neg { .. }
            | Self::IntBit { .. }
            | Self::Primitive { .. }
            | Self::StringPredicate { .. }
            | Self::HostIntrinsic { .. }
            | Self::HostService { .. }
            | Self::Cli { .. }
            | Self::ListSortBy { .. }
            | Self::ListCb { .. }
            | Self::Construct { .. }
            | Self::DropReuse { .. }
            | Self::Reuse { .. }
            | Self::ReuseRecord { .. }
            | Self::BoxAggregate { .. }
            | Self::UnboxBorrow { .. }
            | Self::UnboxConsume { .. }
            | Self::Project { .. }
            | Self::ProjectOwned { .. }
            | Self::Record { .. }
            | Self::Field { .. }
            | Self::FieldSlot { .. }
            | Self::Update { .. }
            | Self::Match { .. }
            | Self::MatchFlag { .. }
            | Self::MatchBranch { .. }
            | Self::Apply { .. }
            | Self::TailApply { .. }
            | Self::Global { .. }
            | Self::Dictionary { .. }
            | Self::Method { .. }
            | Self::Structure { .. }
            | Self::LoadPool { .. }
            | Self::VarMake { .. }
            | Self::VarGet { .. }
            | Self::VarSet { .. }
            | Self::ReadCell { .. }
            | Self::WriteCell { .. }
            | Self::UpdateCell { .. }
            | Self::LoopExit { .. }
            | Self::UnwrapOption { .. }
            | Self::Try { .. }
            | Self::Handle { .. }
            | Self::Perform { .. }
            | Self::ScopeRun { .. }
            | Self::ScopeCurrent { .. }
            | Self::ScopeAddFinalizer { .. }
            | Self::ScopeAddFinalizerExit { .. }
            | Self::ScopeAddClose { .. }
            | Self::AcquireRelease { .. }
            | Self::Bracket { .. }
            | Self::Uninterruptible { .. }
            | Self::Await { .. }
            | Self::Yield { .. }
            | Self::SeqOpen { .. }
            | Self::SeqNext { .. }
            | Self::SeqOfList { .. }
            | Self::SeqToList { .. }
            | Self::RefMake { .. }
            | Self::RefGet { .. }
            | Self::RefSet { .. }
            | Self::RefModify { .. }
            | Self::RefSame { .. }
            | Self::ArenaMake { .. }
            | Self::ArenaAlloc { .. }
            | Self::ArenaGet { .. }
            | Self::LazyMake { .. }
            | Self::LazyForce { .. }
            | Self::EffectExit { .. }
            | Self::EffectCatchDefect { .. }
            | Self::LayerSucceed { .. }
            | Self::LayerMerge { .. }
            | Self::LayerRun { .. }
            | Self::AsyncOp { .. }
            | Self::LocalArray { .. }
            | Self::Arena { .. }
            | Self::LayerOp { .. }
            | Self::Recovery { .. }
            | Self::FromResult { .. }
            | Self::Raise { .. }
            | Self::Die { .. }
            | Self::FailureRethrow { .. }
            | Self::MatchFail
            | Self::Return { .. }
            | Self::ReturnUnit
            | Self::ReturnMulti { .. }
            | Self::Branch { .. }
            | Self::CompareBranch { .. }
            | Self::ListGetBranch { .. }
            | Self::StringCharCodeAtBranch { .. }
            | Self::CompareOrdBranch { .. }
            | Self::SeqNextBranch { .. }
            | Self::HamtGetBranch { .. }
            | Self::SwitchTag(_)
            | Self::Move { .. }
            | Self::Jump { .. }
            | Self::UnpackOwned { .. }
            | Self::PerformScalar { .. }
            | Self::PerformUnitMemo { .. } => {}
            #[cfg(not(target_arch = "wasm32"))]
            Self::NativeFfi { .. } => {}
            #[cfg(feature = "vm-plugins")]
            Self::Plugin { .. } => {}
        }
    }

    /// Invokes `f` for every global index referenced directly by this instruction
    /// (including guard globals on specialized instructions).
    pub fn for_each_global_ref(&self, mut f: impl FnMut(usize)) {
        self.for_each_global_ref_dyn(&mut f);
    }

    #[cfg_attr(target_arch = "wasm32", inline(never))]
    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive match over every Instr variant"
    )]
    fn for_each_global_ref_dyn(&self, f: &mut dyn FnMut(usize)) {
        match self {
            Self::Global { global, .. } => f(*global),
            Self::ClosureSpec(op) => {
                for &(g_idx, _) in &op.guard_globals {
                    f(g_idx);
                }
            }
            Self::TryCall(op) => {
                for &(g_idx, _) in &op.guard_globals {
                    f(g_idx);
                }
            }
            Self::CallDirect(op) | Self::TailCallDirect(op) => {
                for &(g_idx, _) in &op.guard_globals {
                    f(g_idx);
                }
            }
            Self::Literal { .. }
            | Self::String { .. }
            | Self::BigInt { .. }
            | Self::Label { .. }
            | Self::ServiceTag { .. }
            | Self::ReadOwnerEvidence { .. }
            | Self::Dup { .. }
            | Self::Drop { .. }
            | Self::Binary { .. }
            | Self::Compute { .. }
            | Self::Not { .. }
            | Self::Neg { .. }
            | Self::IntBit { .. }
            | Self::Primitive { .. }
            | Self::StringPredicate { .. }
            | Self::HostIntrinsic { .. }
            | Self::HostService { .. }
            | Self::Cli { .. }
            | Self::ListSortBy { .. }
            | Self::ListCb { .. }
            | Self::Construct { .. }
            | Self::DropReuse { .. }
            | Self::Reuse { .. }
            | Self::ReuseRecord { .. }
            | Self::BoxAggregate { .. }
            | Self::UnboxBorrow { .. }
            | Self::UnboxConsume { .. }
            | Self::Project { .. }
            | Self::ProjectOwned { .. }
            | Self::Record { .. }
            | Self::Field { .. }
            | Self::FieldSlot { .. }
            | Self::Update { .. }
            | Self::Match { .. }
            | Self::MatchFlag { .. }
            | Self::MatchBranch { .. }
            | Self::Closure { .. }
            | Self::Apply { .. }
            | Self::TailApply { .. }
            | Self::Call { .. }
            | Self::TailCall { .. }
            | Self::Dictionary { .. }
            | Self::Method { .. }
            | Self::Structure { .. }
            | Self::LoadPool { .. }
            | Self::VarMake { .. }
            | Self::VarGet { .. }
            | Self::VarSet { .. }
            | Self::ReadCell { .. }
            | Self::WriteCell { .. }
            | Self::UpdateCell { .. }
            | Self::Loop { .. }
            | Self::LoopExit { .. }
            | Self::FunctionBoundary { .. }
            | Self::UnwrapOption { .. }
            | Self::Try { .. }
            | Self::Handle { .. }
            | Self::Perform { .. }
            | Self::ScopeRun { .. }
            | Self::ScopeCurrent { .. }
            | Self::ScopeAddFinalizer { .. }
            | Self::ScopeAddFinalizerExit { .. }
            | Self::ScopeAddClose { .. }
            | Self::AcquireRelease { .. }
            | Self::Bracket { .. }
            | Self::Uninterruptible { .. }
            | Self::Task { .. }
            | Self::Await { .. }
            | Self::Within { .. }
            | Self::WithOwnerEvidence { .. }
            | Self::GenerateStrict { .. }
            | Self::GenerateLazy { .. }
            | Self::Yield { .. }
            | Self::SeqOpen { .. }
            | Self::SeqNext { .. }
            | Self::SeqOfList { .. }
            | Self::SeqToList { .. }
            | Self::RefMake { .. }
            | Self::RefGet { .. }
            | Self::RefSet { .. }
            | Self::RefModify { .. }
            | Self::RefSame { .. }
            | Self::ArenaMake { .. }
            | Self::ArenaAlloc { .. }
            | Self::ArenaGet { .. }
            | Self::LazyMake { .. }
            | Self::LazyForce { .. }
            | Self::EffectExit { .. }
            | Self::EffectCatchDefect { .. }
            | Self::LayerSucceed { .. }
            | Self::LayerMerge { .. }
            | Self::LayerRun { .. }
            | Self::AsyncOp { .. }
            | Self::LocalArray { .. }
            | Self::Arena { .. }
            | Self::LayerOp { .. }
            | Self::Recovery { .. }
            | Self::FromResult { .. }
            | Self::Raise { .. }
            | Self::Die { .. }
            | Self::FailureRethrow { .. }
            | Self::MatchFail
            | Self::Return { .. }
            | Self::ReturnUnit
            | Self::ReturnMulti { .. }
            | Self::Branch { .. }
            | Self::CompareBranch { .. }
            | Self::ListGetBranch { .. }
            | Self::StringCharCodeAtBranch { .. }
            | Self::CompareOrdBranch { .. }
            | Self::SeqNextBranch { .. }
            | Self::HamtGetBranch { .. }
            | Self::SwitchTag(_)
            | Self::Move { .. }
            | Self::Jump { .. }
            | Self::GuardInlined { .. }
            | Self::UnpackOwned { .. }
            | Self::PerformScalar { .. }
            | Self::PerformUnitMemo { .. } => {}
            #[cfg(not(target_arch = "wasm32"))]
            Self::NativeFfi { .. } => {}
            #[cfg(feature = "vm-plugins")]
            Self::Plugin { .. } => {}
        }
    }
}
