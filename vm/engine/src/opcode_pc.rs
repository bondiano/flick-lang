//! Exhaustive intra-function PC-target visitor and in-place remapper for [`Instr`].
//!
//! Every match lists every [`Instr`] variant explicitly with no wildcard arm.

use super::opcode::Instr;

impl Instr {
    /// Invokes `f` for every intra-function PC target referenced by this instruction.
    ///
    /// For [`Instr::ClosureSpec`], `hit_pc == 0` is the no-skip sentinel and is
    /// not visited.
    pub fn for_each_pc_target(&self, mut f: impl FnMut(usize)) {
        self.for_each_pc_target_dyn(&mut f);
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive match over every Instr variant"
    )]
    #[cfg_attr(target_arch = "wasm32", inline(never))]
    fn for_each_pc_target_dyn(&self, f: &mut dyn FnMut(usize)) {
        match self {
            Self::Branch {
                then_pc, else_pc, ..
            }
            | Self::CompareBranch {
                then_pc, else_pc, ..
            }
            | Self::MatchBranch {
                then_pc, else_pc, ..
            }
            | Self::ListGetBranch {
                some_pc: then_pc,
                none_pc: else_pc,
                ..
            }
            | Self::StringCharCodeAtBranch {
                some_pc: then_pc,
                none_pc: else_pc,
                ..
            } => {
                f(*then_pc);
                f(*else_pc);
            }
            Self::CompareOrdBranch {
                lt_pc,
                eq_pc,
                gt_pc,
                ..
            }
            | Self::SeqNextBranch {
                some_pc: lt_pc,
                none_pc: eq_pc,
                fallback_pc: gt_pc,
                ..
            }
            | Self::HamtGetBranch {
                some_pc: lt_pc,
                none_pc: eq_pc,
                fallback_pc: gt_pc,
                ..
            } => {
                f(*lt_pc);
                f(*eq_pc);
                f(*gt_pc);
            }
            Self::SwitchTag(op) => {
                for arm in &op.arms {
                    f(arm.target_pc);
                }
                f(op.default_pc);
            }
            Self::LoadPool { hit_pc, .. } | Self::UnpackOwned { hit_pc, .. } => f(*hit_pc),
            Self::TryCall(op) => f(op.hit_pc),
            Self::CallDirect(op) | Self::TailCallDirect(op) => f(op.hit_pc),
            Self::ClosureSpec(op) => {
                if op.hit_pc != 0 {
                    f(op.hit_pc);
                }
            }
            Self::Jump { target } => f(*target),
            Self::GuardInlined { miss_pc, .. } => f(*miss_pc),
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
            | Self::Closure { .. }
            | Self::Apply { .. }
            | Self::TailApply { .. }
            | Self::Call { .. }
            | Self::TailCall { .. }
            | Self::Global { .. }
            | Self::Dictionary { .. }
            | Self::Method { .. }
            | Self::Structure { .. }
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
            | Self::Move { .. }
            | Self::PerformScalar { .. }
            | Self::PerformUnitMemo { .. } => {}
            #[cfg(not(target_arch = "wasm32"))]
            Self::NativeFfi { .. } => {}
            #[cfg(feature = "vm-plugins")]
            Self::Plugin { .. } => {}
        }
    }

    /// Remaps every intra-function PC target in place using `map_pc`.
    ///
    /// Leaves [`Instr::ClosureSpec`] untouched when `hit_pc == 0`.
    pub fn remap_pc_targets_in_place(&mut self, map_pc: impl Fn(usize) -> usize) {
        self.remap_pc_targets_dyn(&map_pc);
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive match over every Instr variant"
    )]
    #[cfg_attr(target_arch = "wasm32", inline(never))]
    fn remap_pc_targets_dyn(&mut self, map_pc: &dyn Fn(usize) -> usize) {
        match self {
            Self::Branch {
                then_pc, else_pc, ..
            }
            | Self::CompareBranch {
                then_pc, else_pc, ..
            }
            | Self::MatchBranch {
                then_pc, else_pc, ..
            }
            | Self::ListGetBranch {
                some_pc: then_pc,
                none_pc: else_pc,
                ..
            }
            | Self::StringCharCodeAtBranch {
                some_pc: then_pc,
                none_pc: else_pc,
                ..
            } => {
                *then_pc = map_pc(*then_pc);
                *else_pc = map_pc(*else_pc);
            }
            Self::CompareOrdBranch {
                lt_pc,
                eq_pc,
                gt_pc,
                ..
            }
            | Self::SeqNextBranch {
                some_pc: lt_pc,
                none_pc: eq_pc,
                fallback_pc: gt_pc,
                ..
            }
            | Self::HamtGetBranch {
                some_pc: lt_pc,
                none_pc: eq_pc,
                fallback_pc: gt_pc,
                ..
            } => {
                *lt_pc = map_pc(*lt_pc);
                *eq_pc = map_pc(*eq_pc);
                *gt_pc = map_pc(*gt_pc);
            }
            Self::SwitchTag(op) => {
                for arm in &mut op.arms {
                    arm.target_pc = map_pc(arm.target_pc);
                }
                op.default_pc = map_pc(op.default_pc);
            }
            Self::LoadPool { hit_pc, .. } | Self::UnpackOwned { hit_pc, .. } => {
                *hit_pc = map_pc(*hit_pc);
            }
            Self::TryCall(op) => {
                op.hit_pc = map_pc(op.hit_pc);
            }
            Self::CallDirect(op) | Self::TailCallDirect(op) => {
                op.hit_pc = map_pc(op.hit_pc);
            }
            Self::ClosureSpec(op) => {
                if op.hit_pc != 0 {
                    op.hit_pc = map_pc(op.hit_pc);
                }
            }
            Self::Jump { target } => {
                *target = map_pc(*target);
            }
            Self::GuardInlined { miss_pc, .. } => {
                *miss_pc = map_pc(*miss_pc);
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
            | Self::Closure { .. }
            | Self::Apply { .. }
            | Self::TailApply { .. }
            | Self::Call { .. }
            | Self::TailCall { .. }
            | Self::Global { .. }
            | Self::Dictionary { .. }
            | Self::Method { .. }
            | Self::Structure { .. }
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
            | Self::Move { .. }
            | Self::PerformScalar { .. }
            | Self::PerformUnitMemo { .. } => {}
            #[cfg(not(target_arch = "wasm32"))]
            Self::NativeFfi { .. } => {}
            #[cfg(feature = "vm-plugins")]
            Self::Plugin { .. } => {}
        }
    }
}
