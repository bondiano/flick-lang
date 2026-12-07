//! Shared register-slot read/write queries and basic-block boundary helpers
//! for `#981` bytecode preparation optimization passes.

use std::collections::BTreeSet;

use super::opcode::{Instr, ValueSource};
use super::opt_pc::{collect_jump_targets, is_block_end};

/// Returns the PC of the first control-flow boundary (jump target > 0 or block
/// terminator) ending the straight-line entry block of `instrs`.
pub(super) fn entry_block_end(instrs: &[Instr]) -> usize {
    let targets = collect_jump_targets(instrs);
    for (pc, instr) in instrs.iter().enumerate() {
        if pc > 0 && targets.contains(&pc) {
            return pc;
        }
        if is_block_end(instr) {
            return pc;
        }
    }
    instrs.len()
}

/// Collects conditional branch targets (`Branch`, `CompareBranch`, `MatchBranch`),
/// excluding `LoadPool` fast-path skip targets.
pub(super) fn collect_branch_targets(instrs: &[Instr]) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    for instr in instrs {
        if let Instr::Branch {
            then_pc, else_pc, ..
        }
        | Instr::CompareBranch {
            then_pc, else_pc, ..
        }
        | Instr::MatchBranch {
            then_pc, else_pc, ..
        } = instr
        {
            out.insert(*then_pc);
            out.insert(*else_pc);
        } else if let Instr::Jump { target } = instr {
            out.insert(*target);
        } else if let Instr::GuardInlined { miss_pc, .. } = instr {
            out.insert(*miss_pc);
        }
    }
    out
}

fn source_reads(src: ValueSource, target: usize) -> bool {
    matches!(src, ValueSource::Slot(s) | ValueSource::Cell(s) if s == target)
}

#[allow(clippy::too_many_lines)]
pub(super) fn instr_reads_slot(instr: &Instr, target: usize) -> bool {
    match instr {
        Instr::Literal { .. }
        | Instr::String { .. }
        | Instr::BigInt { .. }
        | Instr::Label { .. }
        | Instr::ServiceTag { .. }
        | Instr::ReadOwnerEvidence { .. }
        | Instr::Global { .. }
        | Instr::LoadPool { .. }
        | Instr::Jump { .. }
        | Instr::MatchFail
        | Instr::ReturnUnit => false,
        Instr::GuardInlined { callee, .. } => matches!(callee, Some((s, _)) if *s == target),
        Instr::Dup { src, .. }
        | Instr::Move { src, .. }
        | Instr::Drop { src }
        | Instr::Not { src, .. }
        | Instr::Neg { src, .. }
        | Instr::HostIntrinsic { src, .. }
        | Instr::DropReuse { object: src, .. }
        | Instr::BoxAggregate { value: src, .. }
        | Instr::UnboxBorrow { object: src, .. }
        | Instr::UnboxConsume { object: src, .. }
        | Instr::Project { object: src, .. }
        | Instr::ProjectOwned { object: src, .. }
        | Instr::UnpackOwned { object: src, .. }
        | Instr::Field { object: src, .. }
        | Instr::FieldSlot { object: src, .. }
        | Instr::Match { object: src, .. }
        | Instr::MatchFlag { object: src, .. }
        | Instr::MatchBranch { object: src, .. }
        | Instr::Method {
            dictionary: src, ..
        }
        | Instr::Structure { object: src, .. }
        | Instr::VarMake { src, .. }
        | Instr::VarGet { var: src, .. }
        | Instr::ReadCell { var: src, .. }
        | Instr::UnwrapOption { option: src, .. }
        | Instr::ScopeRun { body: src, .. }
        | Instr::ScopeCurrent { unit: src, .. }
        | Instr::ScopeAddFinalizer { task: src, .. }
        | Instr::ScopeAddFinalizerExit { func: src, .. }
        | Instr::ScopeAddClose { func: src, .. }
        | Instr::Uninterruptible { task: src, .. }
        | Instr::Await { task: src, .. }
        | Instr::Yield { value: src, .. }
        | Instr::SeqOpen { source: src, .. }
        | Instr::SeqNext { iterator: src, .. }
        | Instr::SeqOfList { list: src, .. }
        | Instr::SeqToList { seq: src, .. }
        | Instr::RefMake { src, .. }
        | Instr::RefGet { cell: src, .. }
        | Instr::ArenaMake { unit: src, .. }
        | Instr::ArenaGet { view: src, .. }
        | Instr::LazyMake { task: src, .. }
        | Instr::LazyForce { lazy: src, .. }
        | Instr::EffectExit { task: src, .. }
        | Instr::FromResult { src, .. }
        | Instr::Raise { src }
        | Instr::Die { src }
        | Instr::FailureRethrow { src }
        | Instr::Return { value: src }
        | Instr::Branch { condition: src, .. } => *src == target,
        Instr::Binary { left, right, .. }
        | Instr::StringPredicate {
            needle: left,
            subject: right,
            ..
        }
        | Instr::Apply {
            function: left,
            argument: right,
            ..
        }
        | Instr::TailApply {
            function: left,
            argument: right,
            ..
        }
        | Instr::VarSet {
            var: left,
            value: right,
            ..
        }
        | Instr::WriteCell {
            var: left,
            value: right,
        }
        | Instr::Try {
            body: left,
            selector: right,
            ..
        }
        | Instr::AcquireRelease {
            acquire: left,
            release: right,
            ..
        }
        | Instr::RefSet {
            cell: left,
            value: right,
            ..
        }
        | Instr::RefModify {
            cell: left,
            func: right,
            ..
        }
        | Instr::RefSame { left, right, .. }
        | Instr::ArenaAlloc {
            arena: left,
            value: right,
            ..
        }
        | Instr::EffectCatchDefect {
            handler: left,
            task: right,
            ..
        }
        | Instr::LayerSucceed {
            tag: left,
            implementation: right,
            ..
        }
        | Instr::LayerMerge { left, right, .. }
        | Instr::LayerRun {
            layer: left,
            body: right,
            ..
        } => *left == target || *right == target,
        Instr::Bracket {
            acquire,
            use_fn,
            release,
            ..
        } => *acquire == target || *use_fn == target || *release == target,
        Instr::Compute { left, right, .. } | Instr::CompareBranch { left, right, .. } => {
            source_reads(*left, target) || source_reads(*right, target)
        }
        Instr::UpdateCell { var, right, .. } => *var == target || source_reads(*right, target),
        Instr::Primitive { args, .. }
        | Instr::HostService { args, .. }
        | Instr::Cli { args, .. }
        | Instr::Closure { captures: args, .. }
        | Instr::Call { args, .. }
        | Instr::TailCall { args, .. }
        | Instr::Loop { args, .. }
        | Instr::FunctionBoundary { args, .. }
        | Instr::Task { captures: args, .. }
        | Instr::GenerateStrict { args, .. }
        | Instr::AsyncOp { args, .. }
        | Instr::LayerOp { args, .. } => args.contains(&target),
        #[cfg(not(target_arch = "wasm32"))]
        Instr::NativeFfi { args, .. } => args.contains(&target),
        #[cfg(feature = "vm-plugins")]
        Instr::Plugin { args, .. } => args.contains(&target),
        Instr::Construct { fields, dicts, .. } => {
            fields.contains(&target) || dicts.contains(&target)
        }
        Instr::Reuse {
            object,
            fields,
            dicts,
            ..
        } => *object == target || fields.contains(&target) || dicts.contains(&target),
        Instr::ReuseRecord { object, fields, .. } => {
            *object == target || fields.iter().any(|(_, s)| *s == target)
        }
        Instr::Record { fields, .. } => fields.iter().any(|(_, s)| *s == target),
        Instr::Update { object, values, .. } => *object == target || values.contains(&target),
        Instr::Dictionary { entries, .. } => entries.iter().any(|(_, s, _)| *s == target),
        Instr::LoopExit { value, .. }
        | Instr::Recovery {
            selected: value, ..
        } => *value == Some(target),
        Instr::Handle {
            body,
            operations,
            ret,
            errors,
            ..
        } => {
            *body == target
                || *ret == Some(target)
                || *errors == Some(target)
                || operations.iter().any(|op| op.function == target)
        }
        Instr::Perform { dicts, args, .. } => dicts.contains(&target) || args.contains(&target),
        Instr::PerformScalar { arg, .. } | Instr::PerformUnitMemo { unit: arg, .. } => {
            *arg == target
        }
        Instr::ClosureSpec(op) => op.captures.contains(&target),
        Instr::TryCall(op) => op.args.contains(&target) || op.sel_captures.contains(&target),
        Instr::Within { owner, args, .. } | Instr::WithOwnerEvidence { owner, args, .. } => {
            *owner == target || args.contains(&target)
        }
        Instr::GenerateLazy {
            captures, limit, ..
        } => captures.contains(&target) || *limit == Some(target),
    }
}

pub(super) fn instr_writes_slot(instr: &Instr, target: usize) -> bool {
    if let Instr::UnpackOwned {
        reuse_dst, dsts, ..
    } = instr
    {
        return *reuse_dst == Some(target) || dsts.iter().any(|&(_, d)| d == target);
    }
    instr_dst(instr) == Some(target)
}

#[allow(clippy::too_many_lines)]
pub(super) fn instr_dst(instr: &Instr) -> Option<usize> {
    match instr {
        Instr::Literal { dst, .. }
        | Instr::String { dst, .. }
        | Instr::BigInt { dst, .. }
        | Instr::Label { dst, .. }
        | Instr::ServiceTag { dst, .. }
        | Instr::ReadOwnerEvidence { dst }
        | Instr::Dup { dst, .. }
        | Instr::Move { dst, .. }
        | Instr::Binary { dst, .. }
        | Instr::Compute { dst, .. }
        | Instr::Not { dst, .. }
        | Instr::Neg { dst, .. }
        | Instr::Primitive { dst, .. }
        | Instr::StringPredicate { dst, .. }
        | Instr::HostIntrinsic { dst, .. }
        | Instr::HostService { dst, .. }
        | Instr::Cli { dst, .. }
        | Instr::Construct { dst, .. }
        | Instr::DropReuse { dst, .. }
        | Instr::Reuse { dst, .. }
        | Instr::ReuseRecord { dst, .. }
        | Instr::BoxAggregate { dst, .. }
        | Instr::UnboxBorrow { dst, .. }
        | Instr::UnboxConsume { dst, .. }
        | Instr::Project { dst, .. }
        | Instr::ProjectOwned { dst, .. }
        | Instr::Record { dst, .. }
        | Instr::Field { dst, .. }
        | Instr::FieldSlot { dst, .. }
        | Instr::Update { dst, .. }
        | Instr::Match { dst, .. }
        | Instr::MatchFlag { dst, .. }
        | Instr::Closure { dst, .. }
        | Instr::Apply { dst, .. }
        | Instr::TailApply { dst, .. }
        | Instr::Call { dst, .. }
        | Instr::TailCall { dst, .. }
        | Instr::Global { dst, .. }
        | Instr::Dictionary { dst, .. }
        | Instr::Method { dst, .. }
        | Instr::Structure { dst, .. }
        | Instr::LoadPool { dst, .. }
        | Instr::VarMake { dst, .. }
        | Instr::VarGet { dst, .. }
        | Instr::VarSet { dst, .. }
        | Instr::ReadCell { dst, .. }
        | Instr::Loop { dst, .. }
        | Instr::FunctionBoundary { dst, .. }
        | Instr::UnwrapOption { dst, .. }
        | Instr::Try { dst, .. }
        | Instr::Handle { dst, .. }
        | Instr::Perform { dst, .. }
        | Instr::PerformScalar { dst, .. }
        | Instr::PerformUnitMemo { dst, .. }
        | Instr::ScopeRun { dst, .. }
        | Instr::ScopeCurrent { dst, .. }
        | Instr::ScopeAddFinalizer { dst, .. }
        | Instr::ScopeAddFinalizerExit { dst, .. }
        | Instr::ScopeAddClose { dst, .. }
        | Instr::AcquireRelease { dst, .. }
        | Instr::Bracket { dst, .. }
        | Instr::Uninterruptible { dst, .. }
        | Instr::Task { dst, .. }
        | Instr::Await { dst, .. }
        | Instr::Within { dst, .. }
        | Instr::WithOwnerEvidence { dst, .. }
        | Instr::GenerateStrict { dst, .. }
        | Instr::GenerateLazy { dst, .. }
        | Instr::Yield { dst, .. }
        | Instr::SeqOpen { dst, .. }
        | Instr::SeqNext { dst, .. }
        | Instr::SeqOfList { dst, .. }
        | Instr::SeqToList { dst, .. }
        | Instr::RefMake { dst, .. }
        | Instr::RefGet { dst, .. }
        | Instr::RefSet { dst, .. }
        | Instr::RefModify { dst, .. }
        | Instr::RefSame { dst, .. }
        | Instr::ArenaMake { dst, .. }
        | Instr::ArenaAlloc { dst, .. }
        | Instr::ArenaGet { dst, .. }
        | Instr::LazyMake { dst, .. }
        | Instr::LazyForce { dst, .. }
        | Instr::EffectExit { dst, .. }
        | Instr::EffectCatchDefect { dst, .. }
        | Instr::LayerSucceed { dst, .. }
        | Instr::LayerMerge { dst, .. }
        | Instr::LayerRun { dst, .. }
        | Instr::AsyncOp { dst, .. }
        | Instr::LayerOp { dst, .. }
        | Instr::Recovery { dst, .. }
        | Instr::FromResult { dst, .. } => Some(*dst),
        Instr::ClosureSpec(op) => Some(op.dst),
        Instr::TryCall(op) => Some(op.dst),
        #[cfg(not(target_arch = "wasm32"))]
        Instr::NativeFfi { dst, .. } => Some(*dst),
        #[cfg(feature = "vm-plugins")]
        Instr::Plugin { dst, .. } => Some(*dst),
        Instr::Drop { .. }
        | Instr::WriteCell { .. }
        | Instr::UpdateCell { .. }
        | Instr::LoopExit { .. }
        | Instr::MatchBranch { .. }
        | Instr::Raise { .. }
        | Instr::Die { .. }
        | Instr::FailureRethrow { .. }
        | Instr::MatchFail
        | Instr::Return { .. }
        | Instr::ReturnUnit
        | Instr::Branch { .. }
        | Instr::CompareBranch { .. }
        | Instr::Jump { .. }
        | Instr::GuardInlined { .. }
        | Instr::UnpackOwned { .. } => None,
    }
}
