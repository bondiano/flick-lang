//! Precomputed basic-block length table for Engine bytecode preparation.
//!
//! For each instruction offset `pc` in a [`super::opcode::CompiledFunction`],
//! `block_len[pc]` records the number of consecutive straight-line, fixed-fuel
//! instructions starting at `pc` that can execute under a single batched
//! fuel/quantum check without touching control flow, frames, dynamic fuel, or
//! any [`super::machine_attention::AttentionState`] flag on `Ok(())`.

use flick_core::ir::BinOp;
use flick_core::numeric::Num;

use super::opcode::{Instr, Prepared};

/// Returns whether `instr` is safe to execute inside a batched straight-line
/// block without per-instruction fuel, quantum, frame, or attention reloads.
///
/// Exhaustive over [`Instr`] with no wildcard arm so adding a new opcode
/// requires explicitly deciding whether it may execute inside a batched block.
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive classification over every Instr variant"
)]
pub const fn is_straight_line_batchable(instr: &Instr) -> bool {
    match instr {
        Instr::Literal { .. }
        | Instr::String { .. }
        | Instr::BigInt { .. }
        | Instr::Label { .. }
        | Instr::ServiceTag { .. }
        | Instr::ReadOwnerEvidence { .. }
        | Instr::Dup { .. }
        | Instr::Move { .. }
        | Instr::Drop { .. }
        | Instr::Not { .. }
        | Instr::Neg { .. }
        | Instr::IntBit { .. }
        | Instr::StringPredicate { .. }
        | Instr::Construct { .. }
        | Instr::DropReuse { .. }
        | Instr::Reuse { .. }
        | Instr::ReuseRecord { .. }
        | Instr::BoxAggregate { .. }
        | Instr::UnboxBorrow { .. }
        | Instr::UnboxConsume { .. }
        | Instr::Project { .. }
        | Instr::ProjectOwned { .. }
        | Instr::Record { .. }
        | Instr::Field { .. }
        | Instr::FieldSlot { .. }
        | Instr::Closure { .. }
        | Instr::Task { .. }
        | Instr::VarMake { .. }
        | Instr::VarGet { .. }
        | Instr::VarSet { .. }
        | Instr::ReadCell { .. }
        | Instr::WriteCell { .. }
        | Instr::ScopeCurrent { .. }
        | Instr::GenerateLazy { .. }
        | Instr::SeqOpen { .. }
        | Instr::SeqOfList { .. }
        | Instr::RefMake { .. }
        | Instr::RefGet { .. }
        | Instr::RefSet { .. }
        | Instr::RefSame { .. }
        | Instr::LazyMake { .. } => true,

        // Fixed-width arithmetic, comparisons, boolean ops, and string/list
        // concat never call `charge_fuel`; only BigInt arithmetic does.
        Instr::Binary { op, .. } | Instr::Compute { op, .. } | Instr::UpdateCell { op, .. } => {
            !matches!(op, BinOp::Arith(_, Num::BigInt))
        }

        // Instructions that transfer control, call/return, charge dynamic
        // internal fuel, or can set `failure`/`discard`/`ready`/`top` on `Ok`.
        Instr::Primitive { .. }
        | Instr::HostIntrinsic { .. }
        | Instr::HostService { .. }
        | Instr::Cli { .. }
        | Instr::ListSortBy { .. }
        | Instr::ListCb { .. }
        | Instr::Update { .. }
        | Instr::Match { .. }
        | Instr::MatchFlag { .. }
        | Instr::MatchBranch { .. }
        | Instr::ClosureSpec(_)
        | Instr::Apply { .. }
        | Instr::TailApply { .. }
        | Instr::Call { .. }
        | Instr::TailCall { .. }
        | Instr::Global { .. }
        | Instr::Dictionary { .. }
        | Instr::Method { .. }
        | Instr::Structure { .. }
        | Instr::LoadPool { .. }
        | Instr::Loop { .. }
        | Instr::LoopExit { .. }
        | Instr::FunctionBoundary { .. }
        | Instr::UnwrapOption { .. }
        | Instr::Try { .. }
        | Instr::Handle { .. }
        | Instr::Perform { .. }
        | Instr::ScopeRun { .. }
        | Instr::ScopeAddFinalizer { .. }
        | Instr::ScopeAddFinalizerExit { .. }
        | Instr::ScopeAddClose { .. }
        | Instr::AcquireRelease { .. }
        | Instr::Bracket { .. }
        | Instr::Uninterruptible { .. }
        | Instr::Await { .. }
        | Instr::Within { .. }
        | Instr::WithOwnerEvidence { .. }
        | Instr::GenerateStrict { .. }
        | Instr::Yield { .. }
        | Instr::SeqNext { .. }
        | Instr::SeqToList { .. }
        | Instr::RefModify { .. }
        | Instr::ArenaMake { .. }
        | Instr::ArenaAlloc { .. }
        | Instr::ArenaGet { .. }
        | Instr::LazyForce { .. }
        | Instr::EffectExit { .. }
        | Instr::EffectCatchDefect { .. }
        | Instr::LayerSucceed { .. }
        | Instr::LayerMerge { .. }
        | Instr::LayerRun { .. }
        | Instr::AsyncOp { .. }
        | Instr::LocalArray { .. }
        | Instr::Arena { .. }
        | Instr::LayerOp { .. }
        | Instr::Recovery { .. }
        | Instr::FromResult { .. }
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
        | Instr::UnpackOwned { .. }
        | Instr::PerformScalar { .. }
        | Instr::TryCall(_)
        | Instr::PerformUnitMemo { .. }
        | Instr::CallDirect(_)
        | Instr::TailCallDirect(_)
        | Instr::ReturnMulti { .. }
        | Instr::ListGetBranch { .. }
        | Instr::StringCharCodeAtBranch { .. }
        | Instr::CompareOrdBranch { .. }
        | Instr::SeqNextBranch { .. }
        | Instr::HamtGetBranch { .. }
        | Instr::SwitchTag(_) => false,

        #[cfg(not(target_arch = "wasm32"))]
        Instr::NativeFfi { .. } => false,

        #[cfg(feature = "vm-plugins")]
        Instr::Plugin { .. } => false,
    }
}

/// Computes `block_len[pc]` for every instruction offset in `instructions`.
///
/// Guarantees:
/// - `block_len.len() == instructions.len()`
/// - For every `pc`, `block_len[pc] >= 1` and `pc + usize::from(block_len[pc]) <= instructions.len()`.
/// - Whenever `block_len[pc] > 1`, every instruction in `pc .. pc + block_len[pc]`
///   satisfies [`is_straight_line_batchable`] and no offset in
///   `(pc + 1) .. pc + block_len[pc]` is an intra-function jump target.
pub fn compute_block_lengths(instructions: &[Instr]) -> Box<[u16]> {
    let len = instructions.len();
    if len == 0 {
        return Box::new([]);
    }
    let mut is_target = vec![false; len];
    for instr in instructions {
        instr.for_each_pc_target(|target| {
            if target < len {
                is_target[target] = true;
            }
        });
    }
    let mut block_len = vec![1u16; len];
    let mut run: u16 = 0;
    for pc in (0..len).rev() {
        if is_straight_line_batchable(&instructions[pc]) {
            run = run.saturating_add(1);
            block_len[pc] = run;
            if is_target[pc] {
                run = 0;
            }
        } else {
            block_len[pc] = 1;
            run = 0;
        }
    }
    block_len.into_boxed_slice()
}

impl Prepared {
    /// Recomputes precomputed basic-block lengths for every compiled function.
    pub fn recompute_block_lengths(&mut self) {
        for func in &mut self.functions {
            func.block_len = compute_block_lengths(&func.instructions);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::opcode::Immediate;
    use crate::opcode_meta::{ALL_KINDS, ControlFlow};

    #[test]
    fn every_batchable_opcode_is_fallthrough_with_no_pc_targets() {
        for &kind in ALL_KINDS {
            let sample = kind.sample(3);
            if is_straight_line_batchable(&sample) {
                assert_eq!(
                    kind.meta().control,
                    ControlFlow::Fallthrough,
                    "{kind:?} is batchable but not ControlFlow::Fallthrough"
                );
                let mut targets = 0usize;
                sample.for_each_pc_target(|_| targets += 1);
                assert_eq!(targets, 0, "{kind:?} is batchable but has PC targets");
            }
        }
    }

    #[test]
    fn block_lengths_stop_at_jump_targets_and_non_batchable_ops() {
        let instrs = vec![
            Instr::Literal {
                dst: 0,
                value: Immediate::Int(1),
            },
            Instr::Literal {
                dst: 1,
                value: Immediate::Int(2),
            },
            Instr::Literal {
                dst: 2,
                value: Immediate::Int(3),
            },
            Instr::Jump { target: 1 },
        ];
        let lens = compute_block_lengths(&instrs);
        // pc 0 stops before jump target 1; pc 1 covers [1, 2]; pc 2 covers [2]; pc 3 is Jump.
        assert_eq!(lens.as_ref(), &[1, 2, 1, 1]);
    }
}
