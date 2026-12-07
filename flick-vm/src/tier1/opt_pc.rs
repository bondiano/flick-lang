//! Control-flow jump target discovery and PC-remapping helpers shared across
//! `#981` bytecode preparation optimization passes.

use std::collections::BTreeSet;

use flick_core::ir::memory::MemorySpan;

use super::opcode::{Instr, Prepared};

/// Returns the set of instruction indices that are control-flow jump targets.
pub(super) fn collect_jump_targets(instructions: &[Instr]) -> BTreeSet<usize> {
    let mut targets = BTreeSet::new();
    for instr in instructions {
        match instr {
            Instr::Branch {
                then_pc, else_pc, ..
            }
            | Instr::CompareBranch {
                then_pc, else_pc, ..
            }
            | Instr::MatchBranch {
                then_pc, else_pc, ..
            } => {
                targets.insert(*then_pc);
                targets.insert(*else_pc);
            }
            Instr::LoadPool { hit_pc, .. } | Instr::UnpackOwned { hit_pc, .. } => {
                targets.insert(*hit_pc);
            }
            Instr::TryCall(op) => {
                targets.insert(op.hit_pc);
            }
            Instr::ClosureSpec(op) if op.hit_pc != 0 => {
                targets.insert(op.hit_pc);
            }
            Instr::Jump { target } => {
                targets.insert(*target);
            }
            Instr::GuardInlined { miss_pc, .. } => {
                targets.insert(*miss_pc);
            }
            _ => {}
        }
    }
    targets
}

/// Marks every instruction index belonging to a guard's slow-path fallback region
/// so iterative passes never re-wrap or duplicate fallback blocks.
pub(super) fn compute_fallback_pcs(instrs: &[Instr]) -> Vec<bool> {
    let len = instrs.len();
    let mut fb = vec![false; len];
    for (pc, instr) in instrs.iter().enumerate() {
        match instr {
            Instr::LoadPool { hit_pc, .. } | Instr::UnpackOwned { hit_pc, .. }
                if *hit_pc > pc + 1 && *hit_pc <= len =>
            {
                fb[pc + 1..*hit_pc].fill(true);
            }
            Instr::ClosureSpec(op) if op.hit_pc > pc + 1 && op.hit_pc <= len => {
                fb[pc + 1..op.hit_pc].fill(true);
            }
            Instr::TryCall(op) if op.hit_pc > pc + 1 && op.hit_pc <= len => {
                fb[pc + 1..op.hit_pc].fill(true);
            }
            Instr::GuardInlined { miss_pc, .. } if *miss_pc > pc && *miss_pc <= len => {
                if let Instr::Jump { target } = &instrs[*miss_pc - 1]
                    && *target > *miss_pc
                    && *target <= len
                {
                    fb[*miss_pc..*target].fill(true);
                }
            }
            _ => {}
        }
    }
    fb
}

/// Returns true if `instr` terminates straight-line fallthrough or branches.
pub(super) const fn is_block_end(instr: &Instr) -> bool {
    matches!(
        instr,
        Instr::Branch { .. }
            | Instr::CompareBranch { .. }
            | Instr::MatchBranch { .. }
            | Instr::Return { .. }
            | Instr::ReturnUnit
            | Instr::Raise { .. }
            | Instr::Die { .. }
            | Instr::FailureRethrow { .. }
            | Instr::MatchFail
            | Instr::LoopExit { .. }
            | Instr::Jump { .. }
    )
}

/// Rewrites `instructions` by replacing each original instruction `pc` with
/// `replacements[pc]` (1 or more instructions, or empty when deleted, mapping
/// deleted PCs forward to the next surviving instruction) and remapping all
/// internal PC targets.
pub(super) fn rewrite_with_pc_map(
    replacements: Vec<Vec<(Instr, Option<MemorySpan>)>>,
    extra_pc_fixes: &[(usize, usize)],
) -> (Vec<Instr>, Vec<Option<MemorySpan>>) {
    let old_len = replacements.len();
    let mut pc_map = vec![0usize; old_len + 1];
    let mut out_instrs = Vec::new();
    let mut out_spans = Vec::new();

    for (old_pc, chunk) in replacements.into_iter().enumerate() {
        pc_map[old_pc] = out_instrs.len();
        for (instr, span) in chunk {
            out_instrs.push(instr);
            out_spans.push(span);
        }
    }
    pc_map[old_len] = out_instrs.len();

    for instr in &mut out_instrs {
        remap_instr_targets(instr, &pc_map);
    }
    for &(new_idx, old_target_pc) in extra_pc_fixes {
        let mapped = pc_map[old_target_pc];
        match &mut out_instrs[new_idx] {
            Instr::LoadPool { hit_pc, .. } | Instr::UnpackOwned { hit_pc, .. } => {
                *hit_pc = mapped;
            }
            Instr::ClosureSpec(op) => {
                op.hit_pc = mapped;
            }
            Instr::TryCall(op) => {
                op.hit_pc = mapped;
            }
            Instr::Jump { target } => {
                *target = mapped;
            }
            Instr::GuardInlined { miss_pc, .. } => {
                *miss_pc = mapped;
            }
            _ => {}
        }
    }
    (out_instrs, out_spans)
}

pub(super) fn remap_instr_targets(instr: &mut Instr, pc_map: &[usize]) {
    match instr {
        Instr::Branch {
            then_pc, else_pc, ..
        }
        | Instr::CompareBranch {
            then_pc, else_pc, ..
        }
        | Instr::MatchBranch {
            then_pc, else_pc, ..
        } => {
            *then_pc = pc_map[*then_pc];
            *else_pc = pc_map[*else_pc];
        }
        Instr::LoadPool { hit_pc, .. } | Instr::UnpackOwned { hit_pc, .. } => {
            *hit_pc = pc_map[*hit_pc];
        }
        Instr::TryCall(op) => {
            op.hit_pc = pc_map[op.hit_pc];
        }
        Instr::ClosureSpec(op) if op.hit_pc != 0 => {
            op.hit_pc = pc_map[op.hit_pc];
        }
        Instr::Jump { target } => {
            *target = pc_map[*target];
        }
        Instr::GuardInlined { miss_pc, .. } => {
            *miss_pc = pc_map[*miss_pc];
        }
        _ => {}
    }
}

/// Renumbers `Instr::Field { site, .. }` densely across `prepared.functions`
/// and updates `prepared.record_read_sites` so `verify_bytecode` always sees
/// sequential site indices after any preparation pass.
pub(super) fn renumber_field_sites(prepared: &mut Prepared) {
    let mut next_site = 0usize;
    for func in &mut prepared.functions {
        for instr in &mut func.instructions {
            if let Instr::Field { site, .. } = instr {
                *site = next_site;
                next_site += 1;
            }
        }
    }
    prepared.record_read_sites = next_site;
}
