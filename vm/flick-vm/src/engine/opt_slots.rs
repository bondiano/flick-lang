//! Shared register-slot read/write queries and basic-block boundary helpers
//! for `#981` bytecode preparation optimization passes, derived from the
//! structural opcode visitors.

use std::collections::BTreeSet;

use super::opcode::Instr;
use super::opcode_meta::ControlFlow;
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

/// Collects conditional/unconditional branch targets (`Branch`, `CompareBranch`,
/// `MatchBranch`, `Jump`, `GuardInlined`), excluding fast-path skip targets
/// (`LoadPool`, `ClosureSpec`, `UnpackOwned`, `TryCall`).
pub(super) fn collect_branch_targets(instrs: &[Instr]) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    for instr in instrs {
        if instr.meta().control == ControlFlow::Branch
            || matches!(instr, Instr::GuardInlined { .. })
        {
            instr.for_each_pc_target(|pc| {
                out.insert(pc);
            });
        }
    }
    out
}

pub(super) fn instr_reads_slot(instr: &Instr, target: usize) -> bool {
    let mut found = false;
    instr.for_each_read_slot(|slot| {
        if slot == target {
            found = true;
        }
    });
    found
}

pub(super) fn instr_writes_slot(instr: &Instr, target: usize) -> bool {
    let mut found = false;
    instr.for_each_write_slot(|slot| {
        if slot == target {
            found = true;
        }
    });
    found
}

pub(super) const fn instr_dst(instr: &Instr) -> Option<usize> {
    instr.single_dst()
}
