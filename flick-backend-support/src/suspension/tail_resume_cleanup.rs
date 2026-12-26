//! Dead-closure cleanup, reachability, span remapping, and local/code ID
//! utilities for [`super::tail_resume`].

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::memory::{
    Block, CodeId, Exit, Function, Instruction, Local, MemorySpan, Operation, Program,
};

use super::arm::count_block_instructions;

pub(crate) fn collect_remaining_performs(program: &Program) -> BTreeSet<(String, String)> {
    let mut referenced_codes = BTreeSet::new();
    for g in &program.globals {
        referenced_codes.insert(g.initializer);
    }
    let mut stack: Vec<CodeId> = if referenced_codes.is_empty() {
        program.functions.keys().copied().collect()
    } else {
        referenced_codes.iter().copied().collect()
    };
    while let Some(code) = stack.pop() {
        if let Some(func) = program.functions.get(&code) {
            collect_referenced_codes_in_block(&func.body, &mut referenced_codes, &mut stack);
        }
    }

    let mut out = BTreeSet::new();
    for code in referenced_codes {
        if let Some(func) = program.functions.get(&code) {
            collect_performs_block(&func.body, &mut out);
        }
    }
    out
}

fn collect_referenced_codes_in_block(
    block: &Block,
    visited: &mut BTreeSet<CodeId>,
    stack: &mut Vec<CodeId>,
) {
    for instr in &block.instructions {
        if let Instruction::Let { value, .. } = instr {
            let maybe_code = match value {
                Operation::Call { code, .. }
                | Operation::Closure { code, .. }
                | Operation::Task { code, .. }
                | Operation::Loop { code, .. }
                | Operation::Within { code, .. }
                | Operation::WithOwnerEvidence { code, .. }
                | Operation::FunctionBoundary { code, .. }
                | Operation::GenerateStrict { code, .. }
                | Operation::GenerateLazy { code, .. } => Some(*code),
                _ => None,
            };
            if let Some(c) = maybe_code
                && visited.insert(c)
            {
                stack.push(c);
            }
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        collect_referenced_codes_in_block(then_, visited, stack);
        collect_referenced_codes_in_block(else_, visited, stack);
    }
}

fn collect_performs_block(block: &Block, out: &mut BTreeSet<(String, String)>) {
    for instr in &block.instructions {
        if let Instruction::Let {
            value: Operation::Perform { effect, op, .. },
            ..
        } = instr
        {
            out.insert((effect.clone(), op.clone()));
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        collect_performs_block(then_, out);
        collect_performs_block(else_, out);
    }
}

pub(crate) fn prune_dead_dropped_closures(block: &mut Block) {
    let mut candidates: BTreeMap<Local, usize> = BTreeMap::new();
    for (idx, instr) in block.instructions.iter().enumerate() {
        if let Instruction::Let {
            binding,
            value: Operation::Closure { captures, .. },
        } = instr
            && captures.is_empty()
        {
            candidates.insert(*binding, idx);
        }
    }
    let mut uses: BTreeMap<Local, usize> = BTreeMap::new();
    let mut drop_idx: BTreeMap<Local, usize> = BTreeMap::new();
    for (idx, instr) in block.instructions.iter().enumerate() {
        match instr {
            Instruction::Drop(l) if candidates.contains_key(l) => {
                *uses.entry(*l).or_insert(0) += 1;
                drop_idx.insert(*l, idx);
            }
            Instruction::Dup(l) if candidates.contains_key(l) => {
                *uses.entry(*l).or_insert(0) += 2;
            }
            Instruction::Let { value, .. } => {
                for l in value.consumed() {
                    if candidates.contains_key(&l) {
                        *uses.entry(l).or_insert(0) += 2;
                    }
                }
                if let Some(l) = value.borrowed()
                    && candidates.contains_key(&l)
                {
                    *uses.entry(l).or_insert(0) += 2;
                }
            }
            _ => {}
        }
    }
    let mut exit_uses = BTreeSet::new();
    collect_exit_locals(&block.exit, &mut exit_uses);
    let mut remove_indices = BTreeSet::new();
    for (local, def_i) in candidates {
        if uses.get(&local) == Some(&1)
            && !exit_uses.contains(&local)
            && let Some(&drp_i) = drop_idx.get(&local)
        {
            remove_indices.insert(def_i);
            remove_indices.insert(drp_i);
        }
    }
    if !remove_indices.is_empty() {
        let mut idx = 0usize;
        block.instructions.retain(|_| {
            let keep = !remove_indices.contains(&idx);
            idx += 1;
            keep
        });
    }
    if let Exit::Branch { then_, else_, .. } = &mut block.exit {
        prune_dead_dropped_closures(then_);
        prune_dead_dropped_closures(else_);
    }
}

fn collect_exit_locals(exit: &Exit, out: &mut BTreeSet<Local>) {
    match exit {
        Exit::Return(l) => {
            out.insert(*l);
        }
        Exit::Branch {
            condition,
            then_,
            else_,
        } => {
            out.insert(*condition);
            collect_block_referenced_locals(then_, out);
            collect_block_referenced_locals(else_, out);
        }
    }
}

fn collect_block_referenced_locals(block: &Block, out: &mut BTreeSet<Local>) {
    for instr in &block.instructions {
        match instr {
            Instruction::Dup(l) | Instruction::Drop(l) => {
                out.insert(*l);
            }
            Instruction::Let { value, .. } => {
                for l in value.consumed() {
                    out.insert(l);
                }
                if let Some(l) = value.borrowed() {
                    out.insert(l);
                }
            }
        }
    }
    collect_exit_locals(&block.exit, out);
}

pub(crate) fn count_program_instructions(program: &Program) -> usize {
    program
        .functions
        .values()
        .map(|f| count_block_instructions(&f.body))
        .sum()
}

pub(crate) fn next_free_code_id(program: &Program) -> CodeId {
    program
        .functions
        .keys()
        .copied()
        .max()
        .map_or(0, |m| m.saturating_add(1))
}

pub(crate) fn max_local_in_func(func: &Function) -> Local {
    let mut m = func.params.iter().copied().max().unwrap_or(0);
    max_local_in_block(&func.body, &mut m);
    m
}

fn max_local_in_block(block: &Block, m: &mut Local) {
    for instr in &block.instructions {
        if let Instruction::Let { binding, .. } = instr {
            *m = (*m).max(*binding);
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        max_local_in_block(then_, m);
        max_local_in_block(else_, m);
    }
}

pub(crate) fn extract_code_spans(
    spans: &BTreeMap<(CodeId, usize), MemorySpan>,
    code: CodeId,
) -> BTreeMap<usize, MemorySpan> {
    spans
        .iter()
        .filter(|&(&(c, _), _)| c == code)
        .map(|(&(_, idx), &sp)| (idx, sp))
        .collect()
}

pub(crate) fn replace_code_spans(
    spans: &mut BTreeMap<(CodeId, usize), MemorySpan>,
    code: CodeId,
    fresh: BTreeMap<usize, MemorySpan>,
) {
    clear_code_site_metadata(spans, code);
    for (idx, sp) in fresh {
        spans.insert((code, idx), sp);
    }
}

pub(crate) fn clear_code_site_metadata<T>(map: &mut BTreeMap<(CodeId, usize), T>, code: CodeId) {
    map.retain(|&(c, _), _| c != code);
}
