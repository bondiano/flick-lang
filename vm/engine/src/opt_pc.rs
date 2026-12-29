//! Control-flow jump target discovery and PC-remapping helpers shared across
//! `#981` bytecode preparation optimization passes, derived from the opcode
//! metadata table and PC-target visitors.

use std::cell::OnceCell;
use std::collections::BTreeSet;

use flick_core::ir::memory::MemorySpan;

use super::opcode::{CompiledFunction, Instr, PoolNodeKind, PoolVal, Prepared};
use super::opt_slots::{instr_reads_slot, instr_writes_slot};

/// Returns the set of instruction indices that are control-flow jump targets.
pub(super) fn collect_jump_targets(instructions: &[Instr]) -> BTreeSet<usize> {
    let mut targets = BTreeSet::new();
    for instr in instructions {
        instr.for_each_pc_target(|pc| {
            targets.insert(pc);
        });
    }
    targets
}

/// Counts incoming PC target references for each instruction index `0..=len`.
pub(super) fn collect_target_counts(instructions: &[Instr]) -> Vec<usize> {
    let mut counts = vec![0usize; instructions.len() + 1];
    for instr in instructions {
        instr.for_each_pc_target(|pc| {
            if let Some(slot) = counts.get_mut(pc) {
                *slot += 1;
            }
        });
    }
    counts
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
            Instr::CallDirect(op) | Instr::TailCallDirect(op)
                if op.hit_pc > pc + 1 && op.hit_pc <= len =>
            {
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
    instr.meta().control.ends_block()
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
            Instr::CallDirect(op) | Instr::TailCallDirect(op) => {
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
    instr.remap_pc_targets_in_place(|pc| pc_map[pc]);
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

/// Removes unreachable instructions from `func` starting from PC `0`, remaps all
/// surviving PC targets and returns where the surviving instructions were.
#[cfg_attr(target_arch = "wasm32", inline(never))]
pub(super) fn compact_reachable(func: &mut CompiledFunction) -> Vec<usize> {
    let len = func.instructions.len();
    if len == 0 {
        return Vec::new();
    }
    let mut reach = vec![false; len];
    let mut stack = vec![0usize];
    while let Some(pc) = stack.pop() {
        if pc >= len || reach[pc] {
            continue;
        }
        reach[pc] = true;
        let instr = &func.instructions[pc];
        if !instr.meta().control.ends_block() && pc + 1 < len {
            stack.push(pc + 1);
        }
        instr.for_each_pc_target(|t| {
            if t < len && !reach[t] {
                stack.push(t);
            }
        });
    }
    let kept: Vec<_> = (0..len).filter(|&pc| reach[pc]).collect();
    if kept.len() == len {
        return kept;
    }
    let repls = func
        .instructions
        .iter()
        .zip(&func.spans)
        .enumerate()
        .map(|(pc, (ins, &sp))| {
            if reach[pc] {
                vec![(ins.clone(), sp)]
            } else {
                Vec::new()
            }
        })
        .collect();
    let (new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    func.instructions = new_instrs;
    func.spans = new_spans;
    kept
}

/// Returns `true` when `slot` is never read before being overwritten along any
/// control-flow path starting from `starts` (skipping `skip_pc`).
#[cfg_attr(target_arch = "wasm32", inline(never))]
pub(super) fn slot_dead_from_pcs(
    instrs: &[Instr],
    skip_pc: usize,
    starts: &[usize],
    slot: usize,
) -> bool {
    let len = instrs.len();
    let mut seen = vec![false; len];
    let mut work: Vec<usize> = starts.to_vec();
    while let Some(pc) = work.pop() {
        if pc >= len || seen[pc] {
            continue;
        }
        seen[pc] = true;
        if pc == skip_pc {
            continue;
        }
        let ins = &instrs[pc];
        if instr_reads_slot(ins, slot) {
            return false;
        }
        if instr_writes_slot(ins, slot) {
            continue;
        }
        if !ins.meta().control.ends_block() && pc + 1 < len {
            work.push(pc + 1);
        }
        ins.for_each_pc_target(|t| {
            if t < len && !seen[t] {
                work.push(t);
            }
        });
    }
    true
}

/// Which functions a function may reach through calls and closures. Each
/// function is searched when a pass first asks about it: a pass asks about few,
/// while the whole relation is quadratic in the program.
pub(super) struct Reachability {
    callees: Vec<Vec<usize>>,
    reached: Vec<OnceCell<Vec<bool>>>,
}

impl Reachability {
    #[cfg_attr(target_arch = "wasm32", inline(never))]
    pub(super) fn new(prepared: &Prepared) -> Self {
        let n = prepared.functions.len();
        let callees = prepared
            .functions
            .iter()
            .map(|func| {
                func.instructions
                    .iter()
                    .filter_map(referenced_code)
                    .filter(|&code| code < n)
                    .collect()
            })
            .collect();
        Self::of_callees(callees)
    }

    fn of_callees(callees: Vec<Vec<usize>>) -> Self {
        let reached = vec![OnceCell::new(); callees.len()];
        Self { callees, reached }
    }

    /// Whether `target` reaches itself or `caller`, so that splicing it into
    /// `caller` could repeat forever.
    pub(super) fn is_recursive(&self, target: usize, caller: usize) -> bool {
        let reached = self.reached[target].get_or_init(|| self.search(target));
        reached[target] || reached[caller]
    }

    /// Whether `target` reaches itself through functions with two callers at most.
    /// Otherwise splicing those ends at a function that stays one.
    pub(super) fn repeats_among_arms(&self, target: usize, live_ref_counts: &[usize]) -> bool {
        let mut seen = BTreeSet::new();
        let mut pending = vec![target];
        while let Some(code) = pending.pop() {
            for &callee in &self.callees[code] {
                if callee == target {
                    return true;
                }
                if live_ref_counts[callee] <= 2 && seen.insert(callee) {
                    pending.push(callee);
                }
            }
        }
        false
    }

    fn search(&self, from: usize) -> Vec<bool> {
        let mut reached = vec![false; self.callees.len()];
        let mut pending = vec![from];
        while let Some(code) = pending.pop() {
            for &callee in &self.callees[code] {
                if !reached[callee] {
                    reached[callee] = true;
                    pending.push(callee);
                }
            }
        }
        reached
    }
}

fn referenced_code(instr: &Instr) -> Option<usize> {
    match instr {
        Instr::Call { code, .. }
        | Instr::TailCall { code, .. }
        | Instr::Loop { code, .. }
        | Instr::Closure { code, .. }
        | Instr::FunctionBoundary { code, .. } => Some(*code),
        Instr::CallDirect(op) | Instr::TailCallDirect(op) => Some(op.code),
        _ => None,
    }
}

pub(super) fn collect_pool_entry_codes(prepared: &Prepared, root_id: usize, out: &mut Vec<usize>) {
    let mut stack = vec![root_id];
    let mut seen = vec![false; prepared.dict_pool.len()];
    while let Some(id) = stack.pop() {
        let Some(flag) = seen.get_mut(id) else {
            continue;
        };
        if *flag {
            continue;
        }
        *flag = true;
        let entry = &prepared.dict_pool[id];
        let push_val = |v: &PoolVal, out: &mut Vec<usize>, stack: &mut Vec<usize>| match v {
            PoolVal::StaticClosure(c) => out.push(*c),
            PoolVal::Node(child) => stack.push(*child),
            PoolVal::Immediate(_) | PoolVal::String(_) => {}
        };
        match &entry.kind {
            PoolNodeKind::Closure { code, captures } => {
                out.push(*code);
                for v in captures {
                    push_val(v, out, &mut stack);
                }
            }
            PoolNodeKind::Dictionary { entries } => {
                for (_, _, v) in entries {
                    push_val(v, out, &mut stack);
                }
            }
            PoolNodeKind::Tagged { fields, dicts, .. } => {
                for v in fields.iter().chain(dicts.iter()) {
                    push_val(v, out, &mut stack);
                }
            }
            PoolNodeKind::Record { fields } => {
                for (_, v) in fields {
                    push_val(v, out, &mut stack);
                }
            }
        }
    }
}

/// Counts static incoming references to each function from live code reachable
/// from `prepared.globals` and `roots`. Direct `Call`/`TailCall` instructions contribute
/// `1`, while globals, pool entries, closures, loops, handlers, and direct-call
/// sites contribute `2` so only unique `Call`/`TailCall` helper targets score `1`.
#[cfg_attr(target_arch = "wasm32", inline(never))]
pub(super) fn compute_live_ref_counts(prepared: &Prepared, roots: &[usize]) -> Vec<usize> {
    let n = prepared.functions.len();
    let mut counts = vec![0usize; n];
    let mut visited = vec![false; n];
    let mut work = Vec::new();
    let add =
        |c: usize, w: usize, counts: &mut [usize], visited: &mut [bool], q: &mut Vec<usize>| {
            if c < n {
                counts[c] = counts[c].saturating_add(w);
                if !visited[c] {
                    visited[c] = true;
                    q.push(c);
                }
            }
        };
    for &root in prepared.globals.iter().chain(roots) {
        add(root, 2, &mut counts, &mut visited, &mut work);
    }
    let mut pool_codes = Vec::new();
    while let Some(u) = work.pop() {
        for instr in &prepared.functions[u].instructions {
            match instr {
                Instr::Call { code, .. } | Instr::TailCall { code, .. } => {
                    add(*code, 1, &mut counts, &mut visited, &mut work);
                }
                Instr::LoadPool { pool_id, .. } => {
                    pool_codes.clear();
                    collect_pool_entry_codes(prepared, *pool_id, &mut pool_codes);
                    for &c in &pool_codes {
                        add(c, 2, &mut counts, &mut visited, &mut work);
                    }
                }
                _ => {
                    instr.for_each_code_ref(|c| {
                        add(c, 2, &mut counts, &mut visited, &mut work);
                    });
                    instr.for_each_global_ref(|g| {
                        if let Some(&init_c) = prepared.globals.get(g) {
                            add(init_c, 2, &mut counts, &mut visited, &mut work);
                        }
                    });
                }
            }
        }
    }
    counts
}

/// Checks that `[span_start..span_end)` is a self-contained guard-jump span
/// with no external incoming jumps to `(span_start + 1)..=span_end` and no
/// outgoing internal jumps outside `(span_start + 1)..=span_end`.
pub(super) fn is_self_contained_span(
    instrs: &[Instr],
    span_start: usize,
    span_end: usize,
    target_counts: &[usize],
) -> bool {
    if span_end <= span_start || span_end > instrs.len() {
        return false;
    }
    let span_len = span_end - span_start;
    let mut internal = vec![0usize; span_len + 1];
    let mut ok = true;
    for ins in &instrs[span_start..span_end] {
        ins.for_each_pc_target(|t| {
            if t > span_start && t <= span_end {
                internal[t - span_start] += 1;
            } else {
                ok = false;
            }
        });
        if !ok {
            return false;
        }
    }
    (1..=span_len).all(|rel| target_counts[span_start + rel] == internal[rel])
}

/// Collects all slots read or written by instructions in `instrs[start..end]`.
pub(super) fn collect_span_slots(instrs: &[Instr], start: usize, end: usize) -> BTreeSet<usize> {
    let mut slots = BTreeSet::new();
    for ins in &instrs[start..end] {
        ins.for_each_read_slot(|s| {
            slots.insert(s);
        });
        ins.for_each_write_slot(|s| {
            slots.insert(s);
        });
    }
    slots
}

#[cfg(test)]
mod tests {
    use super::Reachability;

    #[test]
    fn only_a_target_on_a_cycle_or_above_its_caller_is_recursive() {
        // 0 -> 1 -> 2, 3 -> 3, 4 -> 5 -> 4, 6 -> 5.
        let graph = Reachability::of_callees(vec![
            vec![1],
            vec![2],
            vec![],
            vec![3],
            vec![5],
            vec![4],
            vec![5],
        ]);
        let recursive = |target, caller| graph.is_recursive(target, caller);
        assert!(!recursive(1, 0));
        assert!(!recursive(2, 0));
        assert!(recursive(0, 2));
        assert!(recursive(3, 0));
        assert!(recursive(4, 0));
        assert!(!recursive(6, 0));
        assert!(recursive(6, 4));
    }
}
