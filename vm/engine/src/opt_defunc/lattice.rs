//! Bounded closure-family lattice, report types, and static pool/global helpers for [`super`].

use std::collections::{BTreeMap, VecDeque};

use super::super::opcode::{Instr, PoolNodeKind, PoolVal, Prepared};

/// Maximum closure family cardinality admitted by the VM defunctionalization pass.
pub(crate) const MAX_VM_FAMILY_SIZE: usize = 4;

/// Bounded semi-lattice approximating which closure code IDs can flow into a VM register.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum ClosureSet {
    /// Unreached / no producer observed yet.
    Bottom,
    /// Bounded non-empty sorted set of unique known closure code IDs (`1..=MAX_VM_FAMILY_SIZE`).
    Finite(Vec<usize>),
    /// Known producers exceeded [`MAX_VM_FAMILY_SIZE`].
    TooLarge,
    /// Unknown, opaque, or non-closure value.
    Top,
}

impl ClosureSet {
    pub(super) fn singleton(code: usize) -> Self {
        Self::Finite(vec![code])
    }

    /// Joins `other` into `self`, returning `true` if `self` strictly grew.
    pub(super) fn join_with(&mut self, other: &Self) -> bool {
        if matches!(other, Self::Bottom) || matches!(self, Self::Top) {
            return false;
        }
        if matches!(other, Self::Top) {
            *self = Self::Top;
            return true;
        }
        if matches!(self, Self::Bottom) {
            *self = other.clone();
            return true;
        }
        if matches!(self, Self::TooLarge) {
            return false;
        }
        if matches!(other, Self::TooLarge) {
            *self = Self::TooLarge;
            return true;
        }
        let (Self::Finite(a), Self::Finite(b)) = (&mut *self, other) else {
            return false;
        };
        let old_len = a.len();
        for &c in b {
            if let Err(pos) = a.binary_search(&c) {
                a.insert(pos, c);
            }
        }
        let overflow = a.len() > MAX_VM_FAMILY_SIZE;
        let changed = a.len() != old_len;
        if overflow {
            *self = Self::TooLarge;
            return true;
        }
        changed
    }
}

/// Structured reason why a VM `Apply` / `TailApply` site was not defunctionalized.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum VmDefuncSkipReason {
    /// Single known callee (`size == 1`); left to direct-call / short-apply passes.
    SingleCalleeDirect,
    /// Callee register may hold an unknown or opaque closure.
    OpaqueCallee,
    /// Callee closure family exceeds [`MAX_VM_FAMILY_SIZE`].
    FamilyTooLarge,
    /// At least one member lacks 2-parameter single-return closure shape or aliases `arg`.
    UnsupportedCallee,
    /// Caller size or cumulative bytecode growth budget exceeded.
    BudgetExceeded,
}

/// Aggregate summary of [`super::optimize_defunc_closures`] activity for tests and diagnostics.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct VmDefuncReport {
    pub admitted_sites: usize,
    pub spliced_arms: usize,
    pub direct_call_arms: usize,
    pub growth_instrs: usize,
    pub skipped: BTreeMap<VmDefuncSkipReason, usize>,
}

impl VmDefuncReport {
    pub(super) fn record_skip(&mut self, reason: VmDefuncSkipReason) {
        *self.skipped.entry(reason).or_insert(0) += 1;
    }
}

pub(super) fn compute_address_taken(prepared: &Prepared) -> Vec<bool> {
    let n = prepared.functions.len();
    let mut taken = vec![false; n];
    for &init in &prepared.globals {
        if init < n {
            taken[init] = true;
        }
    }
    if let Some(&entry_code) = prepared.globals.get(prepared.entry)
        && entry_code < n
    {
        taken[entry_code] = true;
    }
    if let Some(root) = prepared.root
        && let Some(&root_code) = prepared.globals.get(root)
        && root_code < n
    {
        taken[root_code] = true;
    }
    for &idx in &prepared.held {
        if idx < n {
            taken[idx] = true;
        }
    }
    for func in &prepared.functions {
        for instr in &func.instructions {
            match instr {
                Instr::Closure { code, .. } if *code < n => taken[*code] = true,
                Instr::ClosureSpec(op) => {
                    if op.base_code < n {
                        taken[op.base_code] = true;
                    }
                    if op.spec_code < n {
                        taken[op.spec_code] = true;
                    }
                }
                _ => {}
            }
        }
    }
    for entry in &prepared.dict_pool {
        match &entry.kind {
            PoolNodeKind::Closure { code, captures } => {
                if *code < n {
                    taken[*code] = true;
                }
                mark_pool_vals(captures, &mut taken);
            }
            PoolNodeKind::Dictionary { entries } => {
                for (_, _, pv) in entries {
                    mark_pool_val(pv, &mut taken);
                }
            }
            PoolNodeKind::Tagged { fields, dicts, .. } => {
                mark_pool_vals(fields, &mut taken);
                mark_pool_vals(dicts, &mut taken);
            }
            PoolNodeKind::Record { fields } => {
                for (_, pv) in fields {
                    mark_pool_val(pv, &mut taken);
                }
            }
        }
    }
    taken
}

fn mark_pool_vals(vals: &[PoolVal], taken: &mut [bool]) {
    for pv in vals {
        mark_pool_val(pv, taken);
    }
}

fn mark_pool_val(pv: &PoolVal, taken: &mut [bool]) {
    if let PoolVal::StaticClosure(code) = pv
        && *code < taken.len()
    {
        taken[*code] = true;
    }
}

pub(super) fn pool_val_closure_set(prepared: &Prepared, pv: &PoolVal) -> ClosureSet {
    match pv {
        PoolVal::StaticClosure(code) => ClosureSet::singleton(*code),
        PoolVal::Node(pid) => pool_closure_set(prepared, *pid),
        PoolVal::Immediate(_) | PoolVal::String(_) => ClosureSet::Top,
    }
}

pub(super) fn pool_closure_set(prepared: &Prepared, pool_id: usize) -> ClosureSet {
    match prepared.dict_pool.get(pool_id).map(|e| &e.kind) {
        Some(PoolNodeKind::Closure { code, .. }) => ClosureSet::singleton(*code),
        _ => ClosureSet::Top,
    }
}

pub(super) fn global_closure_set(
    prepared: &Prepared,
    global: usize,
    return_facts: &[ClosureSet],
) -> ClosureSet {
    let Some(&init_code) = prepared.globals.get(global) else {
        return ClosureSet::Top;
    };
    if let Some(init_fn) = prepared.functions.get(init_code)
        && init_fn.params.is_empty()
        && let [
            Instr::Closure {
                dst: c_dst,
                code: fn_code,
                captures,
            },
            Instr::Return { value: r_val },
        ] = init_fn.instructions.as_slice()
        && c_dst == r_val
        && captures.is_empty()
    {
        return ClosureSet::singleton(*fn_code);
    }
    return_facts
        .get(init_code)
        .cloned()
        .unwrap_or(ClosureSet::Top)
}

/// Computes functions reachable from entry/root/held along fast paths (skipping
/// cold guard-fallback regions) so dead curried wrappers do not pollute
/// direct-call parameter sets.
pub(super) fn compute_hot_reachable(prepared: &Prepared) -> Vec<bool> {
    let n = prepared.functions.len();
    let mut seen = vec![false; n];
    let mut queue = VecDeque::new();
    let enqueue = |code: usize, seen: &mut [bool], queue: &mut VecDeque<usize>| {
        if code < seen.len() && !seen[code] {
            seen[code] = true;
            queue.push_back(code);
        }
    };

    if let Some(&entry_code) = prepared.globals.get(prepared.entry) {
        enqueue(entry_code, &mut seen, &mut queue);
    }
    if let Some(root) = prepared.root
        && let Some(&root_code) = prepared.globals.get(root)
    {
        enqueue(root_code, &mut seen, &mut queue);
    }
    for &idx in &prepared.held {
        enqueue(idx, &mut seen, &mut queue);
    }

    while let Some(f_idx) = queue.pop_front() {
        let instrs = &prepared.functions[f_idx].instructions;
        let len = instrs.len();
        let mut pc = 0usize;
        while pc < len {
            match &instrs[pc] {
                Instr::LoadPool {
                    pool_id, hit_pc, ..
                } => {
                    enqueue_pool(prepared, *pool_id, &mut seen, &mut queue);
                    if *hit_pc > pc && *hit_pc <= len {
                        pc = *hit_pc;
                        continue;
                    }
                }
                Instr::ClosureSpec(op) => {
                    enqueue(op.spec_code, &mut seen, &mut queue);
                    if op.hit_pc > pc && op.hit_pc <= len {
                        pc = op.hit_pc;
                        continue;
                    }
                    enqueue(op.base_code, &mut seen, &mut queue);
                }
                Instr::CallDirect(op) | Instr::TailCallDirect(op) => {
                    enqueue(op.code, &mut seen, &mut queue);
                    if op.hit_pc > pc && op.hit_pc <= len {
                        pc = op.hit_pc;
                        continue;
                    }
                }
                Instr::TryCall(op) => {
                    enqueue(op.body_code, &mut seen, &mut queue);
                    enqueue(op.callee_code, &mut seen, &mut queue);
                    enqueue(op.sel_code, &mut seen, &mut queue);
                    if op.hit_pc > pc && op.hit_pc <= len {
                        pc = op.hit_pc;
                        continue;
                    }
                }
                Instr::UnpackOwned { hit_pc, .. } if *hit_pc > pc && *hit_pc <= len => {
                    pc = *hit_pc;
                    continue;
                }
                Instr::Call { code, .. }
                | Instr::TailCall { code, .. }
                | Instr::Loop { code, .. }
                | Instr::FunctionBoundary { code, .. }
                | Instr::Closure { code, .. }
                | Instr::Task { code, .. }
                | Instr::Within { code, .. }
                | Instr::WithOwnerEvidence { code, .. }
                | Instr::GenerateStrict { code, .. }
                | Instr::GenerateLazy { code, .. } => {
                    enqueue(*code, &mut seen, &mut queue);
                }
                Instr::Global { global, .. } => {
                    if let Some(&init_code) = prepared.globals.get(*global) {
                        enqueue(init_code, &mut seen, &mut queue);
                    }
                }
                _ => {}
            }
            pc += 1;
        }
    }
    seen
}

fn enqueue_pool(
    prepared: &Prepared,
    root_id: usize,
    seen: &mut [bool],
    queue: &mut VecDeque<usize>,
) {
    let mut stack = vec![root_id];
    while let Some(id) = stack.pop() {
        let Some(entry) = prepared.dict_pool.get(id) else {
            continue;
        };
        match &entry.kind {
            PoolNodeKind::Closure { code, captures } => {
                if *code < seen.len() && !seen[*code] {
                    seen[*code] = true;
                    queue.push_back(*code);
                }
                for pv in captures {
                    enqueue_pool_val(pv, seen, queue, &mut stack);
                }
            }
            PoolNodeKind::Dictionary { entries } => {
                for (_, _, pv) in entries {
                    enqueue_pool_val(pv, seen, queue, &mut stack);
                }
            }
            PoolNodeKind::Tagged { fields, dicts, .. } => {
                for pv in fields.iter().chain(dicts.iter()) {
                    enqueue_pool_val(pv, seen, queue, &mut stack);
                }
            }
            PoolNodeKind::Record { fields } => {
                for (_, pv) in fields {
                    enqueue_pool_val(pv, seen, queue, &mut stack);
                }
            }
        }
    }
}

fn enqueue_pool_val(
    pv: &PoolVal,
    seen: &mut [bool],
    queue: &mut VecDeque<usize>,
    stack: &mut Vec<usize>,
) {
    match pv {
        PoolVal::StaticClosure(code) => {
            if *code < seen.len() && !seen[*code] {
                seen[*code] = true;
                queue.push_back(*code);
            }
        }
        PoolVal::Node(child) => stack.push(*child),
        PoolVal::Immediate(_) | PoolVal::String(_) => {}
    }
}

#[cfg(test)]
mod tests {
    use super::{ClosureSet, MAX_VM_FAMILY_SIZE};

    #[test]
    fn closure_set_lattice_bounds_family_size_and_absorbs_top() {
        let mut s = ClosureSet::Bottom;
        assert!(s.join_with(&ClosureSet::singleton(3)));
        assert!(!s.join_with(&ClosureSet::singleton(3)));
        assert!(s.join_with(&ClosureSet::singleton(1)));
        assert_eq!(s, ClosureSet::Finite(vec![1, 3]));

        for code in 10..10 + MAX_VM_FAMILY_SIZE {
            s.join_with(&ClosureSet::singleton(code));
        }
        assert_eq!(s, ClosureSet::TooLarge);
        assert!(!s.join_with(&ClosureSet::singleton(99)));
        assert!(s.join_with(&ClosureSet::Top));
        assert_eq!(s, ClosureSet::Top);
        assert!(!s.join_with(&ClosureSet::TooLarge));
    }
}
