//! Intra- and inter-procedural closure-family dataflow analysis for [`super`] (`#2560`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::super::opcode::{Instr, PoolNodeKind, Prepared};
use super::super::opt_slots::instr_dst;
use super::lattice::{
    ClosureSet, compute_address_taken, compute_hot_reachable, global_closure_set, pool_closure_set,
    pool_val_closure_set,
};

const MAX_INTERPROC_ROUNDS: usize = 6;
const MAX_ANALYZED_SLOTS: usize = 1024;
const MAX_ANALYZED_INSTRS: usize = 2048;

pub(super) struct ProgramClosureFacts {
    /// For each `(func_idx, pc)` that is an `Apply` or `TailApply`, the inferred
    /// [`ClosureSet`] of its `function` slot on entry to `pc`.
    pub(super) apply_callees: Vec<BTreeMap<usize, ClosureSet>>,
}

struct InterprocState {
    address_taken: Vec<bool>,
    param_facts: Vec<Vec<ClosureSet>>,
    capture_facts: Vec<Vec<ClosureSet>>,
    return_facts: Vec<ClosureSet>,
}

impl InterprocState {
    fn join_capture(&mut self, code: usize, field: usize, val: &ClosureSet) -> bool {
        let Some(caps) = self.capture_facts.get_mut(code) else {
            return false;
        };
        if caps.len() <= field {
            caps.resize(field + 1, ClosureSet::Bottom);
        }
        caps[field].join_with(val)
    }

    fn propagate_call_args(&mut self, callee: usize, args: &[usize], state: &[ClosureSet]) -> bool {
        if callee >= self.address_taken.len() || self.address_taken[callee] {
            return false;
        }
        let Some(params) = self.param_facts.get_mut(callee) else {
            return false;
        };
        if args.len() != params.len() {
            return false;
        }
        let mut changed = false;
        for (p_idx, &arg_slot) in args.iter().enumerate() {
            let arg_cs = state.get(arg_slot).cloned().unwrap_or(ClosureSet::Top);
            if params[p_idx].join_with(&arg_cs) {
                changed = true;
            }
        }
        changed
    }
}

pub(super) fn analyze_program_closures(prepared: &Prepared) -> ProgramClosureFacts {
    let n = prepared.functions.len();
    let address_taken = compute_address_taken(prepared);
    let hot_reachable = compute_hot_reachable(prepared);

    let param_facts: Vec<Vec<ClosureSet>> = prepared
        .functions
        .iter()
        .enumerate()
        .map(|(f_idx, func)| {
            let init = if address_taken[f_idx] {
                ClosureSet::Top
            } else {
                ClosureSet::Bottom
            };
            vec![init; func.params.len()]
        })
        .collect();
    let mut inter = InterprocState {
        address_taken,
        param_facts,
        capture_facts: vec![Vec::new(); n],
        return_facts: vec![ClosureSet::Bottom; n],
    };
    seed_pool_captures(prepared, &mut inter);

    let mut apply_callees: Vec<BTreeMap<usize, ClosureSet>> = vec![BTreeMap::new(); n];
    for _round in 0..MAX_INTERPROC_ROUNDS {
        let mut interproc_changed = false;
        for f_idx in 0..n {
            if !hot_reachable[f_idx] {
                continue;
            }
            let func = &prepared.functions[f_idx];
            if func.instructions.is_empty()
                || func.instructions.len() > MAX_ANALYZED_INSTRS
                || func.slots > MAX_ANALYZED_SLOTS
            {
                if inter.return_facts[f_idx].join_with(&ClosureSet::Top) {
                    interproc_changed = true;
                }
                continue;
            }
            apply_callees[f_idx].clear();
            let changed =
                analyze_function_cfg(prepared, f_idx, &mut inter, &mut apply_callees[f_idx]);
            interproc_changed |= changed;
        }
        if !interproc_changed {
            break;
        }
    }

    ProgramClosureFacts { apply_callees }
}

fn seed_pool_captures(prepared: &Prepared, inter: &mut InterprocState) {
    for entry in &prepared.dict_pool {
        if let PoolNodeKind::Closure { code, captures } = &entry.kind {
            for (idx, pv) in captures.iter().enumerate() {
                let cs = pool_val_closure_set(prepared, pv);
                inter.join_capture(*code, idx, &cs);
            }
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "single CFG dataflow worklist tracking per-slot bounded closure families and captures"
)]
fn analyze_function_cfg(
    prepared: &Prepared,
    func_idx: usize,
    inter: &mut InterprocState,
    apply_out: &mut BTreeMap<usize, ClosureSet>,
) -> bool {
    let func = &prepared.functions[func_idx];
    let len = func.instructions.len();
    let slots = func.slots;

    let mut self_slots = BTreeSet::new();
    if !inter.capture_facts[func_idx].is_empty()
        && let Some(&p0) = func.params.first()
    {
        self_slots.insert(p0);
        for instr in &func.instructions {
            if let Instr::Dup { src, dst } | Instr::Move { src, dst } = instr
                && self_slots.contains(src)
            {
                self_slots.insert(*dst);
            }
        }
    }

    let mut in_states: Vec<Option<Vec<ClosureSet>>> = vec![None; len];
    let mut entry_state = vec![ClosureSet::Bottom; slots];
    for (p_idx, &slot) in func.params.iter().enumerate() {
        if slot < slots {
            entry_state[slot] = inter.param_facts[func_idx]
                .get(p_idx)
                .cloned()
                .unwrap_or(ClosureSet::Top);
        }
    }
    in_states[0] = Some(entry_state);

    let mut queue = VecDeque::new();
    let mut in_queue = vec![false; len];
    queue.push_back(0usize);
    in_queue[0] = true;

    let mut interproc_changed = false;
    let mut steps = 0usize;
    let max_steps = len.saturating_mul(16).max(64);

    while let Some(pc) = queue.pop_front() {
        in_queue[pc] = false;
        steps += 1;
        if steps > max_steps {
            break;
        }
        let Some(mut state) = in_states[pc].clone() else {
            continue;
        };
        let instr = &func.instructions[pc];

        if let Instr::Apply { function, .. } | Instr::TailApply { function, .. } = instr {
            let cs = state.get(*function).cloned().unwrap_or(ClosureSet::Top);
            apply_out
                .entry(pc)
                .or_insert(ClosureSet::Bottom)
                .join_with(&cs);
        }

        // Propagate inter-procedural arguments, closure captures, and returns.
        match instr {
            Instr::Return { value } => {
                let rv = state.get(*value).cloned().unwrap_or(ClosureSet::Top);
                if inter.return_facts[func_idx].join_with(&rv) {
                    interproc_changed = true;
                }
            }
            Instr::ReturnUnit => {
                if inter.return_facts[func_idx].join_with(&ClosureSet::Top) {
                    interproc_changed = true;
                }
            }
            Instr::Closure { code, captures, .. } => {
                for (c_idx, &cap_slot) in captures.iter().enumerate() {
                    let cs = state.get(cap_slot).cloned().unwrap_or(ClosureSet::Top);
                    interproc_changed |= inter.join_capture(*code, c_idx, &cs);
                }
            }
            Instr::ClosureSpec(op) => {
                for (out_idx, &kept_idx) in op.kept_captures.iter().enumerate() {
                    let cs = op
                        .captures
                        .get(kept_idx)
                        .and_then(|&s| state.get(s))
                        .cloned()
                        .unwrap_or(ClosureSet::Top);
                    interproc_changed |= inter.join_capture(op.spec_code, out_idx, &cs);
                }
                let base_off = op.kept_captures.len();
                for h_idx in 0..op.hoisted.len() {
                    interproc_changed |=
                        inter.join_capture(op.spec_code, base_off + h_idx, &ClosureSet::Top);
                }
            }
            Instr::Call { code, args, .. }
            | Instr::TailCall { code, args, .. }
            | Instr::Loop { code, args, .. }
            | Instr::FunctionBoundary { code, args, .. } => {
                interproc_changed |= inter.propagate_call_args(*code, args, &state);
            }
            Instr::CallDirect(op) | Instr::TailCallDirect(op) => {
                interproc_changed |= inter.propagate_call_args(op.code, &op.args, &state);
            }
            Instr::TryCall(op) => {
                interproc_changed |= inter.propagate_call_args(op.callee_code, &op.args, &state);
            }
            _ => {}
        }

        // Follow fast-path skip edges directly to `hit_pc` without polluting
        // hot-path closure sets from cold guard-fallback regions.
        match instr {
            Instr::LoadPool {
                dst,
                pool_id,
                hit_pc,
            } if *hit_pc > pc && *hit_pc < len => {
                if *dst < slots {
                    state[*dst] = pool_closure_set(prepared, *pool_id);
                }
                join_successor(*hit_pc, &state, &mut in_states, &mut queue, &mut in_queue);
                continue;
            }
            Instr::ClosureSpec(op) if op.hit_pc > pc && op.hit_pc < len => {
                if op.dst < slots {
                    state[op.dst] = ClosureSet::singleton(op.spec_code);
                }
                join_successor(op.hit_pc, &state, &mut in_states, &mut queue, &mut in_queue);
                continue;
            }
            Instr::CallDirect(op) | Instr::TailCallDirect(op)
                if op.hit_pc > pc && op.hit_pc < len =>
            {
                apply_call_direct_dsts(op.code, &op.dsts, &inter.return_facts, &mut state);
                join_successor(op.hit_pc, &state, &mut in_states, &mut queue, &mut in_queue);
                continue;
            }
            Instr::TryCall(op) if op.hit_pc > pc && op.hit_pc < len => {
                if op.dst < slots {
                    state[op.dst] = inter
                        .return_facts
                        .get(op.callee_code)
                        .cloned()
                        .unwrap_or(ClosureSet::Top);
                }
                join_successor(op.hit_pc, &state, &mut in_states, &mut queue, &mut in_queue);
                continue;
            }
            Instr::UnpackOwned { dsts, hit_pc, .. } if *hit_pc > pc && *hit_pc < len => {
                for &(_, d) in dsts {
                    if d < slots {
                        state[d] = ClosureSet::Top;
                    }
                }
                join_successor(*hit_pc, &state, &mut in_states, &mut queue, &mut in_queue);
                continue;
            }
            _ => {}
        }

        step_slot_transfer(
            prepared,
            &self_slots,
            instr,
            &inter.capture_facts[func_idx],
            &inter.return_facts,
            &mut state,
        );

        let mut succs = BTreeSet::new();
        if !instr.meta().control.ends_block() && pc + 1 < len {
            succs.insert(pc + 1);
        }
        instr.for_each_pc_target(|t| {
            if t < len {
                succs.insert(t);
            }
        });
        for s_pc in succs {
            join_successor(s_pc, &state, &mut in_states, &mut queue, &mut in_queue);
        }
    }

    interproc_changed
}

fn apply_call_direct_dsts(
    code: usize,
    dsts: &[usize],
    return_facts: &[ClosureSet],
    state: &mut [ClosureSet],
) {
    if dsts.len() == 1 {
        let d = dsts[0];
        if d < state.len() {
            state[d] = return_facts.get(code).cloned().unwrap_or(ClosureSet::Top);
        }
    } else {
        for &d in dsts {
            if d < state.len() {
                state[d] = ClosureSet::Top;
            }
        }
    }
}

fn step_slot_transfer(
    prepared: &Prepared,
    self_slots: &BTreeSet<usize>,
    instr: &Instr,
    self_captures: &[ClosureSet],
    return_facts: &[ClosureSet],
    state: &mut [ClosureSet],
) {
    match instr {
        Instr::Closure { dst, code, .. } => {
            if *dst < state.len() {
                state[*dst] = ClosureSet::singleton(*code);
            }
        }
        Instr::ClosureSpec(op) => {
            if op.dst < state.len() {
                state[op.dst] = ClosureSet::singleton(op.spec_code);
            }
        }
        Instr::LoadPool { dst, pool_id, .. } => {
            if *dst < state.len() {
                state[*dst] = pool_closure_set(prepared, *pool_id);
            }
        }
        Instr::Global { dst, global } => {
            if *dst < state.len() {
                state[*dst] = global_closure_set(prepared, *global, return_facts);
            }
        }
        Instr::Project { dst, object, field } | Instr::ProjectOwned { dst, object, field } => {
            let val = if self_slots.contains(object) {
                self_captures
                    .get(*field)
                    .cloned()
                    .unwrap_or(ClosureSet::Top)
            } else {
                ClosureSet::Top
            };
            if *dst < state.len() {
                state[*dst] = val;
            }
        }
        Instr::Dup { src, dst } | Instr::Move { src, dst } => {
            let val = state.get(*src).cloned().unwrap_or(ClosureSet::Top);
            if *dst < state.len() {
                state[*dst] = val;
            }
        }
        Instr::Call { dst, code, .. }
        | Instr::TailCall { dst, code, .. }
        | Instr::Loop { dst, code, .. }
        | Instr::FunctionBoundary { dst, code, .. } => {
            if *dst < state.len() {
                state[*dst] = return_facts.get(*code).cloned().unwrap_or(ClosureSet::Top);
            }
        }
        Instr::CallDirect(op) | Instr::TailCallDirect(op) => {
            apply_call_direct_dsts(op.code, &op.dsts, return_facts, state);
        }
        Instr::Apply { dst, function, .. } | Instr::TailApply { dst, function, .. } => {
            let out = match state.get(*function) {
                Some(ClosureSet::Finite(codes)) => {
                    let mut acc = ClosureSet::Bottom;
                    for &c in codes {
                        acc.join_with(return_facts.get(c).unwrap_or(&ClosureSet::Top));
                    }
                    acc
                }
                Some(ClosureSet::Bottom) => ClosureSet::Bottom,
                Some(ClosureSet::TooLarge) => ClosureSet::TooLarge,
                Some(ClosureSet::Top) | None => ClosureSet::Top,
            };
            if *dst < state.len() {
                state[*dst] = out;
            }
        }
        Instr::Drop { src } => {
            if *src < state.len() {
                state[*src] = ClosureSet::Bottom;
            }
        }
        other => {
            if let Some(d) = instr_dst(other)
                && d < state.len()
            {
                state[d] = ClosureSet::Top;
            }
        }
    }
}

fn join_successor(
    target: usize,
    incoming: &[ClosureSet],
    in_states: &mut [Option<Vec<ClosureSet>>],
    queue: &mut VecDeque<usize>,
    in_queue: &mut [bool],
) {
    let changed = match &mut in_states[target] {
        None => {
            in_states[target] = Some(incoming.to_vec());
            true
        }
        Some(cur) => {
            let mut any = false;
            for (c, inc) in cur.iter_mut().zip(incoming) {
                any |= c.join_with(inc);
            }
            any
        }
    };
    if changed && !in_queue[target] {
        in_queue[target] = true;
        queue.push_back(target);
    }
}
