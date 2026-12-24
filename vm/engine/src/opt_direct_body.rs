//! Curried function chain analysis and direct multi-argument entry-point
//! synthesis for `#1819`.
//!
//! Recognizes curried chains `f_0 -> f_1 -> ... -> f_{N-1}` (both top-level
//! captureless globals and local capturing `let rec` chains) and synthesizes
//! uncurried entry points that accept captures and arguments directly in
//! registers without allocating intermediate curried closures.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::BinOp;
use flick_core::ir::memory::{Intrinsic, ListIntrinsic, MemorySpan, StringIntrinsic};
use flick_core::numeric::Num;

use super::block_table::compute_block_lengths;
use super::opcode::{CompiledFunction, Instr, MAX_TAIL_ARGS, Prepared};
use super::opt_direct_rec::synthesize_self_rec_direct;
use super::opt_pc::{collect_jump_targets, rewrite_with_pc_map};
use super::opt_short_apply::is_ref_set_partial_wrapper;
use super::opt_slots::{collect_branch_targets, instr_reads_slot, instr_writes_slot};

/// Symbolic origin of one capture slot inside a curried chain `f_0 -> ... -> f_{N-1}`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum CapOrigin {
    /// Capture `idx` of the outermost closure `f_0` (`0..outer_caps`).
    OuterCap(usize),
    /// The outermost closure `f_0` itself (used for local `let rec` self-calls).
    SelfClos,
    /// Parameter `arg_idx` of the curried chain (`0..arity`).
    Arg(usize),
    /// Projected field `field` of parameter `arg_idx` unpacked inside an outer wrapper.
    ArgProj(usize, usize),
}

/// Analyzed curried chain `entry_code -> ... -> leaf_code`.
#[derive(Debug, Clone)]
pub(super) struct CurriedChain {
    pub(super) entry_code: usize,
    pub(super) leaf_code: usize,
    pub(super) outer_caps: usize,
    pub(super) arity: usize,
    pub(super) leaf_caps: Vec<CapOrigin>,
}

impl CurriedChain {
    pub(super) fn has_self_clos(&self) -> bool {
        self.leaf_caps.contains(&CapOrigin::SelfClos)
    }
}

#[derive(Clone, Copy)]
enum WrapVal {
    SelfClos,
    Origin(CapOrigin),
}

/// Analyzes a closure entry point `entry_code` created with `outer_caps`
/// captures to discover its maximal pure curried wrapper chain.
pub(super) fn analyze_curried_chain(
    prepared: &Prepared,
    entry_code: usize,
    outer_caps: usize,
) -> Option<CurriedChain> {
    let entry_fn = prepared.functions.get(entry_code)?;
    if entry_fn.params.len() != 2 || is_ref_set_partial_wrapper(prepared, entry_fn) {
        return None;
    }

    let mut cur_code = entry_code;
    let mut cur_caps: Vec<CapOrigin> = (0..outer_caps).map(CapOrigin::OuterCap).collect();
    let mut visited = BTreeSet::new();
    let mut depth = 0usize;

    while depth < MAX_TAIL_ARGS {
        if !visited.insert(cur_code) {
            return None;
        }
        let func = prepared.functions.get(cur_code)?;
        if func.params.len() != 2 || func.instructions.is_empty() {
            return None;
        }
        if let Some((next_code, next_caps)) =
            match_curried_wrapper(func, &cur_caps, depth, depth == 0)
        {
            if outer_caps + depth + 2 > MAX_TAIL_ARGS {
                break;
            }
            cur_code = next_code;
            cur_caps = next_caps;
            depth += 1;
            continue;
        }
        break;
    }

    let arity = depth + 1;
    if outer_caps + arity > MAX_TAIL_ARGS {
        return None;
    }
    let leaf = prepared.functions.get(cur_code)?;
    // Preserve `Ref.get` / `Ref.set` bytecode shapes for `native::plan::IntLoopPlan`.
    if leaf
        .instructions
        .iter()
        .any(|i| matches!(i, Instr::RefGet { .. } | Instr::RefSet { .. }))
    {
        return None;
    }
    Some(CurriedChain {
        entry_code,
        leaf_code: cur_code,
        outer_caps,
        arity,
        leaf_caps: cur_caps,
    })
}

/// Matches a pure straight-line curried capture-forwarding wrapper function
/// whose sole purpose is to capture arguments/outer-captures into the next
/// curried closure and return it.
#[expect(
    clippy::too_many_lines,
    reason = "single-pass symbolic matcher over curried wrapper prologue instructions"
)]
fn match_curried_wrapper(
    func: &CompiledFunction,
    cur_caps: &[CapOrigin],
    depth: usize,
    allow_self_clos: bool,
) -> Option<(usize, Vec<CapOrigin>)> {
    let len = func.instructions.len();
    if len < 2 || !collect_jump_targets(&func.instructions).is_empty() {
        return None;
    }
    let self_slot = func.params[0];
    let arg_slot = func.params[1];
    let mut self_alive = true;
    let mut arg_projected = false;
    let mut vals: BTreeMap<usize, WrapVal> = BTreeMap::new();
    vals.insert(arg_slot, WrapVal::Origin(CapOrigin::Arg(depth)));

    for ins in &func.instructions[..len - 2] {
        match ins {
            Instr::Project { dst, object, field }
                if *object == self_slot && self_alive && *dst != self_slot =>
            {
                let orig = *cur_caps.get(*field)?;
                vals.insert(*dst, WrapVal::Origin(orig));
            }
            Instr::ProjectOwned { dst, object, field }
                if *object == self_slot && self_alive && *dst != self_slot =>
            {
                let orig = *cur_caps.get(*field)?;
                self_alive = false;
                vals.insert(*dst, WrapVal::Origin(orig));
            }
            Instr::Project { dst, object, field }
                if *object == arg_slot
                    && vals.contains_key(&arg_slot)
                    && *dst != self_slot
                    && *dst != arg_slot =>
            {
                arg_projected = true;
                vals.insert(*dst, WrapVal::Origin(CapOrigin::ArgProj(depth, *field)));
            }
            Instr::ProjectOwned { dst, object, field }
                if *object == arg_slot
                    && vals.contains_key(&arg_slot)
                    && *dst != self_slot
                    && *dst != arg_slot =>
            {
                arg_projected = true;
                vals.remove(&arg_slot);
                vals.insert(*dst, WrapVal::Origin(CapOrigin::ArgProj(depth, *field)));
            }
            Instr::Drop { src } if *src == self_slot && self_alive => {
                self_alive = false;
            }
            Instr::Drop { src } if vals.contains_key(src) => {
                vals.remove(src);
            }
            Instr::Dup { src, dst }
                if *dst != self_slot && !(*src == arg_slot && arg_projected) =>
            {
                let v = if *src == self_slot && self_alive {
                    WrapVal::SelfClos
                } else {
                    *vals.get(src)?
                };
                vals.insert(*dst, v);
            }
            Instr::Move { dst, src }
                if *dst != self_slot && !(*src == arg_slot && arg_projected) =>
            {
                let v = if *src == self_slot && self_alive {
                    self_alive = false;
                    WrapVal::SelfClos
                } else {
                    vals.remove(src)?
                };
                vals.insert(*dst, v);
            }
            _ => return None,
        }
    }

    let Instr::Closure {
        dst,
        code: next_code,
        captures,
    } = &func.instructions[len - 2]
    else {
        return None;
    };
    let Instr::Return { value } = &func.instructions[len - 1] else {
        return None;
    };
    if value != dst {
        return None;
    }

    let mut next_caps = Vec::with_capacity(captures.len());
    for &c in captures {
        let v = if c == self_slot && self_alive {
            self_alive = false;
            WrapVal::SelfClos
        } else {
            vals.remove(&c)?
        };
        match v {
            WrapVal::Origin(orig) => next_caps.push(orig),
            WrapVal::SelfClos if allow_self_clos => next_caps.push(CapOrigin::SelfClos),
            WrapVal::SelfClos => return None,
        }
    }
    if self_alive || !vals.is_empty() {
        return None;
    }
    Some((*next_code, next_caps))
}

/// Checks whether an intervening instruction between parts of a curried call
/// is strictly pure, non-faulting, and safe to execute before the guarded
/// direct call (preserving exact semantics on both hit and guard miss).
pub(super) fn is_hoistable_arg_instr(instr: &Instr) -> bool {
    match instr {
        Instr::Literal { .. }
        | Instr::String { .. }
        | Instr::BigInt { .. }
        | Instr::Label { .. }
        | Instr::Dup { .. }
        | Instr::Move { .. }
        | Instr::Drop { .. }
        | Instr::Not { .. }
        | Instr::Neg { .. }
        | Instr::Construct { .. }
        | Instr::DropReuse { .. }
        | Instr::Reuse { .. }
        | Instr::ReuseRecord { .. }
        | Instr::Record { .. }
        | Instr::Project { .. }
        | Instr::ProjectOwned { .. }
        | Instr::Field { .. }
        | Instr::FieldSlot { .. }
        | Instr::Closure { .. }
        | Instr::VarGet { .. }
        | Instr::ReadCell { .. }
        | Instr::IntBit { .. }
        | Instr::Primitive {
            kind:
                Intrinsic::List(ListIntrinsic::Get | ListIntrinsic::Length)
                | Intrinsic::String(
                    StringIntrinsic::CharCodeAt
                    | StringIntrinsic::CodePointAt
                    | StringIntrinsic::CharAt
                    | StringIntrinsic::At,
                ),
            ..
        } => true,
        Instr::Binary { op, .. } | Instr::Compute { op, .. } => {
            !matches!(op, BinOp::Arith(_, Num::BigInt))
        }
        _ => false,
    }
}

/// Synthesizes an uncurried direct entry point for `chain`.
///
/// When `chain.has_self_clos()` is true (local `let rec` with `arity >= 2`),
/// `direct_code` is the index this function will be placed at so internal
/// saturated self-calls rewrite straight to `CallDirect` / `TailCallDirect`.
pub(super) fn synthesize_direct_function(
    prepared: &Prepared,
    chain: &CurriedChain,
    direct_code: usize,
) -> Option<CompiledFunction> {
    if chain.has_self_clos() {
        if chain.arity < 2 {
            return None;
        }
        synthesize_self_rec_direct(prepared, chain, direct_code)
    } else {
        synthesize_plain_direct(prepared, chain)
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "single-pass entry unpack and slot binding for uncurried entry point"
)]
fn synthesize_plain_direct(prepared: &Prepared, chain: &CurriedChain) -> Option<CompiledFunction> {
    let leaf = prepared.functions.get(chain.leaf_code)?;
    let self_slot = leaf.params[0];
    let last_arg_slot = leaf.params[1];
    let len = leaf.instructions.len();
    let branch_targets = collect_branch_targets(&leaf.instructions);
    let mut entry_end = len;
    for (pc, ins) in leaf.instructions.iter().enumerate() {
        if (pc > 0 && branch_targets.contains(&pc)) || ins.meta().control.ends_block() {
            entry_end = pc;
            break;
        }
    }

    // Special case: `leaf_caps` empty and `self_slot` is only ever `Drop`ped
    // (possibly inside branches). Delete all `Drop { src: self_slot }`.
    if chain.leaf_caps.is_empty() && chain.arity == 1 {
        let only_drops = leaf.instructions.iter().all(|ins| {
            !instr_writes_slot(ins, self_slot)
                && (!instr_reads_slot(ins, self_slot)
                    || matches!(ins, Instr::Drop { src } if *src == self_slot))
        });
        if !only_drops {
            return None;
        }
        let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = Vec::with_capacity(len);
        for pc in 0..len {
            if matches!(leaf.instructions[pc], Instr::Drop { src } if src == self_slot) {
                repls.push(Vec::new());
            } else {
                repls.push(vec![(leaf.instructions[pc].clone(), leaf.spans[pc])]);
            }
        }
        let (instrs, spans) = rewrite_with_pc_map(repls, &[]);
        let block_len = compute_block_lengths(&instrs);
        return Some(CompiledFunction {
            params: vec![last_arg_slot],
            slots: leaf.slots,
            instructions: instrs,
            spans,
            debug: leaf.debug.clone(),
            reserve: None,
            block_len,
        });
    }

    // General case: `self_slot` is unpacked in the straight-line entry prefix
    // and never touched after `self_death_pc`.
    let mut self_death_pc: Option<usize> = None;
    let mut projs: Vec<(usize, usize, usize)> = Vec::new(); // (pc, dst, field)
    for (pc, ins) in leaf.instructions.iter().enumerate().take(entry_end) {
        if !instr_reads_slot(ins, self_slot) && !instr_writes_slot(ins, self_slot) {
            continue;
        }
        if self_death_pc.is_some() {
            return None;
        }
        match ins {
            Instr::Project { dst, object, field }
                if *object == self_slot && *dst != self_slot && *field < chain.leaf_caps.len() =>
            {
                projs.push((pc, *dst, *field));
            }
            Instr::ProjectOwned { dst, object, field }
                if *object == self_slot && *dst != self_slot && *field < chain.leaf_caps.len() =>
            {
                projs.push((pc, *dst, *field));
                self_death_pc = Some(pc);
            }
            Instr::Drop { src } if *src == self_slot => {
                self_death_pc = Some(pc);
            }
            _ => return None,
        }
    }
    let death_pc = self_death_pc?;
    if leaf.instructions[entry_end..]
        .iter()
        .any(|ins| instr_reads_slot(ins, self_slot) || instr_writes_slot(ins, self_slot))
    {
        return None;
    }

    // Map each incoming parameter origin `0..(outer_caps + arity - 1)` to its projections.
    // Supports both whole params (`OuterCap(i)` / `Arg(a)`) and wrapper-unpacked
    // aggregate params (`ArgProj(a, field)`).
    let incoming_count = chain.outer_caps + chain.arity - 1;
    let mut whole_uses: Vec<Vec<(usize, usize)>> = vec![Vec::new(); incoming_count];
    let mut proj_uses: Vec<Vec<(usize, usize, usize)>> = vec![Vec::new(); incoming_count];
    for &(pc, dst, field) in &projs {
        match chain.leaf_caps[field] {
            CapOrigin::OuterCap(i) if i < chain.outer_caps => whole_uses[i].push((pc, dst)),
            CapOrigin::Arg(a) if a + 1 < chain.arity => {
                whole_uses[chain.outer_caps + a].push((pc, dst));
            }
            CapOrigin::ArgProj(a, sub_field) if a + 1 < chain.arity => {
                proj_uses[chain.outer_caps + a].push((pc, dst, sub_field));
            }
            _ => return None,
        }
    }
    for p_idx in 0..incoming_count {
        if !whole_uses[p_idx].is_empty() && !proj_uses[p_idx].is_empty() {
            return None;
        }
    }

    let mut next_slot = leaf.slots;
    let mut params = Vec::with_capacity(incoming_count + 1);
    let mut chosen_slots: BTreeSet<usize> = BTreeSet::from([last_arg_slot]);
    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = leaf
        .instructions
        .iter()
        .zip(&leaf.spans)
        .map(|(ins, &sp)| vec![(ins.clone(), sp)])
        .collect();
    if matches!(leaf.instructions[death_pc], Instr::Drop { src } if src == self_slot) {
        repls[death_pc].clear();
    }

    let mut death_drops: Vec<(Instr, Option<MemorySpan>)> = Vec::new();
    for p_idx in 0..incoming_count {
        if !proj_uses[p_idx].is_empty() {
            let s = next_slot;
            next_slot += 1;
            params.push(s);
            let p_list = &proj_uses[p_idx];
            let last_i = p_list.len() - 1;
            for (i, &(proj_pc, dst, sub_field)) in p_list.iter().enumerate() {
                let ins = if i == last_i {
                    Instr::ProjectOwned {
                        dst,
                        object: s,
                        field: sub_field,
                    }
                } else {
                    Instr::Project {
                        dst,
                        object: s,
                        field: sub_field,
                    }
                };
                repls[proj_pc] = vec![(ins, leaf.spans[proj_pc])];
            }
            continue;
        }
        let uses = &whole_uses[p_idx];
        match uses.as_slice() {
            [] => {
                let s = next_slot;
                next_slot += 1;
                params.push(s);
                death_drops.push((Instr::Drop { src: s }, leaf.spans[death_pc]));
            }
            &[(proj_pc, dst)] => {
                let can_bind_direct = !chosen_slots.contains(&dst)
                    && leaf.instructions[..proj_pc]
                        .iter()
                        .all(|ins| !instr_reads_slot(ins, dst) && !instr_writes_slot(ins, dst));
                if can_bind_direct {
                    chosen_slots.insert(dst);
                    params.push(dst);
                    repls[proj_pc].clear();
                } else {
                    let s = next_slot;
                    next_slot += 1;
                    params.push(s);
                    repls[proj_pc] = vec![(Instr::Move { dst, src: s }, leaf.spans[proj_pc])];
                }
            }
            many => {
                let s = next_slot;
                next_slot += 1;
                params.push(s);
                let last_idx = many.len() - 1;
                for (i, &(proj_pc, dst)) in many.iter().enumerate() {
                    let ins = if i < last_idx {
                        Instr::Dup { src: s, dst }
                    } else {
                        Instr::Move { dst, src: s }
                    };
                    repls[proj_pc] = vec![(ins, leaf.spans[proj_pc])];
                }
            }
        }
    }
    params.push(last_arg_slot);
    if !death_drops.is_empty() {
        repls[death_pc].extend(death_drops);
    }

    let (instrs, spans) = rewrite_with_pc_map(repls, &[]);
    // Unwrap a pure tail-forwarding stub `[TailCall(dst, target, args), Return(dst)]`
    // (emitted by Flick whenever a function body starts with a `match` helper) so
    // direct calls enter the worker directly with zero stub dispatch.
    if let [
        Instr::TailCall {
            dst,
            code: target,
            args,
        },
        Instr::Return { value },
    ] = instrs.as_slice()
        && value == dst
        && *args == params
        && let Some(target_fn) = prepared.functions.get(*target)
        && target_fn.params.len() == params.len()
    {
        return Some(target_fn.clone());
    }
    let block_len = compute_block_lengths(&instrs);
    Some(CompiledFunction {
        params,
        slots: next_slot,
        instructions: instrs,
        spans,
        debug: leaf.debug.clone(),
        reserve: None,
        block_len,
    })
}

/// True when `func` is a 1-arg captureless effect-operation shim
/// `[Drop(self), Perform { dicts: [], args: [arg] }, Return(dst)]` that
/// `opt_scalar_pass` / `opt_unit_memo` fuse directly into zero-frame
/// `PerformScalar` / `PerformUnitMemo`.
pub(super) fn is_unary_perform_shim(func: &CompiledFunction) -> bool {
    if func.params.len() != 2 || func.instructions.len() != 3 {
        return false;
    }
    let (self_slot, arg_slot) = (func.params[0], func.params[1]);
    matches!(
        &func.instructions[..],
        [
            Instr::Drop { src },
            Instr::Perform {
                dst,
                dicts,
                args,
                ..
            },
            Instr::Return { value },
        ] if *src == self_slot
            && dicts.is_empty()
            && args.as_slice() == [arg_slot]
            && value == dst
    )
}
