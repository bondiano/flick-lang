//! Target-worker dictionary specialization synthesis for [`super::opt_dict_spec`].
//!
//! Splits worker analysis and method lowering (`PrimitiveCompare` vs direct
//! 2-argument `Call`) from caller rewriting to stay under the 20 KB file budget.

use flick_core::ir::memory::{CodeId, Intrinsic, MemorySpan};

use super::block_table::compute_block_lengths;
use super::opcode::{CompiledFunction, Instr, PoolNodeKind, PoolVal, Prepared};
use super::opt_dict_spec::{call_or_tail_instr, push_unique_guards};
use super::opt_direct_body::{
    analyze_curried_chain, is_hoistable_arg_instr, synthesize_direct_function,
};
use super::opt_join_calls::has_distinct_elements;
use super::opt_pc::{
    collect_target_counts, compute_fallback_pcs, is_self_contained_span, rewrite_with_pc_map,
    slot_dead_from_pcs,
};
use super::opt_scalar_pass::match_static_global_closure;
use super::opt_slots::{instr_reads_slot, instr_writes_slot};
use super::opt_synth::{MAX_DICT_SPEC_FUNCTIONS, can_synth, register_synth_function};

fn touches_any(ins: &Instr, slots: &[usize]) -> bool {
    slots
        .iter()
        .any(|&s| instr_reads_slot(ins, s) || instr_writes_slot(ins, s))
}

struct StubInfo {
    target: usize,
    perm: Vec<usize>,
    extra_guards: Vec<(usize, usize)>,
}

fn match_forwarding_stub(func: &CompiledFunction, self_code: usize) -> Option<StubInfo> {
    if !has_distinct_elements(&func.params) {
        return None;
    }
    let (target, args, extra_guards) = match func.instructions.as_slice() {
        [Instr::TailCall { dst, code, args }, Instr::Return { value }]
            if value == dst && *code != self_code =>
        {
            (*code, args.as_slice(), Vec::new())
        }
        [Instr::TailCallDirect(op), ..]
            if op.code != self_code
                && op.dsts.len() == 1
                && op.hit_pc < func.instructions.len()
                && matches!(
                    &func.instructions[op.hit_pc..],
                    [Instr::Return { value }] if *value == op.dsts[0]
                ) =>
        {
            (op.code, op.args.as_slice(), op.guard_globals.clone())
        }
        _ => return None,
    };
    if args.len() != func.params.len() {
        return None;
    }
    let mut perm = Vec::with_capacity(args.len());
    let mut used = vec![false; func.params.len()];
    for &arg in args {
        let pos = func.params.iter().position(|&p| p == arg)?;
        if used[pos] {
            return None;
        }
        used[pos] = true;
        perm.push(pos);
    }
    Some(StubInfo {
        target,
        perm,
        extra_guards,
    })
}

/// Folds `CallDirect` / `TailCallDirect` sites targeting pure tail-forwarding
/// permutation stubs directly to the underlying worker, unioning guards.
#[cfg_attr(target_arch = "wasm32", inline(never))]
pub(super) fn fold_direct_forwarding_stubs(prepared: &mut Prepared) {
    let stubs: Vec<Option<StubInfo>> = (0..prepared.functions.len())
        .map(|c| match_forwarding_stub(&prepared.functions[c], c))
        .collect();
    if stubs.iter().all(Option::is_none) {
        return;
    }
    for func in &mut prepared.functions {
        let fallback_pcs = compute_fallback_pcs(&func.instructions);
        for (pc, ins) in func.instructions.iter_mut().enumerate() {
            if fallback_pcs[pc] {
                continue;
            }
            let (Instr::CallDirect(op) | Instr::TailCallDirect(op)) = ins else {
                continue;
            };
            let (mut cur_code, mut cur_args, mut cur_guards) =
                (op.code, op.args.clone(), op.guard_globals.clone());
            let mut changed = false;
            for _ in 0..8 {
                let Some(Some(stub)) = stubs.get(cur_code) else {
                    break;
                };
                if stub.perm.len() != cur_args.len() {
                    break;
                }
                cur_args = stub.perm.iter().map(|&idx| cur_args[idx]).collect();
                push_unique_guards(&mut cur_guards, &stub.extra_guards);
                cur_code = stub.target;
                changed = true;
            }
            if changed {
                op.code = cur_code;
                op.args = cur_args;
                op.guard_globals = cur_guards;
            }
        }
    }
}

fn is_direct_prim_compare_body(func: &CompiledFunction) -> bool {
    if func.params.len() != 2 {
        return false;
    }
    let (p0, p1) = (func.params[0], func.params[1]);
    matches!(
        func.instructions.as_slice(),
        [
            Instr::Primitive {
                dst,
                kind: Intrinsic::PrimitiveCompare,
                args,
            },
            Instr::Return { value },
        ] if value == dst && args.as_slice() == [p0, p1]
    )
}

fn global_is_prim_compare(prepared: &Prepared, g_idx: usize) -> Option<usize> {
    let (init_code, entry_code) = match_static_global_closure(prepared, g_idx)?;
    let chain = analyze_curried_chain(prepared, entry_code, 0)?;
    if chain.arity != 2 || chain.has_self_clos() {
        return None;
    }
    let direct = synthesize_direct_function(prepared, &chain, 0)?;
    is_direct_prim_compare_body(&direct).then_some(init_code)
}

fn match_prim_compare_direct(
    prepared: &Prepared,
    func: &CompiledFunction,
) -> Option<Vec<(usize, usize)>> {
    if func.params.len() != 2 {
        return None;
    }
    let (p0, p1) = (func.params[0], func.params[1]);
    if is_direct_prim_compare_body(func) {
        return Some(Vec::new());
    }
    match func.instructions.as_slice() {
        [
            Instr::Global { dst: g_s, global },
            Instr::Apply {
                dst: t,
                function: f1,
                argument: a0,
            },
            Instr::TailApply {
                dst: r,
                function: f2,
                argument: a1,
            },
            Instr::Return { value },
        ] if f1 == g_s && *a0 == p0 && f2 == t && *a1 == p1 && value == r => {
            let init_code = global_is_prim_compare(prepared, *global)?;
            Some(vec![(*global, init_code)])
        }
        [Instr::TailCallDirect(op), ..]
            if op.dsts.len() == 1
                && op.args.as_slice() == [p0, p1]
                && matches!(
                    func.instructions.get(op.hit_pc),
                    Some(Instr::Return { value }) if *value == op.dsts[0]
                )
                && prepared
                    .functions
                    .get(op.code)
                    .is_some_and(is_direct_prim_compare_body) =>
        {
            Some(op.guard_globals.clone())
        }
        [
            Instr::Global { dst: g_s, global },
            Instr::GuardInlined {
                callee: Some((c1, _)),
                ..
            },
            Instr::Drop { src: d1 },
            Instr::Move { dst: m0, src: s0 },
            Instr::Jump { target },
            ..,
        ] if c1 == g_s && d1 == g_s && *s0 == p0 => {
            let init_code = global_is_prim_compare(prepared, *global)?;
            if matches!(
                func.instructions.get(*target..),
                Some([
                    Instr::Primitive {
                        dst,
                        kind: Intrinsic::PrimitiveCompare,
                        args,
                    },
                    Instr::Return { value },
                    ..,
                ]) if value == dst && args.as_slice() == [*m0, p1]
            ) {
                Some(vec![(*global, init_code)])
            } else {
                None
            }
        }
        _ => None,
    }
}

enum MethodAction {
    PrimCompare(Vec<(usize, usize)>),
    DirectBinary(CompiledFunction, usize),
}

fn analyze_binary_method(prepared: &Prepared, m_code: usize) -> Option<MethodAction> {
    let chain = analyze_curried_chain(prepared, m_code, 0)?;
    if chain.arity != 2 || chain.has_self_clos() {
        return None;
    }
    let direct_fn = synthesize_direct_function(prepared, &chain, 0)?;
    if let Some(guards) = match_prim_compare_direct(prepared, &direct_fn) {
        Some(MethodAction::PrimCompare(guards))
    } else {
        Some(MethodAction::DirectBinary(direct_fn, chain.leaf_code))
    }
}

struct MethodApplyMatch {
    end_pc: usize,
    hoisted_pcs: Vec<usize>,
    arg_a: usize,
    arg_b: usize,
    res_dst: usize,
    is_tail: bool,
}

fn match_method_binary_apply(
    instrs: &[Instr],
    method_pc: usize,
    m_slot: usize,
    dict_param: usize,
    target_counts: &[usize],
) -> Option<MethodApplyMatch> {
    let len = instrs.len();
    let mut hoisted = Vec::new();
    let mut pc = method_pc + 1;

    let (t_slot, arg_a) = loop {
        if pc >= len || target_counts[pc] != 0 {
            return None;
        }
        match instrs[pc] {
            Instr::Apply {
                dst,
                function,
                argument,
            } if function == m_slot => {
                if [m_slot, dict_param].contains(&argument)
                    || [m_slot, argument, dict_param].contains(&dst)
                {
                    return None;
                }
                pc += 1;
                break (dst, argument);
            }
            ref ins if is_hoistable_arg_instr(ins) => {
                if touches_any(ins, &[m_slot, dict_param]) {
                    return None;
                }
                hoisted.push(pc);
                pc += 1;
            }
            _ => return None,
        }
    };

    let (end_pc, arg_b, res_dst, is_tail) = loop {
        if pc >= len || target_counts[pc] != 0 {
            return None;
        }
        match instrs[pc] {
            Instr::Apply {
                dst,
                function,
                argument,
            } if function == t_slot => {
                if [m_slot, t_slot, arg_a, dict_param].contains(&argument) {
                    return None;
                }
                break (pc, argument, dst, false);
            }
            Instr::TailApply {
                dst,
                function,
                argument,
            } if function == t_slot => {
                if [m_slot, t_slot, arg_a, dict_param].contains(&argument)
                    || !matches!(instrs.get(pc + 1), Some(Instr::Return { value }) if *value == dst)
                {
                    return None;
                }
                break (pc, argument, dst, true);
            }
            ref ins if is_hoistable_arg_instr(ins) => {
                if touches_any(ins, &[m_slot, t_slot, arg_a, dict_param]) {
                    return None;
                }
                hoisted.push(pc);
                pc += 1;
            }
            _ => return None,
        }
    };

    let after = end_pc + 1;
    if !slot_dead_from_pcs(instrs, method_pc, &[after], m_slot)
        || !slot_dead_from_pcs(instrs, method_pc, &[after], t_slot)
    {
        return None;
    }

    Some(MethodApplyMatch {
        end_pc,
        hoisted_pcs: hoisted,
        arg_a,
        arg_b,
        res_dst,
        is_tail,
    })
}

fn lookup_pool_static_method(prepared: &Prepared, pool_id: usize, field: usize) -> Option<usize> {
    let PoolNodeKind::Dictionary { entries } = &prepared.dict_pool.get(pool_id)?.kind else {
        return None;
    };
    entries.iter().find_map(|(fid, is_getter, val)| {
        if *fid == field
            && !*is_getter
            && let PoolVal::StaticClosure(code) = val
        {
            Some(*code)
        } else {
            None
        }
    })
}

#[cfg_attr(target_arch = "wasm32", inline(never))]
#[expect(
    clippy::too_many_lines,
    reason = "single-pass invariant dictionary specialization of a target worker"
)]
#[expect(clippy::too_many_arguments, reason = "dict-spec worker synthesis")]
pub(super) fn synthesize_dict_spec(
    prepared: &mut Prepared,
    target: usize,
    dict_arg_idx: usize,
    pool_id: usize,
    session_mode: bool,
    next_ir: &mut CodeId,
    direct_method_cache: &mut Vec<(usize, usize)>,
    created: &mut usize,
) -> Option<(usize, Vec<(usize, usize)>)> {
    let target_fn = prepared.functions.get(target)?.clone();
    if dict_arg_idx >= target_fn.params.len() || !has_distinct_elements(&target_fn.params) {
        return None;
    }
    let dict_param = target_fn.params[dict_arg_idx];
    let instrs = &target_fn.instructions;
    let spans = &target_fn.spans;
    let len = instrs.len();
    let target_counts = collect_target_counts(instrs);
    let spec_code = prepared.functions.len();

    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = instrs
        .iter()
        .zip(spans)
        .map(|(ins, &sp)| vec![(ins.clone(), sp)])
        .collect();
    let mut spec_guards: Vec<(usize, usize)> = Vec::new();
    let mut specialized_methods = 0usize;
    let mut pending_direct_methods: Vec<(usize, CompiledFunction, usize)> = Vec::new();

    let mut pc = 0usize;
    while pc < len {
        let ins = &instrs[pc];
        if instr_writes_slot(ins, dict_param) {
            return None;
        }
        if !instr_reads_slot(ins, dict_param) {
            pc += 1;
            continue;
        }
        match ins {
            Instr::Drop { src } if *src == dict_param => {
                repls[pc].clear();
                pc += 1;
            }
            Instr::Method {
                dst: m_slot,
                dictionary,
                field,
            } if *dictionary == dict_param && *m_slot != dict_param => {
                let m_code = lookup_pool_static_method(prepared, pool_id, *field)?;
                if let Some(ma) =
                    match_method_binary_apply(instrs, pc, *m_slot, dict_param, &target_counts)
                    && let Some(action) = analyze_binary_method(prepared, m_code)
                {
                    let mut chunk = Vec::with_capacity(ma.hoisted_pcs.len() + 1);
                    for &h_pc in &ma.hoisted_pcs {
                        chunk.push((instrs[h_pc].clone(), spans[h_pc]));
                    }
                    match action {
                        MethodAction::PrimCompare(guards) => {
                            push_unique_guards(&mut spec_guards, &guards);
                            chunk.push((
                                Instr::Primitive {
                                    dst: ma.res_dst,
                                    kind: Intrinsic::PrimitiveCompare,
                                    args: vec![ma.arg_a, ma.arg_b],
                                },
                                spans[ma.end_pc],
                            ));
                        }
                        MethodAction::DirectBinary(direct_fn, leaf_code) => {
                            let direct_cmp = if let Some(&(_, cached)) =
                                direct_method_cache.iter().find(|&&(mc, _)| mc == m_code)
                            {
                                cached
                            } else if let Some(pos) = pending_direct_methods
                                .iter()
                                .position(|(mc, _, _)| *mc == m_code)
                            {
                                spec_code + 1 + pos
                            } else {
                                let needed = 2 + pending_direct_methods.len();
                                if *created + needed > MAX_DICT_SPEC_FUNCTIONS
                                    || !can_synth(prepared, needed)
                                {
                                    return None;
                                }
                                let planned = spec_code + 1 + pending_direct_methods.len();
                                pending_direct_methods.push((m_code, direct_fn, leaf_code));
                                planned
                            };
                            chunk.push((
                                call_or_tail_instr(
                                    ma.is_tail,
                                    ma.res_dst,
                                    direct_cmp,
                                    vec![ma.arg_a, ma.arg_b],
                                ),
                                spans[ma.end_pc],
                            ));
                        }
                    }
                    for slot in &mut repls[(pc + 1)..=ma.end_pc] {
                        slot.clear();
                    }
                    repls[pc] = chunk;
                    specialized_methods += 1;
                    pc = ma.end_pc + 1;
                } else {
                    repls[pc] = vec![(
                        Instr::Closure {
                            dst: *m_slot,
                            code: m_code,
                            captures: Vec::new(),
                        },
                        spans[pc],
                    )];
                    specialized_methods += 1;
                    pc += 1;
                }
            }
            Instr::Call { dst, code, args } | Instr::TailCall { dst, code, args }
                if *code == target
                    && args.get(dict_arg_idx) == Some(&dict_param)
                    && args.iter().filter(|&&a| a == dict_param).count() == 1 =>
            {
                let mut new_args = args.clone();
                new_args.remove(dict_arg_idx);
                let is_tail = matches!(ins, Instr::TailCall { .. });
                repls[pc] = vec![(
                    call_or_tail_instr(is_tail, *dst, spec_code, new_args),
                    spans[pc],
                )];
                pc += 1;
            }
            Instr::CallDirect(op) | Instr::TailCallDirect(op)
                if op.code == target
                    && op.dsts.len() == 1
                    && op.args.get(dict_arg_idx) == Some(&dict_param)
                    && op.args.iter().filter(|&&a| a == dict_param).count() == 1
                    && is_self_contained_span(instrs, pc, op.hit_pc, &target_counts) =>
            {
                push_unique_guards(&mut spec_guards, &op.guard_globals);
                let mut new_args = op.args.clone();
                new_args.remove(dict_arg_idx);
                for slot in &mut repls[(pc + 1)..op.hit_pc] {
                    slot.clear();
                }
                let is_tail = matches!(ins, Instr::TailCallDirect(_));
                repls[pc] = vec![(
                    call_or_tail_instr(is_tail, op.dsts[0], spec_code, new_args),
                    spans[pc],
                )];
                pc = op.hit_pc;
            }
            _ => return None,
        }
    }

    if specialized_methods == 0 {
        return None;
    }

    let mut new_params = target_fn.params;
    new_params.remove(dict_arg_idx);
    let (new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    let block_len = compute_block_lengths(&new_instrs);
    let spec_fn = CompiledFunction {
        params: new_params,
        slots: target_fn.slots,
        instructions: new_instrs,
        spans: new_spans,
        debug: target_fn.debug,
        reserve: None,
        block_len,
    };
    let total_needed = 1 + pending_direct_methods.len();
    if *created + total_needed > MAX_DICT_SPEC_FUNCTIONS || !can_synth(prepared, total_needed) {
        return None;
    }
    let registered = register_synth_function(prepared, spec_fn, target, session_mode, next_ir);
    debug_assert_eq!(registered, spec_code);
    for (m_code, direct_fn, leaf_code) in pending_direct_methods {
        let idx = register_synth_function(prepared, direct_fn, leaf_code, session_mode, next_ir);
        direct_method_cache.push((m_code, idx));
    }
    *created += total_needed;
    Some((spec_code, spec_guards))
}
