//! Pooled-dictionary recursive specialization and direct-call forwarding stub
//! folding (`#1849`).

use flick_core::ir::memory::{CodeId, MemorySpan};

use super::block_table::compute_block_lengths;
use super::opcode::{CompiledFunction, DirectCallOp, Instr, MAX_TAIL_ARGS, PoolNodeKind, Prepared};
use super::opt_dict_spec_body::{fold_direct_forwarding_stubs, synthesize_dict_spec};
use super::opt_direct_body::is_hoistable_arg_instr;
use super::opt_join_calls::has_distinct_elements;
use super::opt_pc::{
    collect_span_slots, collect_target_counts, compute_fallback_pcs, is_self_contained_span,
    rewrite_with_pc_map, slot_dead_from_pcs,
};
use super::opt_slots::{instr_reads_slot, instr_writes_slot};
use super::opt_synth::{MAX_DICT_SPEC_FUNCTIONS, can_synth, register_synth_function};

const DET_DICT_SPEC_CODE_BASE: CodeId = 0xC000_0000;

pub(super) fn push_unique_guards(dst: &mut Vec<(usize, usize)>, extra: &[(usize, usize)]) {
    for &g in extra {
        if !dst.contains(&g) {
            dst.push(g);
        }
    }
}

pub(super) fn call_or_tail_instr(
    is_tail: bool,
    dst: usize,
    code: usize,
    args: Vec<usize>,
) -> Instr {
    if is_tail {
        Instr::TailCall { dst, code, args }
    } else {
        Instr::Call { dst, code, args }
    }
}

type SpecCache = Vec<((usize, usize, usize), (usize, Vec<(usize, usize)>))>;

#[expect(clippy::too_many_arguments, reason = "shared cache lookup helper")]
fn get_or_synth_dict_spec(
    prepared: &mut Prepared,
    target: usize,
    dict_arg_idx: usize,
    pool_id: usize,
    session_mode: bool,
    next_ir: &mut CodeId,
    spec_cache: &mut SpecCache,
    direct_method_cache: &mut Vec<(usize, usize)>,
    created: &mut usize,
) -> Option<(usize, Vec<(usize, usize)>)> {
    let key = (target, dict_arg_idx, pool_id);
    if let Some((_, cached)) = spec_cache.iter().find(|(k, _)| *k == key) {
        return Some(cached.clone());
    }
    if *created >= MAX_DICT_SPEC_FUNCTIONS || !can_synth(prepared, 1) {
        return None;
    }
    let res = synthesize_dict_spec(
        prepared,
        target,
        dict_arg_idx,
        pool_id,
        session_mode,
        next_ir,
        direct_method_cache,
        created,
    )?;
    spec_cache.push((key, res.clone()));
    Some(res)
}

/// Folds direct-call forwarding stubs and specializes recursive workers called
/// with pooled closed dictionaries (`#1849`).
#[cfg_attr(target_arch = "wasm32", inline(never))]
pub(super) fn optimize_dict_specs(prepared: &mut Prepared, session_mode: bool) {
    fold_direct_forwarding_stubs(prepared);
    if prepared.dict_pool.is_empty() {
        return;
    }
    let mut next_ir: CodeId = prepared
        .ir_codes
        .iter()
        .copied()
        .max()
        .unwrap_or(0)
        .saturating_add(1)
        .max(DET_DICT_SPEC_CODE_BASE);
    let mut spec_cache: SpecCache = Vec::new();
    let mut direct_method_cache: Vec<(usize, usize)> = Vec::new();
    let mut created = 0usize;

    let orig_fn_count = prepared.functions.len();
    for caller_idx in 0..orig_fn_count {
        if !rewrite_caller_dict_calls(
            prepared,
            caller_idx,
            session_mode,
            &mut next_ir,
            &mut spec_cache,
            &mut direct_method_cache,
            &mut created,
        ) {
            specialize_entry_load_pool_fn(
                prepared,
                caller_idx,
                session_mode,
                &mut next_ir,
                &mut spec_cache,
                &mut direct_method_cache,
                &mut created,
            );
        }
    }
    fold_direct_forwarding_stubs(prepared);
}

struct DictCallSite {
    load_pc: usize,
    hit_pc: usize,
    call_pc: usize,
    hoisted_pcs: Vec<usize>,
    call_dst: usize,
    is_tail: bool,
    spec_code: usize,
    spec_args: Vec<usize>,
    guards: Vec<(usize, usize)>,
}

#[cfg_attr(target_arch = "wasm32", inline(never))]
#[expect(
    clippy::too_many_lines,
    reason = "single-pass LoadPool-to-Call rewriter"
)]
fn rewrite_caller_dict_calls(
    prepared: &mut Prepared,
    caller_idx: usize,
    session_mode: bool,
    next_ir: &mut CodeId,
    spec_cache: &mut SpecCache,
    direct_method_cache: &mut Vec<(usize, usize)>,
    created: &mut usize,
) -> bool {
    let caller = prepared.functions[caller_idx].clone();
    let (old_instrs, old_spans, old_len) = (
        &caller.instructions,
        &caller.spans,
        caller.instructions.len(),
    );
    let target_counts = collect_target_counts(old_instrs);
    let fallback_pcs = compute_fallback_pcs(old_instrs);

    let mut sites: Vec<DictCallSite> = Vec::new();
    let mut pc = 0usize;
    while pc < old_len {
        if fallback_pcs[pc] {
            pc += 1;
            continue;
        }
        let Instr::LoadPool {
            dst: dict_slot,
            pool_id,
            hit_pc,
        } = old_instrs[pc]
        else {
            pc += 1;
            continue;
        };
        if !matches!(
            prepared.dict_pool.get(pool_id).map(|e| &e.kind),
            Some(PoolNodeKind::Dictionary { .. })
        ) || !is_self_contained_span(old_instrs, pc, hit_pc, &target_counts)
        {
            pc += 1;
            continue;
        }
        let mut fb_slots = collect_span_slots(old_instrs, pc + 1, hit_pc);
        fb_slots.remove(&dict_slot);

        let mut hoisted_pcs = Vec::new();
        let mut scan = hit_pc;
        let found_call = loop {
            if scan >= old_len || fallback_pcs[scan] || (scan > hit_pc && target_counts[scan] != 0)
            {
                break None;
            }
            match &old_instrs[scan] {
                Instr::TailCall { dst, code, args } if matches!(old_instrs.get(scan + 1), Some(Instr::Return { value }) if value == dst) =>
                {
                    break Some((scan, *dst, *code, args.clone(), true));
                }
                Instr::Call { dst, code, args } => {
                    break Some((scan, *dst, *code, args.clone(), false));
                }
                ins if is_hoistable_arg_instr(ins)
                    && !instr_reads_slot(ins, dict_slot)
                    && !instr_writes_slot(ins, dict_slot)
                    && !fb_slots
                        .iter()
                        .any(|&s| instr_reads_slot(ins, s) || instr_writes_slot(ins, s)) =>
                {
                    hoisted_pcs.push(scan);
                    scan += 1;
                }
                _ => break None,
            }
        };

        let Some((call_pc, call_dst, target, call_args, is_tail)) = found_call else {
            pc += 1;
            continue;
        };
        if target == caller_idx
            || call_args.iter().filter(|&&a| a == dict_slot).count() != 1
            || call_args.iter().any(|a| fb_slots.contains(a))
            || !has_distinct_elements(&call_args)
            || (!is_tail && !slot_dead_from_pcs(old_instrs, pc, &[call_pc + 1], dict_slot))
        {
            pc += 1;
            continue;
        }
        let dict_arg_idx = call_args
            .iter()
            .position(|&a| a == dict_slot)
            .expect("counted single dict_slot");

        if let Some((spec_code, spec_guards)) = get_or_synth_dict_spec(
            prepared,
            target,
            dict_arg_idx,
            pool_id,
            session_mode,
            next_ir,
            spec_cache,
            direct_method_cache,
            created,
        ) {
            let mut spec_args = call_args;
            spec_args.remove(dict_arg_idx);
            let mut guards = prepared.dict_pool[pool_id].guard_globals.clone();
            push_unique_guards(&mut guards, &spec_guards);
            sites.push(DictCallSite {
                load_pc: pc,
                hit_pc,
                call_pc,
                hoisted_pcs,
                call_dst,
                is_tail,
                spec_code,
                spec_args,
                guards,
            });
            pc = call_pc + 1;
        } else {
            pc += 1;
        }
    }

    if sites.is_empty() {
        return false;
    }

    let mut pc_map = vec![0usize; old_len + 1];
    let mut out_instrs = Vec::with_capacity(old_len + sites.len() * 2);
    let mut out_spans = Vec::with_capacity(old_len + sites.len() * 2);
    let mut remap_global = Vec::with_capacity(old_len + sites.len() * 2);
    let mut direct_fixes = Vec::with_capacity(sites.len());

    let (mut site_idx, mut old_pc) = (0usize, 0usize);
    while old_pc < old_len {
        if let Some(site) = sites.get(site_idx)
            && site.load_pc == old_pc
        {
            let chunk_start = out_instrs.len();
            pc_map[site.load_pc..=site.call_pc].fill(chunk_start);
            for &h_pc in &site.hoisted_pcs {
                out_instrs.push(old_instrs[h_pc].clone());
                out_spans.push(old_spans[h_pc]);
                remap_global.push(false);
            }
            let direct_idx = out_instrs.len();
            let op = Box::new(DirectCallOp {
                dsts: vec![site.call_dst],
                code: site.spec_code,
                args: site.spec_args.clone(),
                guard_globals: site.guards.clone(),
                hit_pc: 0,
            });
            out_instrs.push(if site.is_tail {
                Instr::TailCallDirect(op)
            } else {
                Instr::CallDirect(op)
            });
            out_spans.push(old_spans[site.call_pc]);
            remap_global.push(false);
            direct_fixes.push((direct_idx, site.call_pc + 1));

            let fb_base = out_instrs.len();
            for p in site.load_pc..site.hit_pc {
                let mut ins = old_instrs[p].clone();
                ins.remap_pc_targets_in_place(|t| fb_base + (t - site.load_pc));
                out_instrs.push(ins);
                out_spans.push(old_spans[p]);
                remap_global.push(false);
            }
            out_instrs.push(old_instrs[site.call_pc].clone());
            out_spans.push(old_spans[site.call_pc]);
            remap_global.push(false);
            old_pc = site.call_pc + 1;
            site_idx += 1;
        } else {
            pc_map[old_pc] = out_instrs.len();
            out_instrs.push(old_instrs[old_pc].clone());
            out_spans.push(old_spans[old_pc]);
            remap_global.push(true);
            old_pc += 1;
        }
    }
    pc_map[old_len] = out_instrs.len();

    for (idx, ins) in out_instrs.iter_mut().enumerate() {
        if remap_global[idx] {
            ins.remap_pc_targets_in_place(|t| pc_map[t]);
        }
    }
    for (direct_idx, old_after) in direct_fixes {
        let mapped = pc_map[old_after];
        if let Instr::CallDirect(op) | Instr::TailCallDirect(op) = &mut out_instrs[direct_idx] {
            op.hit_pc = mapped;
        }
    }

    let block_len = compute_block_lengths(&out_instrs);
    let func_mut = &mut prepared.functions[caller_idx];
    func_mut.instructions = out_instrs;
    func_mut.spans = out_spans;
    func_mut.block_len = block_len;
    true
}

/// Specializes a function whose entry `LoadPool(Dictionary)` feeds calls across
/// intervening matches (e.g. `OrderedSet.member` unpacking `OrderedSet map`),
/// wrapping the original function as a guarded forwarding stub.
#[cfg_attr(target_arch = "wasm32", inline(never))]
#[expect(
    clippy::too_many_lines,
    reason = "single-pass entry LoadPool specialization"
)]
fn specialize_entry_load_pool_fn(
    prepared: &mut Prepared,
    caller_idx: usize,
    session_mode: bool,
    next_ir: &mut CodeId,
    spec_cache: &mut SpecCache,
    direct_method_cache: &mut Vec<(usize, usize)>,
    created: &mut usize,
) {
    if *created >= MAX_DICT_SPEC_FUNCTIONS || !can_synth(prepared, 1) {
        return;
    }
    let caller = prepared.functions[caller_idx].clone();
    let (instrs, spans, len) = (
        &caller.instructions,
        &caller.spans,
        caller.instructions.len(),
    );
    if len < 3 || caller.params.len() > MAX_TAIL_ARGS || !has_distinct_elements(&caller.params) {
        return;
    }
    let Instr::LoadPool {
        dst: dict_slot,
        pool_id,
        hit_pc,
    } = instrs[0]
    else {
        return;
    };
    if caller.params.contains(&dict_slot)
        || !matches!(
            prepared.dict_pool.get(pool_id).map(|e| &e.kind),
            Some(PoolNodeKind::Dictionary { .. })
        )
    {
        return;
    }
    let target_counts = collect_target_counts(instrs);
    if target_counts[0] != 0 || !is_self_contained_span(instrs, 0, hit_pc, &target_counts) {
        return;
    }

    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = instrs
        .iter()
        .zip(spans)
        .map(|(ins, &sp)| vec![(ins.clone(), sp)])
        .collect();
    for slot in &mut repls[0..hit_pc] {
        slot.clear();
    }
    let mut guards = prepared.dict_pool[pool_id].guard_globals.clone();
    let mut specialized_calls = 0usize;
    let mut pc = hit_pc;

    while pc < len {
        let ins = &instrs[pc];
        if instr_writes_slot(ins, dict_slot) {
            return;
        }
        if !instr_reads_slot(ins, dict_slot) {
            pc += 1;
            continue;
        }
        match ins {
            Instr::Drop { src } if *src == dict_slot => {
                repls[pc].clear();
                pc += 1;
            }
            Instr::Call { dst, code, args } | Instr::TailCall { dst, code, args }
                if *code != caller_idx && args.iter().filter(|&&a| a == dict_slot).count() == 1 =>
            {
                let dict_idx = args.iter().position(|&a| a == dict_slot).expect("single");
                let Some((spec_code, spec_guards)) = get_or_synth_dict_spec(
                    prepared,
                    *code,
                    dict_idx,
                    pool_id,
                    session_mode,
                    next_ir,
                    spec_cache,
                    direct_method_cache,
                    created,
                ) else {
                    return;
                };
                push_unique_guards(&mut guards, &spec_guards);
                let mut new_args = args.clone();
                new_args.remove(dict_idx);
                repls[pc] = vec![(
                    call_or_tail_instr(
                        matches!(ins, Instr::TailCall { .. }),
                        *dst,
                        spec_code,
                        new_args,
                    ),
                    spans[pc],
                )];
                specialized_calls += 1;
                pc += 1;
            }
            Instr::CallDirect(op) | Instr::TailCallDirect(op)
                if op.code != caller_idx
                    && op.dsts.len() == 1
                    && op.args.iter().filter(|&&a| a == dict_slot).count() == 1
                    && is_self_contained_span(instrs, pc, op.hit_pc, &target_counts) =>
            {
                let dict_idx = op
                    .args
                    .iter()
                    .position(|&a| a == dict_slot)
                    .expect("single");
                let Some((spec_code, spec_guards)) = get_or_synth_dict_spec(
                    prepared,
                    op.code,
                    dict_idx,
                    pool_id,
                    session_mode,
                    next_ir,
                    spec_cache,
                    direct_method_cache,
                    created,
                ) else {
                    return;
                };
                push_unique_guards(&mut guards, &op.guard_globals);
                push_unique_guards(&mut guards, &spec_guards);
                let mut new_args = op.args.clone();
                new_args.remove(dict_idx);
                for slot in &mut repls[(pc + 1)..op.hit_pc] {
                    slot.clear();
                }
                repls[pc] = vec![(
                    call_or_tail_instr(
                        matches!(ins, Instr::TailCallDirect(_)),
                        op.dsts[0],
                        spec_code,
                        new_args,
                    ),
                    spans[pc],
                )];
                specialized_calls += 1;
                pc = op.hit_pc;
            }
            _ => return,
        }
    }

    if specialized_calls == 0 || *created >= MAX_DICT_SPEC_FUNCTIONS || !can_synth(prepared, 1) {
        return;
    }
    let (spec_instrs, spec_spans) = rewrite_with_pc_map(repls, &[]);
    let spec_block_len = compute_block_lengths(&spec_instrs);
    let spec_code = register_synth_function(
        prepared,
        CompiledFunction {
            params: caller.params.clone(),
            slots: caller.slots,
            instructions: spec_instrs,
            spans: spec_spans,
            debug: caller.debug.clone(),
            reserve: None,
            block_len: spec_block_len,
        },
        caller_idx,
        session_mode,
        next_ir,
    );
    *created += 1;

    let ret_slot = caller.slots;
    let mut wrapped_instrs = Vec::with_capacity(len + 2);
    let mut wrapped_spans = Vec::with_capacity(len + 2);
    wrapped_instrs.push(Instr::TailCallDirect(Box::new(DirectCallOp {
        dsts: vec![ret_slot],
        code: spec_code,
        args: caller.params.clone(),
        guard_globals: guards,
        hit_pc: len + 1,
    })));
    wrapped_spans.push(spans[0]);
    for (p, ins) in instrs.iter().enumerate() {
        let mut shifted = ins.clone();
        shifted.remap_pc_targets_in_place(|t| t + 1);
        wrapped_instrs.push(shifted);
        wrapped_spans.push(spans[p]);
    }
    wrapped_instrs.push(Instr::Return { value: ret_slot });
    wrapped_spans.push(None);

    let block_len = compute_block_lengths(&wrapped_instrs);
    let func_mut = &mut prepared.functions[caller_idx];
    func_mut.slots = ret_slot + 1;
    func_mut.instructions = wrapped_instrs;
    func_mut.spans = wrapped_spans;
    func_mut.block_len = block_len;
}
