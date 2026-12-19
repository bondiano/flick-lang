//! Direct-call lowering for pooled static closures (`Instr::LoadPool`) and
//! nested pure `CallDirect`/`LoadPool` argument spans (`#1849`).

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::{CodeId, MemorySpan};

use super::block_table::compute_block_lengths;
use super::opcode::{DirectCallOp, Instr, PoolNodeKind, Prepared};
use super::opt_direct_body::{
    CurriedChain, analyze_curried_chain, is_hoistable_arg_instr, is_unary_perform_shim,
    synthesize_direct_function,
};
use super::opt_direct_call::{GlobalTarget, LocalTarget};
use super::opt_list_get_inline::is_option_match_helper_stub;
use super::opt_pc::{
    collect_span_slots, collect_target_counts, compute_fallback_pcs, is_self_contained_span,
};
use super::opt_short_body::analyze_short_pure;
use super::opt_slots::{instr_reads_slot, instr_writes_slot};
use super::opt_synth::{MAX_DIRECT_FUNCTIONS, can_synth, register_synth_function};

#[derive(Clone, Copy, PartialEq, Eq)]
enum HeadKey {
    Pool(usize),
    Global(usize),
    Local(usize, usize),
}

#[derive(Clone)]
enum HoistItem {
    Single(usize),
    Span(usize, usize),
}

struct SpanCallSite {
    start_pc: usize,
    raw: RawMatch,
    direct_code: usize,
    guard_globals: Vec<(usize, usize)>,
}

struct OutBuf {
    instrs: Vec<Instr>,
    spans: Vec<Option<MemorySpan>>,
    remap: Vec<bool>,
}

impl OutBuf {
    fn push(&mut self, ins: Instr, sp: Option<MemorySpan>, remap: bool) {
        self.instrs.push(ins);
        self.spans.push(sp);
        self.remap.push(remap);
    }

    fn push_span(
        &mut self,
        instrs: &[Instr],
        spans: &[Option<MemorySpan>],
        start: usize,
        end: usize,
    ) {
        let base = self.instrs.len();
        for p in start..end {
            let mut ins = instrs[p].clone();
            ins.remap_pc_targets_in_place(|t| base + (t - start));
            self.push(ins, spans[p], false);
        }
    }
}

fn synth_chain_entry(
    prepared: &mut Prepared,
    chain: &CurriedChain,
    session_mode: bool,
    next_ir: &mut CodeId,
    created: &mut usize,
) -> Option<usize> {
    if *created >= MAX_DIRECT_FUNCTIONS || !can_synth(prepared, 1) {
        return None;
    }
    let direct_code = prepared.functions.len();
    let direct_fn = synthesize_direct_function(prepared, chain, direct_code)?;
    register_synth_function(prepared, direct_fn, chain.leaf_code, session_mode, next_ir);
    *created += 1;
    Some(direct_code)
}

/// Lowers saturated calls to pooled captureless closures (`LoadPool`) and
/// runs nested direct-call hoisting across self-contained `CallDirect`/`LoadPool`
/// argument spans.
#[cfg_attr(target_arch = "wasm32", inline(never))]
#[expect(
    clippy::too_many_arguments,
    reason = "shares chain tables and synthesis budget directly with opt_direct_call"
)]
#[expect(
    clippy::too_many_lines,
    reason = "multi-round pooled closure and nested span direct-call pass"
)]
pub(super) fn optimize_direct_pool_and_nested(
    prepared: &mut Prepared,
    session_mode: bool,
    skip_short_inlinable: bool,
    recursive: &BTreeSet<usize>,
    global_chains: &BTreeMap<usize, (usize, CurriedChain)>,
    local_chains: &BTreeMap<(usize, usize), CurriedChain>,
    global_targets: &mut BTreeMap<usize, GlobalTarget>,
    local_targets: &mut BTreeMap<(usize, usize), LocalTarget>,
    next_ir: &mut CodeId,
    created: &mut usize,
) {
    let mut pool_chains: Vec<(usize, CurriedChain)> = Vec::new();
    for (pool_id, entry) in prepared.dict_pool.iter().enumerate() {
        let PoolNodeKind::Closure { code, captures } = &entry.kind else {
            continue;
        };
        if !captures.is_empty() {
            continue;
        }
        let Some(chain) = analyze_curried_chain(prepared, *code, 0) else {
            continue;
        };
        if skip_short_inlinable
            && !recursive.contains(&chain.leaf_code)
            && !recursive.contains(&chain.entry_code)
            && !is_option_match_helper_stub(prepared, &prepared.functions[chain.leaf_code])
            && (analyze_short_pure(&prepared.functions[chain.leaf_code])
                .is_some_and(|t| !t.has_trailing_call && !t.has_inner_call)
                || is_unary_perform_shim(&prepared.functions[chain.leaf_code]))
        {
            continue;
        }
        pool_chains.push((pool_id, chain));
    }

    let mut pool_targets: Vec<(usize, usize, usize)> = Vec::new();
    let rounds = if session_mode { 1 } else { 3 };

    for round in 0..rounds {
        let allow_spans = round > 0;
        let only_pool = round == 0;
        if only_pool && pool_chains.is_empty() {
            continue;
        }
        let mut used: Vec<HeadKey> = Vec::new();
        for func in &prepared.functions {
            let target_counts = collect_target_counts(&func.instructions);
            let fallback_pcs = compute_fallback_pcs(&func.instructions);
            for pc in 0..func.instructions.len() {
                if fallback_pcs[pc] {
                    continue;
                }
                if let Some((key, _)) = try_match_head(
                    &func.instructions,
                    pc,
                    &target_counts,
                    &fallback_pcs,
                    only_pool,
                    allow_spans,
                    &|k| match k {
                        HeadKey::Pool(id) => pool_chains
                            .iter()
                            .find(|(pid, _)| *pid == id)
                            .map(|(_, c)| c.arity),
                        HeadKey::Global(g) => global_chains.get(&g).map(|(_, c)| c.arity),
                        HeadKey::Local(c, n) => local_chains.get(&(c, n)).map(|ch| ch.arity),
                    },
                ) && !used.contains(&key)
                {
                    used.push(key);
                }
            }
        }

        for key in used {
            match key {
                HeadKey::Pool(id) if !pool_targets.iter().any(|&(pid, _, _)| pid == id) => {
                    if let Some((_, chain)) = pool_chains.iter().find(|(pid, _)| *pid == id)
                        && let Some(dc) =
                            synth_chain_entry(prepared, chain, session_mode, next_ir, created)
                    {
                        pool_targets.push((id, chain.arity, dc));
                    }
                }
                HeadKey::Global(g) if !global_targets.contains_key(&g) => {
                    let (init_code, chain) = &global_chains[&g];
                    if let Some(dc) =
                        synth_chain_entry(prepared, chain, session_mode, next_ir, created)
                    {
                        global_targets.insert(
                            g,
                            GlobalTarget {
                                init_code: *init_code,
                                arity: chain.arity,
                                direct_code: dc,
                            },
                        );
                    }
                }
                HeadKey::Local(c, n) if !local_targets.contains_key(&(c, n)) => {
                    let chain = &local_chains[&(c, n)];
                    if let Some(dc) =
                        synth_chain_entry(prepared, chain, session_mode, next_ir, created)
                    {
                        local_targets.insert(
                            (c, n),
                            LocalTarget {
                                arity: chain.arity,
                                direct_code: dc,
                            },
                        );
                    }
                }
                _ => {}
            }
        }

        let total_fns = prepared.functions.len();
        let mut any_changed = false;
        for func_idx in 0..total_fns {
            if rewrite_fn_span_sites(
                prepared,
                func_idx,
                global_targets,
                local_targets,
                &pool_targets,
                only_pool,
                allow_spans,
            ) {
                any_changed = true;
            }
        }
        if allow_spans && !any_changed {
            break;
        }
    }
}

fn span_touches_any(
    instrs: &[Instr],
    start: usize,
    end: usize,
    forbidden: &BTreeSet<usize>,
) -> bool {
    instrs[start..end].iter().any(|ins| {
        forbidden
            .iter()
            .any(|&s| instr_reads_slot(ins, s) || instr_writes_slot(ins, s))
    })
}

struct RawMatch {
    head_span_end: usize,
    end_pc: usize,
    hoisted: Vec<HoistItem>,
    apply_pcs: Vec<usize>,
    args: Vec<usize>,
    result_dst: usize,
    is_tail: bool,
}

fn try_match_head(
    instrs: &[Instr],
    pc: usize,
    target_counts: &[usize],
    fallback_pcs: &[bool],
    only_pool: bool,
    allow_spans: bool,
    arity_of: &dyn Fn(HeadKey) -> Option<usize>,
) -> Option<(HeadKey, RawMatch)> {
    let (key, dst, head_span_end, captures, outer_fb_slots) = match &instrs[pc] {
        Instr::LoadPool {
            dst,
            pool_id,
            hit_pc,
        } => {
            if !is_self_contained_span(instrs, pc, *hit_pc, target_counts) {
                return None;
            }
            let mut fb = collect_span_slots(instrs, pc + 1, *hit_pc);
            fb.remove(dst);
            (HeadKey::Pool(*pool_id), *dst, *hit_pc, &[][..], fb)
        }
        Instr::Global { dst, global } if !only_pool => (
            HeadKey::Global(*global),
            *dst,
            pc + 1,
            &[][..],
            BTreeSet::new(),
        ),
        Instr::Closure {
            dst,
            code,
            captures,
        } if !only_pool => (
            HeadKey::Local(*code, captures.len()),
            *dst,
            pc + 1,
            captures.as_slice(),
            BTreeSet::new(),
        ),
        _ => return None,
    };
    let arity = arity_of(key)?;
    let raw = match_curried_with_spans(
        instrs,
        head_span_end,
        dst,
        captures,
        &outer_fb_slots,
        arity,
        target_counts,
        fallback_pcs,
        allow_spans,
    )?;
    Some((key, raw))
}

#[expect(
    clippy::too_many_arguments,
    reason = "flat matcher without allocations"
)]
#[expect(
    clippy::too_many_lines,
    reason = "single-pass curried apply scanner across pure argument spans"
)]
fn match_curried_with_spans(
    instrs: &[Instr],
    scan_start: usize,
    init_fn_slot: usize,
    captures: &[usize],
    outer_fb_slots: &BTreeSet<usize>,
    arity: usize,
    target_counts: &[usize],
    fallback_pcs: &[bool],
    allow_spans: bool,
) -> Option<RawMatch> {
    if arity == 0 {
        return None;
    }
    let mut forbidden = BTreeSet::new();
    for &c in captures {
        if !forbidden.insert(c) || outer_fb_slots.contains(&c) {
            return None;
        }
    }
    if !forbidden.insert(init_fn_slot) {
        return None;
    }
    forbidden.extend(outer_fb_slots.iter().copied());

    let mut cur_fn = init_fn_slot;
    let mut apply_pcs = Vec::with_capacity(arity);
    let mut hoisted = Vec::new();
    let mut args = Vec::with_capacity(captures.len() + arity);
    args.extend_from_slice(captures);
    let mut applied = 0usize;
    let mut pc = scan_start;
    let mut just_exited_span = false;

    while applied < arity {
        if pc >= instrs.len()
            || fallback_pcs[pc]
            || (pc > scan_start && !just_exited_span && target_counts[pc] != 0)
        {
            return None;
        }
        just_exited_span = false;
        let ins = &instrs[pc];
        match *ins {
            Instr::Apply {
                dst,
                function,
                argument,
            } if function == cur_fn => {
                if forbidden.contains(&argument) {
                    return None;
                }
                apply_pcs.push(pc);
                args.push(argument);
                forbidden.insert(argument);
                applied += 1;
                if applied == arity {
                    return Some(RawMatch {
                        head_span_end: scan_start,
                        end_pc: pc,
                        hoisted,
                        apply_pcs,
                        args,
                        result_dst: dst,
                        is_tail: false,
                    });
                }
                if forbidden.contains(&dst) {
                    return None;
                }
                cur_fn = dst;
                forbidden.insert(dst);
                pc += 1;
            }
            Instr::TailApply {
                dst,
                function,
                argument,
            } if function == cur_fn && applied + 1 == arity => {
                if forbidden.contains(&argument) {
                    return None;
                }
                apply_pcs.push(pc);
                args.push(argument);
                return Some(RawMatch {
                    head_span_end: scan_start,
                    end_pc: pc,
                    hoisted,
                    apply_pcs,
                    args,
                    result_dst: dst,
                    is_tail: true,
                });
            }
            Instr::CallDirect(ref op) if allow_spans => {
                let end = op.hit_pc;
                if !is_self_contained_span(instrs, pc, end, target_counts)
                    || span_touches_any(instrs, pc, end, &forbidden)
                {
                    return None;
                }
                hoisted.push(HoistItem::Span(pc, end));
                pc = end;
                just_exited_span = true;
            }
            Instr::LoadPool { hit_pc, .. } if allow_spans => {
                if !is_self_contained_span(instrs, pc, hit_pc, target_counts)
                    || span_touches_any(instrs, pc, hit_pc, &forbidden)
                {
                    return None;
                }
                hoisted.push(HoistItem::Span(pc, hit_pc));
                pc = hit_pc;
                just_exited_span = true;
            }
            _ => {
                if !is_hoistable_arg_instr(ins)
                    || forbidden
                        .iter()
                        .any(|&s| instr_reads_slot(ins, s) || instr_writes_slot(ins, s))
                {
                    return None;
                }
                hoisted.push(HoistItem::Single(pc));
                pc += 1;
            }
        }
    }
    None
}

#[cfg_attr(target_arch = "wasm32", inline(never))]
#[expect(
    clippy::too_many_lines,
    reason = "single-pass span-preserving rewriter"
)]
fn rewrite_fn_span_sites(
    prepared: &mut Prepared,
    func_idx: usize,
    global_targets: &BTreeMap<usize, GlobalTarget>,
    local_targets: &BTreeMap<(usize, usize), LocalTarget>,
    pool_targets: &[(usize, usize, usize)],
    only_pool: bool,
    allow_spans: bool,
) -> bool {
    let func = &prepared.functions[func_idx];
    let old_len = func.instructions.len();
    let target_counts = collect_target_counts(&func.instructions);
    let fallback_pcs = compute_fallback_pcs(&func.instructions);

    let mut sites: Vec<SpanCallSite> = Vec::new();
    let mut pc = 0usize;
    while pc < old_len {
        if fallback_pcs[pc] {
            pc += 1;
            continue;
        }
        let matched = try_match_head(
            &func.instructions,
            pc,
            &target_counts,
            &fallback_pcs,
            only_pool,
            allow_spans,
            &|k| match k {
                HeadKey::Pool(id) => pool_targets
                    .iter()
                    .find(|&&(pid, _, _)| pid == id)
                    .map(|&(_, a, _)| a),
                HeadKey::Global(g) => global_targets.get(&g).map(|t| t.arity),
                HeadKey::Local(c, n) => local_targets.get(&(c, n)).map(|t| t.arity),
            },
        );
        if let Some((key, raw)) = matched {
            let (direct_code, guard_globals) = match key {
                HeadKey::Pool(id) => {
                    let dc = pool_targets
                        .iter()
                        .find(|&&(pid, _, _)| pid == id)
                        .expect("matched pool target")
                        .2;
                    (dc, prepared.dict_pool[id].guard_globals.clone())
                }
                HeadKey::Global(g) => {
                    let t = &global_targets[&g];
                    (t.direct_code, vec![(g, t.init_code)])
                }
                HeadKey::Local(c, n) => (local_targets[&(c, n)].direct_code, Vec::new()),
            };
            let start_pc = pc;
            pc = raw.end_pc + 1;
            sites.push(SpanCallSite {
                start_pc,
                raw,
                direct_code,
                guard_globals,
            });
        } else {
            pc += 1;
        }
    }

    if sites.is_empty() {
        return false;
    }

    let old_instrs = &func.instructions;
    let old_spans = &func.spans;
    let mut pc_map = vec![0usize; old_len + 1];
    let cap = old_len + sites.len() * 2;
    let mut out = OutBuf {
        instrs: Vec::with_capacity(cap),
        spans: Vec::with_capacity(cap),
        remap: Vec::with_capacity(cap),
    };
    let mut direct_fixes: Vec<(usize, usize)> = Vec::with_capacity(sites.len());

    let mut site_idx = 0usize;
    let mut old_pc = 0usize;
    while old_pc < old_len {
        if let Some(site) = sites.get(site_idx)
            && site.start_pc == old_pc
        {
            let raw = &site.raw;
            let chunk_start = out.instrs.len();
            pc_map[site.start_pc..=raw.end_pc].fill(chunk_start);
            for item in &raw.hoisted {
                match *item {
                    HoistItem::Single(h_pc) => {
                        out.push(old_instrs[h_pc].clone(), old_spans[h_pc], false);
                    }
                    HoistItem::Span(s, e) => out.push_span(old_instrs, old_spans, s, e),
                }
            }
            let direct_idx = out.instrs.len();
            let op = Box::new(DirectCallOp {
                dsts: vec![raw.result_dst],
                code: site.direct_code,
                args: raw.args.clone(),
                guard_globals: site.guard_globals.clone(),
                hit_pc: 0,
            });
            let call = if raw.is_tail {
                Instr::TailCallDirect(op)
            } else {
                Instr::CallDirect(op)
            };
            out.push(call, old_spans[raw.end_pc], false);
            direct_fixes.push((direct_idx, raw.end_pc + 1));
            out.push_span(old_instrs, old_spans, site.start_pc, raw.head_span_end);
            for &a_pc in &raw.apply_pcs {
                out.push(old_instrs[a_pc].clone(), old_spans[a_pc], false);
            }
            old_pc = raw.end_pc + 1;
            site_idx += 1;
        } else {
            pc_map[old_pc] = out.instrs.len();
            out.push(old_instrs[old_pc].clone(), old_spans[old_pc], true);
            old_pc += 1;
        }
    }
    pc_map[old_len] = out.instrs.len();

    for (idx, ins) in out.instrs.iter_mut().enumerate() {
        if out.remap[idx] {
            ins.remap_pc_targets_in_place(|t| pc_map[t]);
        }
    }
    for (direct_idx, old_after) in direct_fixes {
        let mapped = pc_map[old_after];
        if let Instr::CallDirect(op) | Instr::TailCallDirect(op) = &mut out.instrs[direct_idx] {
            op.hit_pc = mapped;
        }
    }

    let block_len = compute_block_lengths(&out.instrs);
    let func_mut = &mut prepared.functions[func_idx];
    func_mut.instructions = out.instrs;
    func_mut.spans = out.spans;
    func_mut.block_len = block_len;
    true
}
