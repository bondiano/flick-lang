//! Preparation-time arity analysis and direct multi-argument call lowering
//! (`Instr::CallDirect` / `Instr::TailCallDirect`) (`#1819`).
//!
//! Eliminates intermediate curried closure allocations and wrapper frames at
//! saturated calls to known top-level globals (including self- and
//! mutually-recursive functions) and local curried / `let rec` closures,
//! keeping exact curried fallbacks behind `hit_pc` for guard misses,
//! hot-swaps, debugger attachment, and Wasm native region fallthrough.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicU32, Ordering};

use flick_core::ir::memory::{CodeId, MemorySpan};

use super::block_table::compute_block_lengths;
use super::opcode::{DirectCallOp, Instr, Prepared};
use super::opt_direct_binary::{
    collect_static_closure_globals, is_hoistable_arg, populate_binary_closures,
};
use super::opt_direct_body::{
    CurriedChain, analyze_curried_chain, is_unary_perform_shim, synthesize_direct_function,
};
use super::opt_direct_rec::sink_local_closures_to_apply;
use super::opt_list_get_inline::is_option_match_helper_stub;
use super::opt_pc::{collect_jump_targets, compute_fallback_pcs, rewrite_with_pc_map};
use super::opt_scalar_pass::match_static_global_closure;
use super::opt_short_body::{analyze_short_pure, compute_recursive_codes};
use super::opt_slots::{instr_reads_slot, instr_writes_slot};
use super::opt_tail_fwd::forward_tail_calls;

/// Hard cap on synthesized direct entry-point functions per prepared image.
pub(super) const MAX_DIRECT_FUNCTIONS: usize = 256;
const DET_DIRECT_CODE_BASE: CodeId = 0xA000_0000;
static SESSION_DIRECT_CODE_NEXT: AtomicU32 = AtomicU32::new(0xB000_0000);

#[derive(Clone)]
pub(super) struct GlobalTarget {
    pub(super) init_code: usize,
    pub(super) arity: usize,
    pub(super) direct_code: usize,
}

#[derive(Clone)]
pub(super) struct LocalTarget {
    pub(super) arity: usize,
    pub(super) direct_code: usize,
}

struct MatchedCallSite {
    start_pc: usize,
    end_pc: usize,
    hoisted_pcs: Vec<usize>,
    chain_pcs: Vec<usize>,
    direct_code: usize,
    args: Vec<usize>,
    guard_globals: Vec<(usize, usize)>,
    result_dst: usize,
    is_tail: bool,
}

/// Analyzes curried function chains and rewrites saturated calls to
/// [`Instr::CallDirect`] / [`Instr::TailCallDirect`].
///
/// When `skip_short_inlinable` is true (normal `PrepareOpts::all()`), non-recursive
/// tiny pure leaves that `opt_short_apply` will splice away completely are left
/// for `opt_short_apply` so they compile to zero frames.
#[expect(
    clippy::too_many_lines,
    reason = "two-phase whole-image chain discovery, synthesis, and call-site rewrite"
)]
pub(super) fn optimize_direct_calls(
    prepared: &mut Prepared,
    session_mode: bool,
    skip_short_inlinable: bool,
) {
    // Hoist dead `Drop`s before trailing `Apply`/`Call` first so tail sites are visible.
    forward_tail_calls(prepared);
    // Sink single-use local `Closure` definitions across straight-line calls/guards
    // right next to their consuming `Apply`/`TailApply` so local `let rec` chains match.
    for func in &mut prepared.functions {
        sink_local_closures_to_apply(func);
    }

    let orig_fn_count = prepared.functions.len();
    let recursive = compute_recursive_codes(prepared);

    // 1. Discover candidate global curried chains.
    let mut global_chains: BTreeMap<usize, (usize, CurriedChain)> = BTreeMap::new();
    for g_idx in 0..prepared.globals.len() {
        let Some((init_code, entry_code)) = match_static_global_closure(prepared, g_idx) else {
            continue;
        };
        let Some(chain) = analyze_curried_chain(prepared, entry_code, 0) else {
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
        global_chains.insert(g_idx, (init_code, chain));
    }

    // 2. Discover candidate local curried chains (`Closure { code, captures }`).
    let mut local_chains: BTreeMap<(usize, usize), CurriedChain> = BTreeMap::new();
    for func in &prepared.functions {
        for instr in &func.instructions {
            if let Instr::Closure { code, captures, .. } = instr {
                let key = (*code, captures.len());
                if local_chains.contains_key(&key) {
                    continue;
                }
                let Some(chain) = analyze_curried_chain(prepared, *code, captures.len()) else {
                    continue;
                };
                if skip_short_inlinable
                    && !chain.has_self_clos()
                    && !recursive.contains(&chain.leaf_code)
                    && !recursive.contains(&chain.entry_code)
                    && !is_option_match_helper_stub(prepared, &prepared.functions[chain.leaf_code])
                    && (analyze_short_pure(&prepared.functions[chain.leaf_code])
                        .is_some_and(|t| !t.has_trailing_call && !t.has_inner_call)
                        || is_unary_perform_shim(&prepared.functions[chain.leaf_code]))
                {
                    continue;
                }
                local_chains.insert(key, chain);
            }
        }
    }

    let static_globals = collect_static_closure_globals(prepared, session_mode);
    let mut used_globals: BTreeSet<usize> = BTreeSet::new();
    let mut used_locals: BTreeSet<(usize, usize)> = BTreeSet::new();
    for func in &prepared.functions {
        scan_used_candidates(
            &func.instructions,
            &global_chains,
            &local_chains,
            &static_globals,
            &mut used_globals,
            &mut used_locals,
        );
    }
    // 4. Synthesize direct entry points for every used candidate (plus binary
    //    comparators for `ListSortBy`).
    let mut next_ir: CodeId = prepared
        .ir_codes
        .iter()
        .copied()
        .max()
        .unwrap_or(0)
        .saturating_add(1)
        .max(DET_DIRECT_CODE_BASE);
    let mut created = 0usize;
    let mut global_targets: BTreeMap<usize, GlobalTarget> = BTreeMap::new();
    let mut local_targets: BTreeMap<(usize, usize), LocalTarget> = BTreeMap::new();

    for g_idx in used_globals {
        if created >= MAX_DIRECT_FUNCTIONS {
            break;
        }
        let (init_code, chain) = &global_chains[&g_idx];
        let direct_code = prepared.functions.len();
        let Some(direct_fn) = synthesize_direct_function(prepared, chain, direct_code) else {
            continue;
        };
        register_synth_function(
            prepared,
            direct_fn,
            chain.leaf_code,
            session_mode,
            &mut next_ir,
        );
        global_targets.insert(
            g_idx,
            GlobalTarget {
                init_code: *init_code,
                arity: chain.arity,
                direct_code,
            },
        );
        created += 1;
    }

    for key in used_locals {
        if created >= MAX_DIRECT_FUNCTIONS {
            break;
        }
        let chain = &local_chains[&key];
        let direct_code = prepared.functions.len();
        let Some(direct_fn) = synthesize_direct_function(prepared, chain, direct_code) else {
            continue;
        };
        register_synth_function(
            prepared,
            direct_fn,
            chain.leaf_code,
            session_mode,
            &mut next_ir,
        );
        local_targets.insert(
            key,
            LocalTarget {
                arity: chain.arity,
                direct_code,
            },
        );
        created += 1;
    }

    let known_locals: BTreeMap<(usize, usize), usize> = local_targets
        .iter()
        .filter(|(_, t)| t.arity == 2)
        .map(|(&k, t)| (k, t.direct_code))
        .collect();
    populate_binary_closures(prepared, &known_locals, session_mode, &mut next_ir);

    if !global_targets.is_empty() || !local_targets.is_empty() {
        let total_fns = prepared.functions.len();
        let _ = orig_fn_count;
        for func_idx in 0..total_fns {
            rewrite_call_sites_in_function(
                prepared,
                func_idx,
                &global_targets,
                &local_targets,
                &static_globals,
            );
        }
    }

    super::opt_direct_pool::optimize_direct_pool_and_nested(
        prepared,
        session_mode,
        skip_short_inlinable,
        &recursive,
        &global_chains,
        &local_chains,
        &mut global_targets,
        &mut local_targets,
        &mut next_ir,
        &mut created,
    );
}

pub(super) fn register_synth_function(
    prepared: &mut Prepared,
    func: super::opcode::CompiledFunction,
    origin_code: usize,
    session_mode: bool,
    next_ir: &mut CodeId,
) -> usize {
    let new_idx = prepared.functions.len();
    let syn_ir = if session_mode {
        SESSION_DIRECT_CODE_NEXT.fetch_add(1, Ordering::Relaxed)
    } else {
        let id = *next_ir;
        *next_ir = next_ir.saturating_add(1);
        id
    };
    let mut origin = origin_code;
    while let Some(&prev) = prepared.spec_origins.get(&origin) {
        origin = prev;
    }
    prepared.functions.push(func);
    prepared.ir_codes.push(syn_ir);
    prepared.code_indices.insert(syn_ir, new_idx);
    prepared.spec_origins.insert(new_idx, origin);
    new_idx
}

fn scan_used_candidates(
    instrs: &[Instr],
    global_chains: &BTreeMap<usize, (usize, CurriedChain)>,
    local_chains: &BTreeMap<(usize, usize), CurriedChain>,
    static_globals: &BTreeSet<usize>,
    used_globals: &mut BTreeSet<usize>,
    used_locals: &mut BTreeSet<(usize, usize)>,
) {
    let jump_targets = collect_jump_targets(instrs);
    let fallback_pcs = compute_fallback_pcs(instrs);
    for pc in 0..instrs.len() {
        if fallback_pcs[pc] {
            continue;
        }
        match &instrs[pc] {
            Instr::Global { dst, global } => {
                if let Some((_, chain)) = global_chains.get(global)
                    && match_curried_call_site(
                        instrs,
                        pc,
                        *dst,
                        &[],
                        chain.arity,
                        &jump_targets,
                        &fallback_pcs,
                        static_globals,
                    )
                    .is_some()
                {
                    used_globals.insert(*global);
                }
            }
            Instr::Closure {
                dst,
                code,
                captures,
            } => {
                let key = (*code, captures.len());
                if let Some(chain) = local_chains.get(&key)
                    && match_curried_call_site(
                        instrs,
                        pc,
                        *dst,
                        captures,
                        chain.arity,
                        &jump_targets,
                        &fallback_pcs,
                        static_globals,
                    )
                    .is_some()
                {
                    used_locals.insert(key);
                }
            }
            _ => {}
        }
    }
}

type DirectPatch = (Vec<(Instr, Option<MemorySpan>)>, usize, usize);

#[expect(
    clippy::too_many_lines,
    reason = "single-pass curried call site matching and guarded CallDirect rewriting"
)]
fn rewrite_call_sites_in_function(
    prepared: &mut Prepared,
    func_idx: usize,
    global_targets: &BTreeMap<usize, GlobalTarget>,
    local_targets: &BTreeMap<(usize, usize), LocalTarget>,
    static_globals: &BTreeSet<usize>,
) {
    let func = &prepared.functions[func_idx];
    let len = func.instructions.len();
    let jump_targets = collect_jump_targets(&func.instructions);
    let fallback_pcs = compute_fallback_pcs(&func.instructions);

    let mut sites: Vec<MatchedCallSite> = Vec::new();
    let mut pc = 0usize;
    while pc < len {
        if fallback_pcs[pc] {
            pc += 1;
            continue;
        }
        let matched = match &func.instructions[pc] {
            Instr::Global { dst, global } => global_targets.get(global).and_then(|t| {
                let (end_pc, hoisted, chain_pcs, args, result_dst, is_tail) =
                    match_curried_call_site(
                        &func.instructions,
                        pc,
                        *dst,
                        &[],
                        t.arity,
                        &jump_targets,
                        &fallback_pcs,
                        static_globals,
                    )?;
                Some(MatchedCallSite {
                    start_pc: pc,
                    end_pc,
                    hoisted_pcs: hoisted,
                    chain_pcs,
                    direct_code: t.direct_code,
                    args,
                    guard_globals: vec![(*global, t.init_code)],
                    result_dst,
                    is_tail,
                })
            }),
            Instr::Closure {
                dst,
                code,
                captures,
            } => local_targets.get(&(*code, captures.len())).and_then(|t| {
                let (end_pc, hoisted, chain_pcs, mut args, result_dst, is_tail) =
                    match_curried_call_site(
                        &func.instructions,
                        pc,
                        *dst,
                        captures,
                        t.arity,
                        &jump_targets,
                        &fallback_pcs,
                        static_globals,
                    )?;
                let mut full_args = captures.clone();
                full_args.append(&mut args);
                Some(MatchedCallSite {
                    start_pc: pc,
                    end_pc,
                    hoisted_pcs: hoisted,
                    chain_pcs,
                    direct_code: t.direct_code,
                    args: full_args,
                    guard_globals: Vec::new(),
                    result_dst,
                    is_tail,
                })
            }),
            _ => None,
        };
        if let Some(site) = matched {
            pc = site.end_pc + 1;
            sites.push(site);
        } else {
            pc += 1;
        }
    }

    if sites.is_empty() {
        return;
    }

    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = func
        .instructions
        .iter()
        .zip(&func.spans)
        .map(|(ins, &sp)| vec![(ins.clone(), sp)])
        .collect();

    let mut patches: BTreeMap<usize, DirectPatch> = BTreeMap::new();
    for site in sites {
        let mut chunk = Vec::with_capacity(site.hoisted_pcs.len() + 1 + site.chain_pcs.len());
        for &h_pc in &site.hoisted_pcs {
            chunk.push((func.instructions[h_pc].clone(), func.spans[h_pc]));
        }
        let direct_rel = chunk.len();
        let op = Box::new(DirectCallOp {
            dsts: vec![site.result_dst],
            code: site.direct_code,
            args: site.args,
            guard_globals: site.guard_globals,
            hit_pc: 0,
        });
        let direct_instr = if site.is_tail {
            Instr::TailCallDirect(op)
        } else {
            Instr::CallDirect(op)
        };
        chunk.push((direct_instr, func.spans[site.end_pc]));
        for &c_pc in &site.chain_pcs {
            chunk.push((func.instructions[c_pc].clone(), func.spans[c_pc]));
        }
        for slot in &mut repls[(site.start_pc + 1)..=site.end_pc] {
            slot.clear();
        }
        patches.insert(site.start_pc, (chunk, direct_rel, site.end_pc + 1));
    }

    let mut pc_fixes: Vec<(usize, usize)> = Vec::new();
    let mut running = 0usize;
    for (old_pc, repl) in repls.iter_mut().enumerate().take(len) {
        if let Some((chunk, rel, old_after)) = patches.remove(&old_pc) {
            pc_fixes.push((running + rel, old_after));
            running += chunk.len();
            *repl = chunk;
        } else {
            running += repl.len();
        }
    }

    let (new_instrs, new_spans) = rewrite_with_pc_map(repls, &pc_fixes);
    let block_len = compute_block_lengths(&new_instrs);
    let func_mut = &mut prepared.functions[func_idx];
    func_mut.instructions = new_instrs;
    func_mut.spans = new_spans;
    func_mut.block_len = block_len;
}

type RawCallMatch = (usize, Vec<usize>, Vec<usize>, Vec<usize>, usize, bool);

#[expect(clippy::too_many_arguments, reason = "flat curried call-site matcher")]
pub(super) fn match_curried_call_site(
    instrs: &[Instr],
    start_pc: usize,
    init_fn_slot: usize,
    captures: &[usize],
    arity: usize,
    jump_targets: &BTreeSet<usize>,
    fallback_pcs: &[bool],
    static_globals: &BTreeSet<usize>,
) -> Option<RawCallMatch> {
    if arity == 0 {
        return None;
    }
    let mut cap_set = BTreeSet::new();
    for &c in captures {
        if !cap_set.insert(c) {
            return None;
        }
    }
    let mut cur_fn = init_fn_slot;
    let mut chain_slots = BTreeSet::from([init_fn_slot]);
    let mut chain_pcs = vec![start_pc];
    let mut hoisted_pcs = Vec::new();
    let mut args: Vec<usize> = Vec::with_capacity(arity);
    let mut pc = start_pc + 1;

    while args.len() < arity {
        if pc >= instrs.len() || jump_targets.contains(&pc) || fallback_pcs[pc] {
            return None;
        }
        let ins = &instrs[pc];
        match *ins {
            Instr::Apply {
                dst,
                function,
                argument,
            } if function == cur_fn => {
                if chain_slots.contains(&argument)
                    || cap_set.contains(&argument)
                    || args.contains(&argument)
                {
                    return None;
                }
                chain_pcs.push(pc);
                args.push(argument);
                if args.len() == arity {
                    return Some((pc, hoisted_pcs, chain_pcs, args, dst, false));
                }
                if chain_slots.contains(&dst) || cap_set.contains(&dst) || args.contains(&dst) {
                    return None;
                }
                cur_fn = dst;
                chain_slots.insert(dst);
                pc += 1;
            }
            Instr::TailApply {
                dst,
                function,
                argument,
            } if function == cur_fn && args.len() + 1 == arity => {
                if chain_slots.contains(&argument)
                    || cap_set.contains(&argument)
                    || args.contains(&argument)
                {
                    return None;
                }
                chain_pcs.push(pc);
                args.push(argument);
                return Some((pc, hoisted_pcs, chain_pcs, args, dst, true));
            }
            _ => {
                if !is_hoistable_arg(ins, static_globals) {
                    return None;
                }
                for &s in chain_slots.iter().chain(cap_set.iter()).chain(args.iter()) {
                    if instr_reads_slot(ins, s) || instr_writes_slot(ins, s) {
                        return None;
                    }
                }
                hoisted_pcs.push(pc);
                pc += 1;
            }
        }
    }
    None
}
