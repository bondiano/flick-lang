//! Direct 2-argument comparator closure registration for `Instr::ListSortBy`.
//!
//! Synthesizes uncurried direct entry points in `Prepared::binary_closures`
//! for curried `(entry_code, outer_caps)` pairs of arity 2 so native VM list
//! sorting dispatches `cmp(lhs, rhs)` in one call frame without intermediate
//! closure allocations.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::{CodeId, MemorySpan};

use super::block_table::compute_block_lengths;
use super::opcode::{Instr, PoolNodeKind, Prepared};
use super::opt_direct_body::{
    analyze_curried_chain, is_hoistable_arg_instr, synthesize_direct_function,
};
use super::opt_direct_call::match_curried_call_site;
use super::opt_pc::{
    collect_jump_targets, compute_fallback_pcs, is_block_end, rewrite_with_pc_map,
};
use super::opt_scalar_pass::match_static_global_closure;
use super::opt_slots::{instr_reads_slot, instr_writes_slot};
use super::opt_synth::{
    MAX_BINARY_CLOSURE_FUNCTIONS, MAX_DIRECT_FUNCTIONS, can_synth, register_synth_function,
};

/// What can run before the parts of a curried call that come before it, as it neither
/// fails nor does anything that code can see.
#[derive(Default)]
pub(super) struct Hoistable {
    /// The globals whose initializer only makes a closure without captures.
    globals: BTreeSet<usize>,
    /// The helpers that only such instructions make up, as those for an `if` between
    /// the arguments.
    helpers: BTreeSet<usize>,
}

impl Hoistable {
    /// Code of a session can be replaced, so nothing is known about its functions.
    pub(super) fn of(prepared: &Prepared, session_mode: bool) -> Self {
        let mut hoistable = Self::default();
        if session_mode {
            return hoistable;
        }
        let is_static = |global: &usize| match_static_global_closure(prepared, *global).is_some();
        hoistable.globals = (0..prepared.globals.len()).filter(is_static).collect();
        loop {
            let known = hoistable.helpers.len();
            for (code, function) in prepared.functions.iter().enumerate() {
                // one that calls itself never gets there
                if function.debug.joins_caller
                    && !hoistable.helpers.contains(&code)
                    && (function.instructions.iter()).all(|instr| hoistable.admits_in_helper(instr))
                {
                    hoistable.helpers.insert(code);
                }
            }
            if hoistable.helpers.len() == known {
                return hoistable;
            }
        }
    }

    pub(super) fn admits(&self, instr: &Instr) -> bool {
        match instr {
            Instr::Global { global, .. } => self.globals.contains(global),
            Instr::Call { code, .. } => self.helpers.contains(code),
            _ => is_hoistable_arg_instr(instr),
        }
    }

    fn admits_in_helper(&self, instr: &Instr) -> bool {
        match instr {
            Instr::TailCall { code, .. } => self.helpers.contains(code),
            Instr::Branch { .. }
            | Instr::CompareBranch { .. }
            | Instr::Jump { .. }
            | Instr::Return { .. } => true,
            _ => self.admits(instr),
        }
    }
}

pub(super) fn synth_chain_entry(
    prepared: &mut Prepared,
    chain: &super::opt_direct_body::CurriedChain,
    session_mode: bool,
    next_ir: &mut CodeId,
    created: &mut usize,
) -> Option<usize> {
    let key = (chain.entry_code, chain.outer_caps);
    if let Some(&known) = prepared.binary_closures.get(&key) {
        return Some(known);
    }
    if *created >= MAX_DIRECT_FUNCTIONS || !can_synth(prepared, 1) {
        return None;
    }
    let direct_code = prepared.functions.len();
    let direct_fn = synthesize_direct_function(prepared, chain, direct_code)?;
    register_synth_function(prepared, direct_fn, chain.leaf_code, session_mode, next_ir);
    *created += 1;
    Some(direct_code)
}

/// Registers direct 2-argument entry points for curried `(entry_code, outer_caps)`
/// comparator closures when `prepared` executes [`Instr::ListSortBy`].
pub(super) fn populate_binary_closures(
    prepared: &mut Prepared,
    known_directs: &BTreeMap<(usize, usize), usize>,
    session_mode: bool,
    next_ir: &mut CodeId,
) {
    let has_binary_cb = prepared.functions.iter().any(|f| {
        f.instructions.iter().any(|i| {
            matches!(i, Instr::ListSortBy { .. })
                || matches!(i, Instr::ListCb { op, .. } if op.callback_arity() == 2)
        })
    });
    if !has_binary_cb {
        return;
    }

    let mut candidates: BTreeSet<(usize, usize)> = BTreeSet::new();
    for g_idx in 0..prepared.globals.len() {
        if let Some((_, entry_code)) = match_static_global_closure(prepared, g_idx) {
            candidates.insert((entry_code, 0));
        }
    }
    for func in &prepared.functions {
        for instr in &func.instructions {
            match instr {
                Instr::Closure { code, captures, .. } => {
                    candidates.insert((*code, captures.len()));
                }
                Instr::ClosureSpec(spec) => {
                    candidates.insert((spec.base_code, spec.captures.len()));
                    candidates.insert((spec.spec_code, spec.kept_captures.len()));
                }
                _ => {}
            }
        }
    }

    let mut binary_created = 0usize;
    for (entry_code, outer_caps) in candidates {
        if prepared
            .binary_closures
            .contains_key(&(entry_code, outer_caps))
        {
            continue;
        }
        if let Some(&direct_code) = known_directs.get(&(entry_code, outer_caps))
            && prepared
                .functions
                .get(direct_code)
                .is_some_and(|f| f.params.len() == outer_caps + 2)
        {
            prepared
                .binary_closures
                .insert((entry_code, outer_caps), direct_code);
            continue;
        }
        if binary_created >= MAX_BINARY_CLOSURE_FUNCTIONS || !can_synth(prepared, 1) {
            break;
        }
        let Some(chain) = analyze_curried_chain(prepared, entry_code, outer_caps) else {
            continue;
        };
        if chain.arity != 2 || chain.has_self_clos() {
            continue;
        }
        let direct_code = prepared.functions.len();
        let Some(direct_fn) = synthesize_direct_function(prepared, &chain, direct_code) else {
            continue;
        };
        if direct_fn.params.len() != outer_caps + 2 {
            continue;
        }
        register_synth_function(prepared, direct_fn, chain.leaf_code, session_mode, next_ir);
        binary_created += 1;
        prepared
            .binary_closures
            .insert((entry_code, outer_caps), direct_code);
    }

    let binary_fns: Vec<usize> = prepared.binary_closures.values().copied().collect();
    for func_idx in binary_fns {
        fuse_curried_pool_binary_calls(prepared, func_idx);
    }
}

struct PoolBinaryMatch {
    f_slot: usize,
    pool_id: usize,
    hit_pc: usize,
    entry_code: usize,
    direct_code: usize,
    apply_pc: usize,
    end_pc: usize,
    hoisted_pcs: Vec<usize>,
    args: Vec<usize>,
    result_dst: usize,
}

fn match_pool_binary_call(
    prepared: &Prepared,
    func_idx: usize,
    pc: usize,
    jump_targets: &BTreeSet<usize>,
    fallback_pcs: &[bool],
) -> Option<PoolBinaryMatch> {
    let func = &prepared.functions[func_idx];
    let len = func.instructions.len();
    let Instr::LoadPool {
        dst: f_slot,
        pool_id,
        hit_pc,
    } = &func.instructions[pc]
    else {
        return None;
    };
    let entry = prepared.dict_pool.get(*pool_id)?;
    let PoolNodeKind::Closure {
        code: entry_code,
        captures,
    } = &entry.kind
    else {
        return None;
    };
    if !captures.is_empty() {
        return None;
    }
    let &direct_code = prepared.binary_closures.get(&(*entry_code, 0))?;
    if direct_code == func_idx {
        return None;
    }

    let mut scan = *hit_pc;
    let mut first_apply_pc = None;
    while scan < len && (scan == *hit_pc || !jump_targets.contains(&scan)) && !fallback_pcs[scan] {
        let ins = &func.instructions[scan];
        if let Instr::Apply {
            function, argument, ..
        } = *ins
            && function == *f_slot
            && argument != *f_slot
        {
            first_apply_pc = Some(scan);
            break;
        }
        if is_block_end(ins) || instr_reads_slot(ins, *f_slot) || instr_writes_slot(ins, *f_slot) {
            break;
        }
        scan += 1;
    }
    let apply_pc = first_apply_pc?;
    if apply_pc == 0 || jump_targets.contains(&apply_pc) {
        return None;
    }
    let (end_pc, hoisted_pcs, _chain_pcs, args, result_dst, true) = match_curried_call_site(
        &func.instructions,
        apply_pc - 1,
        *f_slot,
        &[],
        2,
        jump_targets,
        fallback_pcs,
        &Hoistable::default(),
    )?
    else {
        return None;
    };
    if end_pc + 1 >= len
        || jump_targets.contains(&(end_pc + 1))
        || !matches!(func.instructions[end_pc + 1], Instr::Return { value } if value == result_dst)
    {
        return None;
    }

    Some(PoolBinaryMatch {
        f_slot: *f_slot,
        pool_id: *pool_id,
        hit_pc: *hit_pc,
        entry_code: *entry_code,
        direct_code,
        apply_pc,
        end_pc,
        hoisted_pcs,
        args,
        result_dst,
    })
}

fn try_sink_dict_load_pool(
    prepared: &Prepared,
    func_idx: usize,
    pc: usize,
    matched: &PoolBinaryMatch,
    jump_targets: &BTreeSet<usize>,
    patches: &mut BTreeMap<usize, Vec<(Instr, Option<MemorySpan>)>>,
) {
    let func = &prepared.functions[func_idx];
    let len = func.instructions.len();
    if pc + 3 >= len
        || matched.hit_pc != pc + 2
        || pc < 2
        || jump_targets.contains(&(pc - 1))
        || jump_targets.contains(&(pc + 1))
    {
        return;
    }
    let Instr::LoadPool {
        dst: d_slot,
        pool_id: d_pool,
        hit_pc: d_hit,
    } = &func.instructions[pc - 2]
    else {
        return;
    };
    if *d_hit != pc
        || func.instructions.iter().enumerate().any(|(idx, ins)| {
            let mut other = false;
            if idx != pc - 2 {
                ins.for_each_pc_target(|t| {
                    if t == pc {
                        other = true;
                    }
                });
            }
            other
        })
    {
        return;
    }
    let (
        Instr::Global {
            dst: g_dst,
            global: d_glob,
        },
        Instr::Method {
            dst: m_dst,
            dictionary,
            field: _,
        },
    ) = (&func.instructions[pc - 1], &func.instructions[pc + 1])
    else {
        return;
    };
    if *g_dst != *d_slot
        || *m_dst != matched.f_slot
        || *dictionary != *d_slot
        || !matches!(func.instructions[pc + 2], Instr::Drop { src } if src == *d_slot)
    {
        return;
    }

    patches.insert(
        pc - 2,
        vec![
            (
                Instr::LoadPool {
                    dst: matched.f_slot,
                    pool_id: matched.pool_id,
                    hit_pc: pc + 3,
                },
                func.spans[pc],
            ),
            (
                Instr::LoadPool {
                    dst: *d_slot,
                    pool_id: *d_pool,
                    hit_pc: pc + 1,
                },
                func.spans[pc - 2],
            ),
            (
                Instr::Global {
                    dst: *d_slot,
                    global: *d_glob,
                },
                func.spans[pc - 1],
            ),
        ],
    );
    patches.insert(pc - 1, Vec::new());
    patches.insert(pc, Vec::new());
}

fn fuse_curried_pool_binary_calls(prepared: &mut Prepared, func_idx: usize) {
    let func = &prepared.functions[func_idx];
    let len = func.instructions.len();
    let jump_targets = collect_jump_targets(&func.instructions);
    let fallback_pcs = compute_fallback_pcs(&func.instructions);

    let mut patches: BTreeMap<usize, Vec<(Instr, Option<MemorySpan>)>> = BTreeMap::new();
    let mut guard_offsets: Vec<(usize, usize)> = Vec::new();
    let mut pc = 0usize;

    while pc < len {
        if fallback_pcs[pc] {
            pc += 1;
            continue;
        }
        let Some(m) = match_pool_binary_call(prepared, func_idx, pc, &jump_targets, &fallback_pcs)
        else {
            pc += 1;
            continue;
        };

        let sp = func.spans[m.apply_pc];
        let mut chunk = Vec::with_capacity(m.hoisted_pcs.len() + 5);
        chunk.push((
            Instr::GuardInlined {
                callee: Some((m.f_slot, m.entry_code)),
                miss_pc: 0,
            },
            sp,
        ));
        chunk.push((Instr::Drop { src: m.f_slot }, sp));
        for h_pc in &m.hoisted_pcs {
            chunk.push((func.instructions[*h_pc].clone(), func.spans[*h_pc]));
        }
        chunk.push((
            Instr::TailCall {
                dst: m.result_dst,
                code: m.direct_code,
                args: m.args.clone(),
            },
            func.spans[m.end_pc],
        ));
        chunk.push((
            func.instructions[m.end_pc + 1].clone(),
            func.spans[m.end_pc + 1],
        ));
        let fb_rel = chunk.len();
        chunk.push((func.instructions[m.apply_pc].clone(), sp));
        patches.insert(m.apply_pc, chunk);
        guard_offsets.push((m.apply_pc, fb_rel));
        // If `LoadPool(d); Global(d); LoadPool(f_slot, hit_pc = pc+2); Method(f_slot, d, ..); Drop(d)`
        // sits immediately before `apply_pc`, sink `LoadPool(d)` into `LoadPool(f_slot)`'s slow
        // fallback so pool hits never duplicate or drop the intermediate dictionary.
        try_sink_dict_load_pool(prepared, func_idx, pc, &m, &jump_targets, &mut patches);
        pc = m.end_pc + 2;
    }

    if patches.is_empty() {
        return;
    }

    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = func
        .instructions
        .iter()
        .cloned()
        .zip(func.spans.iter().copied())
        .map(|item| vec![item])
        .collect();
    let mut new_guard_patches: Vec<(usize, usize)> = Vec::with_capacity(guard_offsets.len());
    let mut running = 0usize;
    for (old_pc, repl) in repls.iter_mut().enumerate().take(len) {
        if let Some(chunk) = patches.remove(&old_pc) {
            if let Some(&(_, fb_rel)) = guard_offsets.iter().find(|&&(p, _)| p == old_pc) {
                new_guard_patches.push((running, running + fb_rel));
            }
            running += chunk.len();
            *repl = chunk;
        } else {
            running += repl.len();
        }
    }

    let (mut new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    for (guard_idx, fb_idx) in new_guard_patches {
        if let Instr::GuardInlined { miss_pc, .. } = &mut new_instrs[guard_idx] {
            *miss_pc = fb_idx;
        }
    }
    let block_len = compute_block_lengths(&new_instrs);
    let func_mut = &mut prepared.functions[func_idx];
    func_mut.instructions = new_instrs;
    func_mut.spans = new_spans;
    func_mut.block_len = block_len;
}
