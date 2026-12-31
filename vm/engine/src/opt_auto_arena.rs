//! Conservative bytecode escape and bounded scratch-arena placement pass for
//! the Engine register VM (`#2564`).
//!
//! Operates as pure side metadata ([`VmArenaPlan`]) on [`Prepared`] with zero
//! new bytecode opcodes so `prepare_base`, `verify_bytecode`, Lean bytecode
//! certification, and `size_of::<Instr>()` remain untouched.

use std::collections::BTreeSet;

use super::opcode::{CompiledFunction, Instr, Prepared};
use super::opt_auto_arena_scan::{
    Candidate, Flows, collect_loop_body_codes, compute_param_borrows, func_has_disallowed_ops,
    guarded_fallback_map, has_self_tail_call, scan_candidates,
};

/// Per-function scratch-arena placement plan attached to [`Prepared`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct VmArenaPlan {
    /// The places of the non-escaping `Construct` / `Record` instructions.
    pub sites: BTreeSet<usize>,
    /// Global guards required so skipped `CallDirect` fallbacks stay unreachable.
    pub guard_globals: Vec<(usize, usize)>,
}

/// Summary report of Engine scratch-arena inference across a [`Prepared`] image.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct VmArenaReport {
    pub analyzed_functions: usize,
    pub fast_skipped_functions: usize,
    pub admitted_functions: usize,
    pub admitted_sites: usize,
    pub skipped_effectful_or_complex: usize,
    pub skipped_escaping_sites: usize,
    pub skipped_below_threshold: usize,
}

/// Computes bounded per-frame scratch arena plans for `prepared`.
pub(super) fn optimize_auto_arenas(prepared: &mut Prepared) {
    prepared.arena_plans.clear();
    let mut report = VmArenaReport::default();

    let loop_body_codes = collect_loop_body_codes(prepared);
    let param_borrows = compute_param_borrows(prepared);
    let fn_guards: Vec<Vec<(usize, usize)>> = prepared
        .functions
        .looks()
        .map(|f| guarded_fallback_map(&f).1)
        .collect();

    for (code, func) in prepared.functions.looks().enumerate() {
        if prepared.held.contains(&code) {
            report.fast_skipped_functions += 1;
            continue;
        }
        let Some(cands) = scan_candidates(&func) else {
            report.fast_skipped_functions += 1;
            continue;
        };
        report.analyzed_functions += 1;
        if func_has_disallowed_ops(&func) {
            report.skipped_effectful_or_complex += cands.len();
            continue;
        }
        let is_iter_fn = loop_body_codes.contains(&code) || has_self_tail_call(code, &func);
        if let Some(plan) = analyze_function(
            &func,
            &cands,
            &param_borrows,
            &fn_guards,
            is_iter_fn,
            &mut report,
        ) && !plan.sites.is_empty()
        {
            report.admitted_functions += 1;
            report.admitted_sites += plan.sites.len();
            prepared.arena_plans.insert(code, plan);
        }
    }

    prepared.arena_report = report;
}

fn analyze_function(
    func: &CompiledFunction,
    cands: &[Candidate],
    borrows: &[Vec<bool>],
    fn_guards: &[Vec<(usize, usize)>],
    is_iter_fn: bool,
    report: &mut VmArenaReport,
) -> Option<VmArenaPlan> {
    let (is_fallback, mut guard_globals) = guarded_fallback_map(func);
    let mut seen_guards: BTreeSet<(usize, usize)> = guard_globals.iter().copied().collect();
    let mut def_count = vec![0u16; func.slots];
    for (pc, instr) in func.instructions.iter().enumerate() {
        if is_fallback[pc] {
            continue;
        }
        instr.for_each_write_slot(|slot| def_count[slot] = def_count[slot].saturating_add(1));
        let callee = match instr {
            Instr::Call { code, .. } => *code,
            Instr::CallDirect(op) => op.code,
            _ => continue,
        };
        // what a callee does with its arguments holds only behind its own guards
        if borrows[callee].contains(&true) {
            let of_callee = fn_guards[callee].iter().copied();
            guard_globals.extend(of_callee.filter(|&guard| seen_guards.insert(guard)));
        }
    }

    let mut flows = Flows::of(func, &is_fallback, borrows);
    let written_twice = |slot: &usize| def_count[*slot] != 1;
    flows
        .escapes
        .extend(cands.iter().map(|c| c.dst).filter(written_twice));
    let (escapes, _) = flows.escaping(func.slots);
    let sites: BTreeSet<usize> = cands
        .iter()
        .filter(|c| !is_fallback[c.pc] && !escapes[c.dst])
        .map(|c| c.pc)
        .collect();
    report.skipped_escaping_sites += cands.len() - sites.len();

    let min_sites = if is_iter_fn { 1 } else { 2 };
    if sites.len() < min_sites {
        report.skipped_below_threshold += sites.len();
        return None;
    }
    Some(VmArenaPlan {
        sites,
        guard_globals,
    })
}
