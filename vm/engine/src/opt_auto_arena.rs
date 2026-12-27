//! Conservative bytecode escape and bounded scratch-arena placement pass for
//! the Engine register VM (`#2564`).
//!
//! Operates as pure side metadata ([`VmArenaPlan`]) on [`Prepared`] with zero
//! new bytecode opcodes so `prepare_base`, `verify_bytecode`, Lean bytecode
//! certification, and `size_of::<Instr>()` remain untouched.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::BinOp;

use super::opcode::{CompiledFunction, Instr, Prepared, ValueSource};
use super::opt_auto_arena_scan::{
    Candidate, collect_loop_body_codes, compute_param_borrows, func_has_disallowed_ops,
    guarded_fallback_map, has_self_tail_call, is_borrowing_primitive, pat_has_list_rest,
    scan_candidates,
};

/// Per-function scratch-arena placement plan attached to [`Prepared`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct VmArenaPlan {
    /// Bytecode PC -> `needs_finalizer` for non-escaping `Construct` / `Record` sites.
    pub sites: BTreeMap<usize, bool>,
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
    pub finalizable_sites: usize,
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
        .iter()
        .map(|f| guarded_fallback_map(f).1)
        .collect();

    for (code, func) in prepared.functions.iter().enumerate() {
        if prepared.held.contains(&code) {
            report.fast_skipped_functions += 1;
            continue;
        }
        let Some(cands) = scan_candidates(func) else {
            report.fast_skipped_functions += 1;
            continue;
        };
        report.analyzed_functions += 1;
        if func_has_disallowed_ops(func) {
            report.skipped_effectful_or_complex += cands.len();
            continue;
        }
        let is_iter_fn = loop_body_codes.contains(&code) || has_self_tail_call(code, func);
        if let Some(plan) = analyze_function(
            func,
            &cands,
            &param_borrows,
            &fn_guards,
            is_iter_fn,
            &mut report,
        ) && !plan.sites.is_empty()
        {
            report.admitted_functions += 1;
            report.admitted_sites += plan.sites.len();
            report.finalizable_sites += plan.sites.values().filter(|&&f| f).count();
            prepared.arena_plans.insert(code, plan);
        }
    }

    prepared.arena_report = report;
}

#[expect(
    clippy::too_many_lines,
    reason = "single intra-procedural slot-escape solver and finalizer classifier for VM bytecode"
)]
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
    let slots = func.slots;
    let mut def_count = vec![0u16; slots];
    let mut is_scalar_lit = vec![false; slots];
    for (pc, instr) in func.instructions.iter().enumerate() {
        if is_fallback[pc] {
            continue;
        }
        for d in instr_dsts(instr) {
            if d < slots {
                def_count[d] = def_count[d].saturating_add(1);
            }
        }
        if let Instr::Literal { dst, .. } = instr
            && *dst < slots
        {
            is_scalar_lit[*dst] = true;
        }
    }

    let mut cand_by_slot: BTreeMap<usize, usize> = BTreeMap::new();
    let mut self_esc = vec![false; slots];
    let mut field_esc = vec![false; slots];
    let mut alias_edges: Vec<(usize, usize, bool)> = Vec::new();
    let mut container_fields: Vec<(usize, usize)> = Vec::new();

    for (idx, c) in cands.iter().enumerate() {
        if !is_fallback[c.pc] && def_count[c.dst] == 1 {
            cand_by_slot.insert(c.dst, idx);
        } else {
            self_esc[c.dst] = true;
        }
        for &f in &c.fields {
            container_fields.push((f, c.dst));
        }
    }

    for (pc, instr) in func.instructions.iter().enumerate() {
        if is_fallback[pc] {
            continue;
        }
        match instr {
            Instr::Move { dst, src } | Instr::Dup { src, dst } => {
                alias_edges.push((*dst, *src, false));
            }
            Instr::Project {
                dst, object: src, ..
            }
            | Instr::ProjectOwned {
                dst, object: src, ..
            }
            | Instr::Field {
                dst, object: src, ..
            }
            | Instr::FieldSlot {
                dst, object: src, ..
            }
            | Instr::UnwrapOption {
                dst, option: src, ..
            }
            | Instr::FromResult { dst, src }
            | Instr::UnboxBorrow { dst, object: src }
            | Instr::UnboxConsume { dst, object: src } => {
                alias_edges.push((*dst, *src, true));
            }
            Instr::UnpackOwned {
                object,
                reuse_dst,
                dsts,
                ..
            } => {
                if reuse_dst.is_some() {
                    self_esc[*object] = true;
                }
                for &(_, dst) in dsts {
                    alias_edges.push((dst, *object, true));
                }
            }
            Instr::Match {
                dst,
                object,
                pattern,
            } => {
                if pat_has_list_rest(pattern) {
                    self_esc[*object] = true;
                }
                alias_edges.push((*dst, *object, true));
            }
            Instr::Return { value }
            | Instr::Raise { src: value }
            | Instr::Die { src: value }
            | Instr::FailureRethrow { src: value }
            | Instr::VarMake { src: value, .. }
            | Instr::VarSet { value, .. }
            | Instr::WriteCell { value, .. }
            | Instr::BoxAggregate { value, .. } => {
                self_esc[*value] = true;
            }
            Instr::LoopExit { value: Some(v), .. } => self_esc[*v] = true,
            Instr::ReturnMulti { values } => {
                for &v in values {
                    self_esc[v] = true;
                }
            }
            Instr::Closure { captures, .. } => {
                for &s in captures {
                    self_esc[s] = true;
                }
            }
            Instr::ClosureSpec(op) => {
                for &s in &op.captures {
                    self_esc[s] = true;
                }
            }
            Instr::Apply {
                function, argument, ..
            }
            | Instr::TailApply {
                function, argument, ..
            } => {
                self_esc[*function] = true;
                self_esc[*argument] = true;
            }
            Instr::Call { code, args, .. } => {
                let sum = borrows.get(*code);
                for (i, &a) in args.iter().enumerate() {
                    if !sum.and_then(|v| v.get(i)).copied().unwrap_or(false) {
                        self_esc[a] = true;
                    }
                }
            }
            Instr::CallDirect(op) => {
                let sum = borrows.get(op.code);
                for (i, &a) in op.args.iter().enumerate() {
                    if !sum.and_then(|v| v.get(i)).copied().unwrap_or(false) {
                        self_esc[a] = true;
                    } else if let Some(cg) = fn_guards.get(op.code) {
                        for &g in cg {
                            if seen_guards.insert(g) {
                                guard_globals.push(g);
                            }
                        }
                    }
                }
            }
            Instr::TailCall { args, .. }
            | Instr::Loop { args, .. }
            | Instr::ListCb { args, .. } => {
                for &a in args {
                    self_esc[a] = true;
                }
            }
            Instr::TailCallDirect(op) => {
                for &a in &op.args {
                    self_esc[a] = true;
                }
            }
            Instr::Update { object, values, .. } => {
                self_esc[*object] = true;
                for &v in values {
                    self_esc[v] = true;
                }
            }
            Instr::Reuse {
                object,
                fields,
                dicts,
                ..
            } => {
                self_esc[*object] = true;
                for &f in fields.iter().chain(dicts.iter()) {
                    self_esc[f] = true;
                }
            }
            Instr::ReuseRecord { object, fields, .. } => {
                self_esc[*object] = true;
                for &(_, f) in fields {
                    self_esc[f] = true;
                }
            }
            Instr::Dictionary { entries, .. } => {
                for &(_, s, _) in entries {
                    self_esc[s] = true;
                }
            }
            Instr::UpdateCell {
                right: ValueSource::Slot(s),
                ..
            } => self_esc[*s] = true,
            Instr::Binary {
                op: BinOp::ListConcat,
                left,
                right,
                ..
            } => {
                self_esc[*left] = true;
                self_esc[*right] = true;
            }
            Instr::Primitive { kind, args, .. } if !is_borrowing_primitive(*kind) => {
                for &a in args {
                    self_esc[a] = true;
                }
            }
            Instr::ListSortBy { cmp, list, .. } => {
                self_esc[*cmp] = true;
                self_esc[*list] = true;
            }
            Instr::SeqOpen { source, .. }
            | Instr::SeqOfList { list: source, .. }
            | Instr::SeqToList { seq: source, .. } => {
                self_esc[*source] = true;
            }
            _ => {}
        }
    }

    for _ in 0..16 {
        let mut changed = false;
        for &(dst, src, is_field) in &alias_edges {
            if self_esc[dst] {
                if is_field {
                    if !field_esc[src] {
                        field_esc[src] = true;
                        changed = true;
                    }
                } else if !self_esc[src] {
                    self_esc[src] = true;
                    changed = true;
                }
            }
            if field_esc[dst] && !field_esc[src] {
                field_esc[src] = true;
                changed = true;
            }
        }
        for &(child, parent) in &container_fields {
            if (self_esc[parent] || field_esc[parent]) && !self_esc[child] {
                self_esc[child] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut admitted_indices = Vec::new();
    for (idx, c) in cands.iter().enumerate() {
        if self_esc[c.dst] || !cand_by_slot.contains_key(&c.dst) {
            report.skipped_escaping_sites += 1;
        } else {
            admitted_indices.push(idx);
        }
    }

    let min_sites = if is_iter_fn { 1 } else { 2 };
    if admitted_indices.len() < min_sites {
        report.skipped_below_threshold += admitted_indices.len();
        return None;
    }

    let scratch_slots: BTreeSet<usize> = admitted_indices.iter().map(|&i| cands[i].dst).collect();
    let mut sites = BTreeMap::new();
    for idx in admitted_indices {
        let c = &cands[idx];
        let needs_fin = c
            .fields
            .iter()
            .any(|&f| !is_scalar_lit[f] && !scratch_slots.contains(&f));
        sites.insert(c.pc, needs_fin);
    }
    Some(VmArenaPlan {
        sites,
        guard_globals,
    })
}

fn instr_dsts(instr: &Instr) -> Vec<usize> {
    match instr {
        Instr::Literal { dst, .. }
        | Instr::String { dst, .. }
        | Instr::BigInt { dst, .. }
        | Instr::Label { dst, .. }
        | Instr::ServiceTag { dst, .. }
        | Instr::ReadOwnerEvidence { dst }
        | Instr::Dup { dst, .. }
        | Instr::Move { dst, .. }
        | Instr::Binary { dst, .. }
        | Instr::Compute { dst, .. }
        | Instr::Not { dst, .. }
        | Instr::Neg { dst, .. }
        | Instr::IntBit { dst, .. }
        | Instr::Primitive { dst, .. }
        | Instr::StringPredicate { dst, .. }
        | Instr::Construct { dst, .. }
        | Instr::DropReuse { dst, .. }
        | Instr::Reuse { dst, .. }
        | Instr::ReuseRecord { dst, .. }
        | Instr::BoxAggregate { dst, .. }
        | Instr::UnboxBorrow { dst, .. }
        | Instr::UnboxConsume { dst, .. }
        | Instr::Project { dst, .. }
        | Instr::ProjectOwned { dst, .. }
        | Instr::Record { dst, .. }
        | Instr::Field { dst, .. }
        | Instr::FieldSlot { dst, .. }
        | Instr::Update { dst, .. }
        | Instr::Match { dst, .. }
        | Instr::MatchFlag { dst, .. }
        | Instr::Closure { dst, .. }
        | Instr::Apply { dst, .. }
        | Instr::TailApply { dst, .. }
        | Instr::Call { dst, .. }
        | Instr::TailCall { dst, .. }
        | Instr::Global { dst, .. }
        | Instr::Dictionary { dst, .. }
        | Instr::Method { dst, .. }
        | Instr::Structure { dst, .. }
        | Instr::LoadPool { dst, .. }
        | Instr::VarMake { dst, .. }
        | Instr::VarGet { dst, .. }
        | Instr::ReadCell { dst, .. }
        | Instr::Loop { dst, .. }
        | Instr::UnwrapOption { dst, .. }
        | Instr::FromResult { dst, .. }
        | Instr::Recovery { dst, .. }
        | Instr::ListSortBy { dst, .. }
        | Instr::ListCb { dst, .. }
        | Instr::SeqOpen { dst, .. }
        | Instr::SeqNext { dst, .. }
        | Instr::SeqOfList { dst, .. }
        | Instr::SeqToList { dst, .. }
        | Instr::RefGet { dst, .. }
        | Instr::RefSame { dst, .. } => vec![*dst],
        Instr::ClosureSpec(op) => vec![op.dst],
        Instr::CallDirect(op) | Instr::TailCallDirect(op) => op.dsts.clone(),
        Instr::UnpackOwned {
            reuse_dst, dsts, ..
        } => {
            let mut out: Vec<usize> = dsts.iter().map(|&(_, d)| d).collect();
            if let Some(r) = reuse_dst {
                out.push(*r);
            }
            out
        }
        Instr::ListGetBranch { dst: Some(d), .. }
        | Instr::StringCharCodeAtBranch { dst: Some(d), .. }
        | Instr::SeqNextBranch { dst: Some(d), .. }
        | Instr::HamtGetBranch { dst: Some(d), .. } => vec![*d],
        _ => Vec::new(),
    }
}
