//! Fused `Option` combinator chain optimization pass (`#2115`).
//!
//! Eliminates transient `Option` wrappers, `DropReuse`/`Reuse` pairs,
//! combinator frames, and single-use callback closures when `Option.map`,
//! `Option.filter`, `Option.bind`, `Option.is_some`, or `Option.is_none`
//! flows directly into an immediate `Option` match or `Option.with_default`.
//!
//! Soundness of the constructor-match folding and dead-wrapper elimination
//! model (`Flick.Bytecode.adtFuse_sim`, `Flick.Bytecode.optimizeAll_sim`) is
//! proved in Lean in `formal/Formal/Bytecode/Opt/AdtFuse.lean`.

use std::collections::BTreeSet;

use flick_core::ir::memory::{MemorySpan, ValueRep};
use flick_core::ir::{Pat, Rep};
use flick_core::types::Constructor;

use super::opcode::{CompiledFunction, Instr, Prepared};
use super::opt_adt_fuse_clean::{
    cancel_dead_literal_drops, collapse_dead_drop_reuse, elide_dead_closures,
    promote_project_drop_to_owned,
};
use super::opt_adt_fuse_filter::fold_filter_dup_match;
use super::opt_adt_fuse_splice::{inline_known_callbacks, splice_std_option_calls};
use super::opt_join_calls::{is_frame_scoped_instr, thread_jumps};
use super::opt_list_get::{scan_drop_opt_prefix, scan_some_bind_prefix};
use super::opt_pc::{
    collect_jump_targets, collect_target_counts, compact_reachable, compute_fallback_pcs,
    is_self_contained_span, rewrite_with_pc_map, slot_dead_from_pcs,
};
use super::opt_slots::{instr_reads_slot, instr_writes_slot};

pub(super) use super::opt_adt_fuse_clean::fold_bool_branches;

const MAX_ROUNDS: usize = 4;
const MAX_PREFIX_ITEMS: usize = 8;
const MAX_PREFIX_INSTRS: usize = 12;

pub(super) fn optimize_adt_fuse(prepared: &mut Prepared, session_mode: bool) {
    let mut touched = BTreeSet::new();
    for _ in 0..MAX_ROUNDS {
        let mut changed = false;
        if !session_mode && splice_std_option_calls(prepared, &mut touched) {
            changed = true;
        }
        for func in &mut prepared.functions {
            if fold_filter_dup_match(func) {
                changed = true;
            }
        }
        if inline_known_callbacks(prepared, &touched, session_mode) {
            changed = true;
        }
        for idx in 0..prepared.functions.len() {
            if elide_dead_closures(prepared, idx, session_mode) {
                changed = true;
            }
        }
        for func in &mut prepared.functions {
            if fold_known_construct_match(&prepared.tags, func) {
                changed = true;
            }
            if collapse_dead_drop_reuse(func) {
                changed = true;
            }
            if promote_project_drop_to_owned(func) {
                changed = true;
            }
            if cancel_dead_literal_drops(func) {
                changed = true;
            }
        }
        for idx in 0..prepared.functions.len() {
            if elide_dead_closures(prepared, idx, session_mode) {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

fn instr_has_pc_target(ins: &Instr) -> bool {
    let mut has = false;
    ins.for_each_pc_target(|_| has = true);
    has
}

#[derive(Clone, Copy)]
pub(super) enum PrefixItem {
    Single(usize),
    CallSpan(usize, usize),
}

pub(super) struct MatchedArm {
    pub(super) prefix: Vec<PrefixItem>,
    pub(super) drops: Vec<usize>,
    pub(super) field0_dst: Option<usize>,
    pub(super) body_pc: usize,
    pub(super) extra_dead: Vec<usize>,
}

fn scan_field0_or_drop_prefix(
    instrs: &[Instr],
    mut pc: usize,
    obj: usize,
    skip_m: Option<usize>,
) -> Option<(Option<usize>, Vec<usize>, usize)> {
    let mut drops = Vec::new();
    while let Some(ins) = instrs.get(pc) {
        match *ins {
            Instr::Drop { src } if Some(src) == skip_m => pc += 1,
            Instr::Drop { src } if src == obj => return Some((None, drops, pc + 1)),
            Instr::Drop { src } => {
                drops.push(src);
                pc += 1;
            }
            Instr::ProjectOwned {
                dst,
                object,
                field: 0,
            } if object == obj && !drops.contains(&dst) => {
                return Some((Some(dst), drops, pc + 1));
            }
            _ => return None,
        }
    }
    None
}

fn collect_prefix_to_match(
    instrs: &[Instr],
    start_pc: usize,
    obj: usize,
    jump_targets: &BTreeSet<usize>,
    target_counts: &[usize],
    fallback_pcs: &[bool],
) -> Option<(Vec<PrefixItem>, usize)> {
    let mut prefix = Vec::new();
    let mut total_instrs = 0usize;
    let mut pc = start_pc;
    let mut just_exited_span = false;
    while pc < instrs.len() && prefix.len() <= MAX_PREFIX_ITEMS {
        if fallback_pcs[pc] || (pc > start_pc && !just_exited_span && jump_targets.contains(&pc)) {
            return None;
        }
        just_exited_span = false;
        match &instrs[pc] {
            Instr::Match { object, .. } | Instr::MatchBranch { object, .. } if *object == obj => {
                return Some((prefix, pc));
            }
            Instr::CallDirect(op)
                if op.hit_pc > pc
                    && op.hit_pc <= instrs.len()
                    && total_instrs + (op.hit_pc - pc) <= MAX_PREFIX_INSTRS
                    && is_self_contained_span(instrs, pc, op.hit_pc, target_counts)
                    && !instrs[pc + 1..op.hit_pc].iter().any(instr_has_pc_target)
                    && !instrs[pc..op.hit_pc]
                        .iter()
                        .any(|i| instr_reads_slot(i, obj) || instr_writes_slot(i, obj)) =>
            {
                prefix.push(PrefixItem::CallSpan(pc, op.hit_pc));
                total_instrs += op.hit_pc - pc;
                pc = op.hit_pc;
                just_exited_span = true;
            }
            ins if total_instrs < MAX_PREFIX_INSTRS
                && !ins.meta().control.ends_block()
                && !instr_has_pc_target(ins)
                && !is_frame_scoped_instr(ins)
                && !instr_reads_slot(ins, obj)
                && !instr_writes_slot(ins, obj) =>
            {
                prefix.push(PrefixItem::Single(pc));
                total_instrs += 1;
                pc += 1;
            }
            _ => return None,
        }
    }
    None
}

fn tag_matches_con(tag_name: &str, con: &Constructor) -> bool {
    tag_name
        .strip_prefix(con.module.as_str())
        .and_then(|s| s.strip_prefix('.'))
        .and_then(|s| s.strip_prefix(con.ty.as_str()))
        .and_then(|s| s.strip_prefix('.'))
        == Some(con.name.as_str())
}

#[expect(
    clippy::too_many_arguments,
    reason = "flat constructor-consumer matcher without allocations"
)]
#[expect(
    clippy::too_many_lines,
    reason = "walks tagged Match and MatchBranch chains for arity 0 and 1 constructors"
)]
pub(super) fn resolve_constructor_consumer(
    instrs: &[Instr],
    join_pc: usize,
    obj: usize,
    tag_name: &str,
    arity: usize,
    jump_targets: &BTreeSet<usize>,
    target_counts: &[usize],
    fallback_pcs: &[bool],
) -> Option<MatchedArm> {
    if arity > 1 {
        return None;
    }
    let (prefix, mut pc) = collect_prefix_to_match(
        instrs,
        join_pc,
        obj,
        jump_targets,
        target_counts,
        fallback_pcs,
    )?;
    let mut drops = Vec::new();
    let mut extra_dead = Vec::new();
    let mut last_m: Option<usize> = None;
    let mut after_mismatch = false;

    for _ in 0..8 {
        if pc >= instrs.len() || fallback_pcs[pc] {
            return None;
        }
        match &instrs[pc] {
            Instr::Drop { src } if Some(*src) == last_m => pc += 1,
            Instr::Drop { src } if *src == obj && after_mismatch => {
                return Some(MatchedArm {
                    prefix,
                    drops,
                    field0_dst: None,
                    body_pc: pc + 1,
                    extra_dead,
                });
            }
            Instr::Drop { src } if *src != obj => {
                drops.push(*src);
                pc += 1;
            }
            Instr::Match {
                dst: m,
                object,
                pattern,
            } if *object == obj && pc + 2 < instrs.len() => {
                if jump_targets.contains(&(pc + 1)) || jump_targets.contains(&(pc + 2)) {
                    return None;
                }
                let Instr::Project {
                    dst: flag,
                    object: m2,
                    field: 0,
                } = instrs[pc + 1]
                else {
                    return None;
                };
                let Instr::Branch {
                    condition: f2,
                    then_pc,
                    else_pc,
                } = instrs[pc + 2]
                else {
                    return None;
                };
                if m2 != *m || f2 != flag {
                    return None;
                }
                extra_dead.push(*m);
                extra_dead.push(flag);
                let Pat::Con(con, subs) = pattern.as_ref() else {
                    return None;
                };
                if !matches!(con.rep, Rep::Tagged) {
                    return None;
                }
                if tag_matches_con(tag_name, con) && subs.len() == arity {
                    match subs.as_slice() {
                        [Pat::Bind(_)] => {
                            let (v_dst, mut more, body_pc) =
                                scan_some_bind_prefix(instrs, then_pc, obj, *m)?;
                            drops.append(&mut more);
                            return Some(MatchedArm {
                                prefix,
                                drops,
                                field0_dst: Some(v_dst),
                                body_pc,
                                extra_dead,
                            });
                        }
                        [] | [Pat::Wild] => {
                            let (mut more, body_pc) =
                                scan_drop_opt_prefix(instrs, then_pc, obj, Some(*m))?;
                            drops.append(&mut more);
                            return Some(MatchedArm {
                                prefix,
                                drops,
                                field0_dst: None,
                                body_pc,
                                extra_dead,
                            });
                        }
                        _ => return None,
                    }
                }
                last_m = Some(*m);
                after_mismatch = true;
                pc = else_pc;
            }
            Instr::MatchBranch {
                object,
                pattern,
                then_pc,
                else_pc,
            } if *object == obj => match pattern.as_ref() {
                Pat::Con(con, subs) if matches!(con.rep, Rep::Tagged) => {
                    if tag_matches_con(tag_name, con) && subs.len() == arity {
                        match subs.as_slice() {
                            [] => {
                                let (mut more, body_pc) =
                                    scan_drop_opt_prefix(instrs, *then_pc, obj, last_m)?;
                                drops.append(&mut more);
                                return Some(MatchedArm {
                                    prefix,
                                    drops,
                                    field0_dst: None,
                                    body_pc,
                                    extra_dead,
                                });
                            }
                            [Pat::Wild] => {
                                let (v_dst, mut more, body_pc) =
                                    scan_field0_or_drop_prefix(instrs, *then_pc, obj, last_m)?;
                                drops.append(&mut more);
                                return Some(MatchedArm {
                                    prefix,
                                    drops,
                                    field0_dst: v_dst,
                                    body_pc,
                                    extra_dead,
                                });
                            }
                            _ => return None,
                        }
                    }
                    after_mismatch = true;
                    pc = *else_pc;
                }
                Pat::Wild => {
                    let (mut more, body_pc) = scan_drop_opt_prefix(instrs, *then_pc, obj, last_m)?;
                    drops.append(&mut more);
                    return Some(MatchedArm {
                        prefix,
                        drops,
                        field0_dst: None,
                        body_pc,
                        extra_dead,
                    });
                }
                _ => return None,
            },
            _ => return None,
        }
    }
    None
}

fn prefix_writes_slot(instrs: &[Instr], prefix: &[PrefixItem], slot: usize) -> bool {
    prefix.iter().any(|&item| match item {
        PrefixItem::Single(p) => instr_writes_slot(&instrs[p], slot),
        PrefixItem::CallSpan(s, e) => instrs[s..e].iter().any(|i| instr_writes_slot(i, slot)),
    })
}

pub(super) fn emit_prefix(
    instrs: &[Instr],
    spans: &[Option<MemorySpan>],
    prefix: &[PrefixItem],
    chunk: &mut Vec<(Instr, Option<MemorySpan>)>,
    span_fixes: &mut Vec<(usize, usize)>,
) {
    for &item in prefix {
        match item {
            PrefixItem::Single(p) => chunk.push((instrs[p].clone(), spans[p])),
            PrefixItem::CallSpan(s, e) => {
                let rel_start = chunk.len();
                for p in s..e {
                    chunk.push((instrs[p].clone(), spans[p]));
                }
                span_fixes.push((rel_start, chunk.len()));
            }
        }
    }
}

pub(super) fn patch_cloned_call_spans(
    new_instrs: &mut [Instr],
    starts: &[usize],
    all_fixes: &[(usize, Vec<(usize, usize)>)],
) {
    for (orig_pc, fixes) in all_fixes {
        let base = starts[*orig_pc];
        for &(rel_start, rel_end) in fixes {
            if let Instr::CallDirect(op) = &mut new_instrs[base + rel_start] {
                op.hit_pc = base + rel_end;
            }
        }
    }
}

/// Folds `Construct` / `Reuse` followed (directly or via `Move`/`Jump` and
/// optional pipe prefix) by a tagged constructor match into a direct jump to
/// the matching arm body.
#[expect(
    clippy::too_many_lines,
    reason = "single-pass known-constructor consumer folder"
)]
fn fold_known_construct_match(tags: &[String], func: &mut CompiledFunction) -> bool {
    let old_len = func.instructions.len();
    if old_len < 2 {
        return false;
    }
    let instrs = &func.instructions;
    let jump_targets = collect_jump_targets(instrs);
    let target_counts = collect_target_counts(instrs);
    let fallback_pcs = compute_fallback_pcs(instrs);

    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = instrs
        .iter()
        .zip(&func.spans)
        .map(|(ins, &sp)| vec![(ins.clone(), sp)])
        .collect();
    let mut all_span_fixes: Vec<(usize, Vec<(usize, usize)>)> = Vec::new();
    let mut changed = false;

    for c_pc in 0..old_len {
        if fallback_pcs[c_pc] {
            continue;
        }
        let (c_dst, reuse_tok, tag, fields) = match &instrs[c_pc] {
            Instr::Construct {
                dst,
                tag,
                fields,
                dicts,
                rep: ValueRep::Cell,
                ..
            } if dicts.is_empty() && fields.len() <= 1 => (*dst, None, *tag, fields.as_slice()),
            Instr::Reuse {
                dst,
                object,
                tag,
                fields,
                dicts,
                ..
            } if dicts.is_empty() && fields.len() <= 1 => {
                (*dst, Some(*object), *tag, fields.as_slice())
            }
            _ => continue,
        };
        let Some(tag_name) = tags.get(tag) else {
            continue;
        };

        let mut end_pc = c_pc;
        let mut obj = c_dst;
        if end_pc + 1 < old_len
            && !jump_targets.contains(&(end_pc + 1))
            && !fallback_pcs[end_pc + 1]
            && let Instr::Move { dst, src } = instrs[end_pc + 1]
            && src == c_dst
        {
            obj = dst;
            end_pc += 1;
        }
        let join_pc = if end_pc + 1 < old_len
            && !jump_targets.contains(&(end_pc + 1))
            && !fallback_pcs[end_pc + 1]
            && let Instr::Jump { target } = instrs[end_pc + 1]
        {
            end_pc += 1;
            target
        } else {
            end_pc + 1
        };
        if join_pc >= old_len {
            continue;
        }

        let Some(arm) = resolve_constructor_consumer(
            instrs,
            join_pc,
            obj,
            tag_name,
            fields.len(),
            &jump_targets,
            &target_counts,
            &fallback_pcs,
        ) else {
            continue;
        };

        if fields
            .iter()
            .any(|&f| prefix_writes_slot(instrs, &arm.prefix, f) || arm.drops.contains(&f))
            || reuse_tok.is_some_and(|t| prefix_writes_slot(instrs, &arm.prefix, t))
        {
            continue;
        }

        let mut dead_check = vec![obj];
        if c_dst != obj {
            dead_check.push(c_dst);
        }
        dead_check.extend(arm.extra_dead.iter().copied());
        let slots_ok = dead_check.iter().all(|&s| {
            arm.field0_dst == Some(s)
                || (!fields.contains(&s)
                    && reuse_tok != Some(s)
                    && !arm.drops.contains(&s)
                    && slot_dead_from_pcs(instrs, c_pc, &[arm.body_pc], s))
        });
        if !slots_ok {
            continue;
        }

        let sp = func.spans[c_pc];
        let mut chunk = Vec::new();
        let mut span_fixes = Vec::new();
        if let Some(tok) = reuse_tok {
            chunk.push((Instr::Drop { src: tok }, sp));
        }
        emit_prefix(
            instrs,
            &func.spans,
            &arm.prefix,
            &mut chunk,
            &mut span_fixes,
        );
        for &d in &arm.drops {
            chunk.push((Instr::Drop { src: d }, sp));
        }
        if let Some(&f0) = fields.first() {
            if let Some(v_dst) = arm.field0_dst {
                if v_dst != f0 {
                    chunk.push((
                        Instr::Move {
                            dst: v_dst,
                            src: f0,
                        },
                        sp,
                    ));
                }
            } else {
                chunk.push((Instr::Drop { src: f0 }, sp));
            }
        }
        chunk.push((
            Instr::Jump {
                target: arm.body_pc,
            },
            None,
        ));

        repls[c_pc] = chunk;
        for slot in &mut repls[c_pc + 1..=end_pc] {
            slot.clear();
        }
        if !span_fixes.is_empty() {
            all_span_fixes.push((c_pc, span_fixes));
        }
        changed = true;
    }

    if !changed {
        return false;
    }
    let mut starts = Vec::with_capacity(old_len);
    let mut cur = 0usize;
    for ch in &repls {
        starts.push(cur);
        cur += ch.len();
    }
    let (mut new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    patch_cloned_call_spans(&mut new_instrs, &starts, &all_span_fixes);
    thread_jumps(&mut new_instrs);
    func.instructions = new_instrs;
    func.spans = new_spans;
    compact_reachable(func);
    true
}
