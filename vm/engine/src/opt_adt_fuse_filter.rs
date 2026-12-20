//! `Option.filter` keep-path normalization for `#2115` (`opt_adt_fuse`).
//!
//! Standard `Option.filter p value` returns the original `value` when `p x`
//! holds (duping `value` before matching `Some x`). When its result flows
//! directly into an immediate `Option` consumer, unpacking `value` into a
//! payload slot upfront removes the `Dup` on the `Option` wrapper and lets
//! `opt_list_get` and upstream `Option.map` fuse straight through `filter`.

use std::collections::BTreeSet;

use flick_core::ir::Pat;
use flick_core::ir::memory::MemorySpan;

use super::opcode::{CompiledFunction, Instr};
use super::opt_adt_fuse::{emit_prefix, patch_cloned_call_spans, resolve_constructor_consumer};
use super::opt_join_calls::thread_jumps;
use super::opt_list_get::{is_some_bind, is_some_wild};
use super::opt_pc::{
    collect_jump_targets, collect_target_counts, compact_reachable, compute_fallback_pcs,
    rewrite_with_pc_map, slot_dead_from_pcs,
};

struct FilterHeader {
    match_end_pc: usize,
    wild_some_pat: Box<Pat>,
    t: usize,
    e: usize,
    m_slot: Option<usize>,
    flag_slot: Option<usize>,
}

fn match_filter_header(
    instrs: &[Instr],
    dup_pc: usize,
    copy: usize,
    jump_targets: &BTreeSet<usize>,
    fallback_pcs: &[bool],
) -> Option<FilterHeader> {
    let old_len = instrs.len();
    let p = dup_pc + 1;
    if p >= old_len || fallback_pcs[p] || jump_targets.contains(&p) {
        return None;
    }
    match &instrs[p] {
        Instr::MatchBranch {
            object,
            pattern,
            then_pc,
            else_pc,
        } if *object == copy && is_some_wild(pattern) => Some(FilterHeader {
            match_end_pc: p,
            wild_some_pat: pattern.clone(),
            t: *then_pc,
            e: *else_pc,
            m_slot: None,
            flag_slot: None,
        }),
        Instr::Match {
            dst: m,
            object,
            pattern,
        } if *object == copy && is_some_bind(pattern) && p + 2 < old_len => {
            if fallback_pcs[p + 1]
                || fallback_pcs[p + 2]
                || jump_targets.contains(&(p + 1))
                || jump_targets.contains(&(p + 2))
            {
                return None;
            }
            let Instr::Project {
                dst: flag,
                object: m2,
                field: 0,
            } = instrs[p + 1]
            else {
                return None;
            };
            let Instr::Branch {
                condition: f2,
                then_pc,
                else_pc,
            } = instrs[p + 2]
            else {
                return None;
            };
            if m2 != *m || f2 != flag {
                return None;
            }
            let Pat::Con(con, _) = pattern.as_ref() else {
                return None;
            };
            Some(FilterHeader {
                match_end_pc: p + 2,
                wild_some_pat: Box::new(Pat::Con(con.clone(), vec![Pat::Wild])),
                t: then_pc,
                e: else_pc,
                m_slot: Some(*m),
                flag_slot: Some(flag),
            })
        }
        _ => None,
    }
}

/// Scans `e` (`None` branch of `Option.filter`) for drops of `m_slot` (optional),
/// `pred`, and `orig` followed by `MatchBranch(copy, Wild)`. Returns the last PC
/// covered (`MatchBranch`) on match.
fn match_filter_else_branch(
    instrs: &[Instr],
    e: usize,
    pred: usize,
    orig: usize,
    copy: usize,
    m_slot: Option<usize>,
) -> Option<usize> {
    let mut pc = e;
    let mut saw_pred = false;
    let mut saw_orig = false;
    while pc < instrs.len() && pc <= e + 4 {
        match &instrs[pc] {
            Instr::Drop { src } if Some(*src) == m_slot => pc += 1,
            Instr::Drop { src } if *src == pred && !saw_pred => {
                saw_pred = true;
                pc += 1;
            }
            Instr::Drop { src } if *src == orig && !saw_orig => {
                saw_orig = true;
                pc += 1;
            }
            Instr::MatchBranch {
                object, pattern, ..
            } if saw_pred
                && saw_orig
                && *object == copy
                && matches!(pattern.as_ref(), Pat::Wild) =>
            {
                return Some(pc);
            }
            _ => return None,
        }
    }
    None
}

#[expect(
    clippy::too_many_lines,
    reason = "matches spliced Option.filter keep/drop/none arms against immediate consumer"
)]
pub(super) fn fold_filter_dup_match(func: &mut CompiledFunction) -> bool {
    let old_len = func.instructions.len();
    if old_len < 12 {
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
    let mut next_slot = func.slots;
    let mut changed = false;

    for dup_pc in 0..old_len.saturating_sub(2) {
        if fallback_pcs[dup_pc] {
            continue;
        }
        let Instr::Dup {
            src: orig,
            dst: copy,
        } = instrs[dup_pc]
        else {
            continue;
        };
        if orig == copy {
            continue;
        }
        let Some(hdr) = match_filter_header(instrs, dup_pc, copy, &jump_targets, &fallback_pcs)
        else {
            continue;
        };
        let (t, e) = (hdr.t, hdr.e);
        if t + 2 >= old_len || e + 2 >= old_len || target_counts[t] != 1 || target_counts[e] != 1 {
            continue;
        }
        let x = match (hdr.m_slot, instrs[t].clone()) {
            (
                None,
                Instr::Project {
                    dst,
                    object,
                    field: 0,
                },
            ) if object == copy => dst,
            (
                Some(m),
                Instr::ProjectOwned {
                    dst,
                    object,
                    field: 1,
                },
            ) if object == m => dst,
            _ => continue,
        };
        let Instr::Apply {
            dst: ok,
            function: pred,
            argument: arg,
        } = instrs[t + 1]
        else {
            continue;
        };
        let Instr::Branch {
            condition,
            then_pc: keep_pc,
            else_pc: drop_pc,
        } = instrs[t + 2]
        else {
            continue;
        };
        if arg != x || condition != ok || x == orig || x == copy || pred == orig {
            continue;
        }
        if keep_pc + 2 >= old_len
            || drop_pc + 1 >= old_len
            || target_counts[keep_pc] != 1
            || target_counts[drop_pc] != 1
        {
            continue;
        }
        let (
            Instr::Drop { src: kd },
            Instr::Move {
                dst: out,
                src: km_src,
            },
            Instr::Jump { target: join_pc },
        ) = (&instrs[keep_pc], &instrs[keep_pc + 1], &instrs[keep_pc + 2])
        else {
            continue;
        };
        if *kd != copy || *km_src != orig {
            continue;
        }
        let (out, join_pc) = (*out, *join_pc);
        if join_pc >= old_len {
            continue;
        }
        let (
            Instr::Drop { src: dd },
            Instr::MatchBranch {
                object: dm,
                pattern: dp,
                ..
            },
        ) = (&instrs[drop_pc], &instrs[drop_pc + 1])
        else {
            continue;
        };
        if *dd != orig || *dm != copy || !matches!(dp.as_ref(), Pat::Wild) {
            continue;
        }
        let Some(e_end) = match_filter_else_branch(instrs, e, pred, orig, copy, hdr.m_slot) else {
            continue;
        };

        let Some(some_arm) = resolve_constructor_consumer(
            instrs,
            join_pc,
            out,
            "Prelude.Option.Some",
            1,
            &jump_targets,
            &target_counts,
            &fallback_pcs,
        ) else {
            continue;
        };
        let Some(none_arm) = resolve_constructor_consumer(
            instrs,
            join_pc,
            out,
            "Prelude.Option.None",
            0,
            &jump_targets,
            &target_counts,
            &fallback_pcs,
        ) else {
            continue;
        };

        let dead_ok = [Some(out), Some(copy), hdr.m_slot, hdr.flag_slot]
            .into_iter()
            .flatten()
            .chain(some_arm.extra_dead.iter().copied())
            .chain(none_arm.extra_dead.iter().copied())
            .all(|s| {
                some_arm.field0_dst == Some(s)
                    || (s != orig
                        && s != pred
                        && !some_arm.drops.contains(&s)
                        && !none_arm.drops.contains(&s)
                        && slot_dead_from_pcs(
                            instrs,
                            dup_pc,
                            &[some_arm.body_pc, none_arm.body_pc],
                            s,
                        ))
            })
            && slot_dead_from_pcs(instrs, dup_pc, &[some_arm.body_pc, none_arm.body_pc], orig);
        if !dead_ok {
            continue;
        }

        let payload = next_slot;
        next_slot += 1;
        let sp = func.spans[dup_pc];

        repls[dup_pc].clear();
        repls[dup_pc + 1] = vec![(
            Instr::MatchBranch {
                object: orig,
                pattern: hdr.wild_some_pat,
                then_pc: t,
                else_pc: e,
            },
            func.spans[dup_pc + 1],
        )];
        for slot in &mut repls[dup_pc + 2..=hdr.match_end_pc] {
            slot.clear();
        }
        repls[t] = vec![
            (
                Instr::ProjectOwned {
                    dst: payload,
                    object: orig,
                    field: 0,
                },
                func.spans[t],
            ),
            (
                Instr::Dup {
                    src: payload,
                    dst: x,
                },
                func.spans[t],
            ),
        ];

        let mut keep_chunk = Vec::new();
        let mut keep_fixes = Vec::new();
        emit_prefix(
            instrs,
            &func.spans,
            &some_arm.prefix,
            &mut keep_chunk,
            &mut keep_fixes,
        );
        for &d in &some_arm.drops {
            keep_chunk.push((Instr::Drop { src: d }, sp));
        }
        if let Some(v_dst) = some_arm.field0_dst {
            keep_chunk.push((
                Instr::Move {
                    dst: v_dst,
                    src: payload,
                },
                sp,
            ));
        } else {
            keep_chunk.push((Instr::Drop { src: payload }, sp));
        }
        keep_chunk.push((
            Instr::Jump {
                target: some_arm.body_pc,
            },
            None,
        ));
        repls[keep_pc] = keep_chunk;
        repls[keep_pc + 1].clear();
        repls[keep_pc + 2].clear();
        if !keep_fixes.is_empty() {
            all_span_fixes.push((keep_pc, keep_fixes));
        }

        let mut drop_chunk = vec![(Instr::Drop { src: payload }, sp)];
        let mut drop_fixes = Vec::new();
        emit_prefix(
            instrs,
            &func.spans,
            &none_arm.prefix,
            &mut drop_chunk,
            &mut drop_fixes,
        );
        for &d in &none_arm.drops {
            drop_chunk.push((Instr::Drop { src: d }, sp));
        }
        drop_chunk.push((
            Instr::Jump {
                target: none_arm.body_pc,
            },
            None,
        ));
        repls[drop_pc] = drop_chunk;
        repls[drop_pc + 1].clear();
        if !drop_fixes.is_empty() {
            all_span_fixes.push((drop_pc, drop_fixes));
        }

        let mut else_chunk = vec![
            (Instr::Drop { src: pred }, sp),
            (Instr::Drop { src: orig }, sp),
        ];
        let mut else_fixes = Vec::new();
        emit_prefix(
            instrs,
            &func.spans,
            &none_arm.prefix,
            &mut else_chunk,
            &mut else_fixes,
        );
        for &d in &none_arm.drops {
            else_chunk.push((Instr::Drop { src: d }, sp));
        }
        else_chunk.push((
            Instr::Jump {
                target: none_arm.body_pc,
            },
            None,
        ));
        repls[e] = else_chunk;
        for slot in &mut repls[e + 1..=e_end] {
            slot.clear();
        }
        if !else_fixes.is_empty() {
            all_span_fixes.push((e, else_fixes));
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
    func.slots = next_slot;
    func.instructions = new_instrs;
    func.spans = new_spans;
    compact_reachable(func);
    true
}
