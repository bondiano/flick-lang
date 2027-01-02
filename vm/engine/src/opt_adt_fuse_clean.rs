//! Dead `DropReuse`, dead closure, literal-drop, and constant `Bool` branch
//! cleanup helpers for `#2115` (`opt_adt_fuse`).

use std::collections::BTreeSet;

use flick_core::ir::memory::MemorySpan;
use flick_core::ir::{Pat, Rep};

use super::opcode::{CompiledFunction, Immediate, Instr, Prepared};
use super::opt_adt_fuse::resolve_constructor_consumer;
use super::opt_join_calls::{has_distinct_elements, thread_jumps};
use super::opt_pc::{
    collect_jump_targets, compact_reachable, compute_fallback_pcs, rewrite_with_pc_map,
    slot_dead_from_pcs,
};
use super::opt_scalar_pass::match_static_global_closure;
use super::opt_slots::{instr_reads_slot, instr_writes_slot};

fn count_slot_writes(func: &CompiledFunction) -> Vec<usize> {
    let mut writes = vec![0usize; func.slots];
    for &p in &func.params {
        if p < func.slots {
            writes[p] += 1;
        }
    }
    for ins in &func.instructions {
        for (s, w) in writes.iter_mut().enumerate() {
            if instr_writes_slot(ins, s) {
                *w += 1;
            }
        }
    }
    writes
}

/// Replaces `DropReuse { dst: tok, object }` whose only reads are `Drop { src: tok }`
/// with `Drop { src: object }` and deletes the dead token drops.
pub(super) fn collapse_dead_drop_reuse(func: &mut CompiledFunction) -> bool {
    let instrs = &func.instructions;
    let fallback_pcs = compute_fallback_pcs(instrs);
    let writes = count_slot_writes(func);

    let mut collapse = BTreeSet::new();
    for (pc, ins) in instrs.iter().enumerate() {
        if fallback_pcs[pc] {
            continue;
        }
        if let Instr::DropReuse { dst: tok, .. } = *ins
            && tok < func.slots
            && writes[tok] == 1
        {
            let only_drops = instrs.iter().enumerate().all(|(i, other)| {
                !instr_reads_slot(other, tok)
                    || (!fallback_pcs[i] && matches!(other, Instr::Drop { src } if *src == tok))
            });
            if only_drops {
                collapse.insert(tok);
            }
        }
    }
    if collapse.is_empty() {
        return false;
    }

    let repls = instrs
        .iter()
        .zip(&func.spans)
        .map(|(ins, &sp)| match *ins {
            Instr::DropReuse { dst, object } if collapse.contains(&dst) => {
                vec![(Instr::Drop { src: object }, sp)]
            }
            Instr::Drop { src } if collapse.contains(&src) => Vec::new(),
            _ => vec![(ins.clone(), sp)],
        })
        .collect();
    let (new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    func.instructions = new_instrs;
    func.spans = new_spans;
    true
}

/// Eliminates dead single-def `Closure` / static `Global` allocations once
/// their `Apply` sites have been inlined, forwarding captures directly when
/// the closure is only projected and dropped.
#[expect(
    clippy::too_many_lines,
    reason = "handles both captureless and capturing single-def dead closures"
)]
pub(super) fn elide_dead_closures(
    prepared: &mut Prepared,
    func_idx: usize,
    session_mode: bool,
) -> bool {
    let func = &prepared.functions[func_idx];
    let instrs = &func.instructions;
    let fallback_pcs = compute_fallback_pcs(instrs);
    let writes = count_slot_writes(func);

    let mut dead_slots: Vec<(usize, Vec<usize>)> = Vec::new();
    for (pc, ins) in instrs.iter().enumerate() {
        if fallback_pcs[pc] {
            continue;
        }
        let (f, caps) = match ins {
            Instr::Closure { dst, captures, .. } if *dst < func.slots => {
                (*dst, captures.as_slice())
            }
            Instr::Global { dst, global }
                if !session_mode
                    && *dst < func.slots
                    && match_static_global_closure(prepared, *global).is_some() =>
            {
                (*dst, &[][..])
            }
            _ => continue,
        };
        if dead_slots.iter().any(|(d, _)| *d == f) || func.params.contains(&f) {
            continue;
        }
        if caps.is_empty() {
            let all_writes_pure_empty = instrs.iter().enumerate().all(|(i, other)| {
                !instr_writes_slot(other, f)
                    || (!fallback_pcs[i]
                        && (matches!(other, Instr::Closure { dst, captures, .. } if *dst == f && captures.is_empty())
                            || matches!(other, Instr::Global { dst, global } if !session_mode && *dst == f && match_static_global_closure(prepared, *global).is_some())))
            });
            let only_drops = all_writes_pure_empty
                && instrs.iter().enumerate().all(|(i, other)| {
                    !instr_reads_slot(other, f)
                        || (!fallback_pcs[i] && matches!(other, Instr::Drop { src } if *src == f))
                });
            if only_drops {
                dead_slots.push((f, Vec::new()));
            }
        } else if writes[f] == 1
            && has_distinct_elements(caps)
            && !caps.contains(&f)
            && caps.iter().all(|&c| {
                c < func.slots
                    && writes[c] <= 1
                    && pc + 1 < instrs.len()
                    && slot_dead_from_pcs(instrs, pc, &[pc + 1], c)
            })
        {
            let only_unpack_or_drop = instrs.iter().enumerate().all(|(i, other)| {
                if !instr_reads_slot(other, f) {
                    return true;
                }
                if fallback_pcs[i] {
                    return false;
                }
                match *other {
                    Instr::Drop { src } => src == f,
                    Instr::Project { dst, object, field }
                    | Instr::ProjectOwned { dst, object, field } => {
                        object == f && field < caps.len() && dst != f && !caps.contains(&dst)
                    }
                    _ => false,
                }
            });
            if only_unpack_or_drop {
                dead_slots.push((f, caps.to_vec()));
            }
        }
    }
    if dead_slots.is_empty() {
        return false;
    }

    let lookup = |slot: usize| dead_slots.iter().find(|(f, _)| *f == slot).map(|(_, c)| c);
    let repls = instrs
        .iter()
        .zip(&func.spans)
        .map(|(ins, &sp)| match *ins {
            Instr::Closure { dst, .. } | Instr::Global { dst, .. } if lookup(dst).is_some() => {
                Vec::new()
            }
            Instr::Drop { src } => {
                if let Some(caps) = lookup(src) {
                    caps.iter().map(|&c| (Instr::Drop { src: c }, sp)).collect()
                } else {
                    vec![(ins.clone(), sp)]
                }
            }
            Instr::Project { dst, object, field } => {
                if let Some(caps) = lookup(object) {
                    vec![(
                        Instr::Dup {
                            src: caps[field],
                            dst,
                        },
                        sp,
                    )]
                } else {
                    vec![(ins.clone(), sp)]
                }
            }
            Instr::ProjectOwned { dst, object, field } => {
                if let Some(caps) = lookup(object) {
                    let mut out = vec![(
                        Instr::Move {
                            dst,
                            src: caps[field],
                        },
                        sp,
                    )];
                    for (j, &c) in caps.iter().enumerate() {
                        if j != field {
                            out.push((Instr::Drop { src: c }, sp));
                        }
                    }
                    out
                } else {
                    vec![(ins.clone(), sp)]
                }
            }
            _ => vec![(ins.clone(), sp)],
        })
        .collect();
    let (new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    let func_mut = &mut prepared.functions[func_idx];
    func_mut.instructions = new_instrs;
    func_mut.spans = new_spans;
    true
}

/// Promotes adjacent `Project { dst, object, field }; Drop { src: object }`
/// pairs (produced when folding `Reuse` over a `Match` tuple on `Result.map`'s
/// `Err` arm) into `ProjectOwned { dst, object, field }` so subsequent rounds
/// can fold known-constructor matches and avoid dup+drop on owned heap payloads.
pub(super) fn promote_project_drop_to_owned(func: &mut CompiledFunction) -> bool {
    let instrs = &func.instructions;
    let len = instrs.len();
    if len < 2 {
        return false;
    }
    let jump_targets = collect_jump_targets(instrs);
    let fallback_pcs = compute_fallback_pcs(instrs);
    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = instrs
        .iter()
        .zip(&func.spans)
        .map(|(ins, &sp)| vec![(ins.clone(), sp)])
        .collect();
    let mut changed = false;
    for pc in 0..len - 1 {
        if fallback_pcs[pc] || fallback_pcs[pc + 1] || jump_targets.contains(&(pc + 1)) {
            continue;
        }
        if let (Instr::Project { dst, object, field }, Instr::Drop { src }) =
            (&instrs[pc], &instrs[pc + 1])
            && object == src
            && dst != object
            && (pc + 2 >= len || slot_dead_from_pcs(instrs, pc, &[pc + 2], *object))
        {
            repls[pc] = vec![(
                Instr::ProjectOwned {
                    dst: *dst,
                    object: *object,
                    field: *field,
                },
                func.spans[pc],
            )];
            repls[pc + 1].clear();
            changed = true;
        }
    }
    if !changed {
        return false;
    }
    let (new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    func.instructions = new_instrs;
    func.spans = new_spans;
    true
}

/// Cancels adjacent `Literal { dst } ; Drop { src: dst }` pairs left behind
/// when a pure constant default in a pipe lands on a `Some` arm.
pub(super) fn cancel_dead_literal_drops(func: &mut CompiledFunction) -> bool {
    let instrs = &func.instructions;
    let len = instrs.len();
    if len < 2 {
        return false;
    }
    let jump_targets = collect_jump_targets(instrs);
    let fallback_pcs = compute_fallback_pcs(instrs);
    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = instrs
        .iter()
        .zip(&func.spans)
        .map(|(ins, &sp)| vec![(ins.clone(), sp)])
        .collect();
    let mut changed = false;
    for pc in 0..len - 1 {
        if fallback_pcs[pc] || fallback_pcs[pc + 1] || jump_targets.contains(&(pc + 1)) {
            continue;
        }
        if let (Instr::Literal { dst, .. }, Instr::Drop { src }) = (&instrs[pc], &instrs[pc + 1])
            && dst == src
            && (pc + 2 >= len || slot_dead_from_pcs(instrs, pc, &[pc + 2], *dst))
        {
            repls[pc].clear();
            repls[pc + 1].clear();
            changed = true;
        }
    }
    if !changed {
        return false;
    }
    let (new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    func.instructions = new_instrs;
    func.spans = new_spans;
    true
}

/// Folds constant `Bool` materializations (`Option.is_some` / `Option.is_none`)
/// feeding directly into `[Not] -> Branch` into unconditional jumps so
/// `ListGetBranch` / `MatchBranch` branches straight into `if`/`else` arms.
pub(super) fn fold_bool_branches(prepared: &mut Prepared) {
    for func in &mut prepared.functions {
        fold_bool_branches_in_fn(func);
    }
}

fn fold_bool_branches_in_fn(func: &mut CompiledFunction) {
    let instrs = &func.instructions;
    let len = instrs.len();
    if len < 2 {
        return;
    }
    let jump_targets = collect_jump_targets(instrs);
    let fallback_pcs = compute_fallback_pcs(instrs);
    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = instrs
        .iter()
        .zip(&func.spans)
        .map(|(ins, &sp)| vec![(ins.clone(), sp)])
        .collect();
    let mut changed = false;

    for pc in 0..len {
        if fallback_pcs[pc] {
            continue;
        }
        let Instr::Literal {
            dst: b0,
            value: Immediate::Bool(mut val),
        } = instrs[pc]
        else {
            continue;
        };
        let mut end_pc = pc;
        let mut cur = b0;
        let mut dead = vec![b0];
        if end_pc + 1 < len
            && !jump_targets.contains(&(end_pc + 1))
            && !fallback_pcs[end_pc + 1]
            && let Instr::Move { dst, src } = instrs[end_pc + 1]
            && src == cur
        {
            cur = dst;
            dead.push(dst);
            end_pc += 1;
        }
        let mut q = if end_pc + 1 < len
            && !jump_targets.contains(&(end_pc + 1))
            && !fallback_pcs[end_pc + 1]
            && let Instr::Jump { target } = instrs[end_pc + 1]
        {
            end_pc += 1;
            target
        } else {
            end_pc + 1
        };
        let mut steps = 0usize;
        while q < len && steps < 4 && !fallback_pcs[q] {
            match instrs[q] {
                Instr::Not { dst, src } if src == cur => {
                    val = !val;
                    cur = dst;
                    dead.push(dst);
                    q += 1;
                    steps += 1;
                }
                Instr::Move { dst, src } if src == cur => {
                    cur = dst;
                    dead.push(dst);
                    q += 1;
                    steps += 1;
                }
                Instr::Branch {
                    condition,
                    then_pc,
                    else_pc,
                } if condition == cur => {
                    let chosen = if val { then_pc } else { else_pc };
                    if dead
                        .iter()
                        .all(|&s| slot_dead_from_pcs(instrs, pc, &[chosen], s))
                    {
                        repls[pc] = vec![(Instr::Jump { target: chosen }, None)];
                        for slot in &mut repls[pc + 1..=end_pc] {
                            slot.clear();
                        }
                        changed = true;
                    }
                    break;
                }
                _ => break,
            }
        }
    }
    if !changed {
        return;
    }
    let (mut new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    thread_jumps(&mut new_instrs);
    func.instructions = new_instrs;
    func.spans = new_spans;
    compact_reachable(func);
}

pub(super) fn scan_field0_or_drop_prefix(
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

/// A forwarded constructor still has its known tag at the next match.
/// Replace the private `Move`/`Jump` pair with its consumer's unpack and a jump
/// to the arm body. This keeps both direct and multi-register fusion viable.
pub(super) fn forwarded_unpack(
    instrs: &[Instr],
    pc: usize,
    jump_targets: &BTreeSet<usize>,
    target_counts: &[usize],
    fallback_pcs: &[bool],
) -> Option<(Instr, usize)> {
    let Instr::MatchBranch {
        object,
        pattern,
        then_pc,
        ..
    } = &instrs[pc]
    else {
        return None;
    };
    let [Instr::Move { dst, src }, Instr::Jump { target }] = instrs.get(pc + 1..=pc + 2)? else {
        return None;
    };
    let Pat::Con(con, fields) = pattern.as_ref() else {
        return None;
    };
    if *then_pc != pc + 1
        || target_counts[pc + 1] != 1
        || target_counts[pc + 2] != 0
        || *target <= pc + 2
        || fallback_pcs[pc..=pc + 2].contains(&true)
        || src != object
        || dst == src
        || con.dicts != 0
        || con.arity != 1
        || con.rep != Rep::Tagged
        || !matches!(fields.as_slice(), [Pat::Wild])
    {
        return None;
    }
    let tag = format!("{}.{}.{}", con.module, con.ty, con.name);
    let arm = resolve_constructor_consumer(
        instrs,
        *target,
        *dst,
        &tag,
        1,
        jump_targets,
        target_counts,
        fallback_pcs,
    )?;
    if !arm.prefix.is_empty()
        || !arm.drops.is_empty()
        || arm.body_pc <= *target
        || arm.body_pc >= instrs.len()
        || fallback_pcs[*target..=arm.body_pc].contains(&true)
    {
        return None;
    }
    for &slot in [src, dst].into_iter().chain(&arm.extra_dead) {
        if arm.field0_dst == Some(slot)
            || !slot_dead_from_pcs(instrs, instrs.len(), &[arm.body_pc], slot)
        {
            return None;
        }
    }
    let unpack = match arm.field0_dst {
        Some(dst) => Instr::ProjectOwned {
            dst,
            object: *src,
            field: 0,
        },
        None => Instr::Drop { src: *src },
    };
    Some((unpack, arm.body_pc))
}

#[cfg(test)]
mod tests;
