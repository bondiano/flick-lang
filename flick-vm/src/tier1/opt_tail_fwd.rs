//! Tail call/application forwarding and chained-closure shortcutting (`#981` Commit 3).

use std::collections::BTreeSet;
use std::mem;

use flick_core::ir::memory::MemorySpan;

use super::opcode::{Instr, MAX_TAIL_ARGS, Prepared};
use super::opt_pc::{collect_jump_targets, remap_instr_targets};
use super::opt_slots::{instr_reads_slot, instr_writes_slot};

pub(super) fn forward_tail_calls(prepared: &mut Prepared) {
    for func in &mut prepared.functions {
        let targets = collect_jump_targets(&func.instructions);
        let len = func.instructions.len();
        let mut pc = 0;
        while pc < len {
            let Some(call_dst) = tail_candidate_dst(&func.instructions[pc]) else {
                pc += 1;
                continue;
            };
            let mut drop_count = 0;
            while pc + 1 + drop_count < len {
                let d_pc = pc + 1 + drop_count;
                if targets.contains(&d_pc) {
                    break;
                }
                let Instr::Drop { src } = func.instructions[d_pc] else {
                    break;
                };
                if src == call_dst || instr_reads_slot(&func.instructions[pc], src) {
                    break;
                }
                drop_count += 1;
            }
            let ret_pc = pc + 1 + drop_count;
            if ret_pc < len
                && (drop_count == 0 || !targets.contains(&ret_pc))
                && matches!(func.instructions[ret_pc], Instr::Return { value } if value == call_dst)
            {
                promote_to_tail(&mut func.instructions[pc]);
                if drop_count > 0 {
                    func.instructions[pc..=pc + drop_count].rotate_left(1);
                    func.spans[pc..=pc + drop_count].rotate_left(1);
                }
                pc = ret_pc + 1;
            } else {
                pc += 1;
            }
        }
    }
}

fn tail_candidate_dst(instr: &Instr) -> Option<usize> {
    match instr {
        Instr::Call { dst, args, .. } | Instr::TailCall { dst, args, .. }
            if args.len() <= MAX_TAIL_ARGS =>
        {
            Some(*dst)
        }
        Instr::Apply { dst, .. } | Instr::TailApply { dst, .. } => Some(*dst),
        _ => None,
    }
}

fn promote_to_tail(instr: &mut Instr) {
    match instr {
        Instr::Call { dst, code, args } => {
            *instr = Instr::TailCall {
                dst: *dst,
                code: *code,
                args: mem::take(args),
            };
        }
        Instr::Apply {
            dst,
            function,
            argument,
        } => {
            *instr = Instr::TailApply {
                dst: *dst,
                function: *function,
                argument: *argument,
            };
        }
        _ => {}
    }
}

/// Shortcuts `[Closure { dst: m2, code, captures }, Jump { target: g2 }]` inside an
/// already-guarded fast path when `g2` is `GuardInlined { Some((m2, code)), miss_pc }`
/// followed immediately by `Drop(m2)` / `ProjectOwned(m2, 0)` / `Project + ProjectOwned`,
/// jumping directly past `m2`'s unpack while leaving `g2` intact for fallback paths.
pub(super) fn elide_local_inlined_closures(prepared: &mut Prepared) {
    for func in &mut prepared.functions {
        loop {
            if !shortcut_once(&mut func.instructions, &mut func.spans) {
                break;
            }
        }
    }
}

fn shortcut_once(instrs: &mut Vec<Instr>, spans: &mut Vec<Option<MemorySpan>>) -> bool {
    let old_len = instrs.len();
    if old_len < 5 {
        return false;
    }
    let targets: BTreeSet<usize> = collect_jump_targets(instrs);
    let mut replacements: Vec<Vec<(Instr, Option<MemorySpan>)>> = Vec::with_capacity(old_len);
    let mut jump_overrides: Vec<(usize, usize)> = Vec::new();
    let mut changed = false;
    let mut in_guarded_fast_path = false;

    let mut pc = 0usize;
    while pc < old_len {
        if targets.contains(&pc) {
            in_guarded_fast_path = false;
        }
        if matches!(instrs[pc], Instr::GuardInlined { .. }) {
            in_guarded_fast_path = true;
        }
        if in_guarded_fast_path
            && pc + 1 < old_len
            && !targets.contains(&(pc + 1))
            && let Instr::Closure {
                dst: f_slot,
                code: c_code,
                captures,
            } = &instrs[pc]
            && let Instr::Jump { target: g2 } = &instrs[pc + 1]
            && let Some((moves, skip_target)) =
                match_guard_unpack(instrs, spans[pc], *f_slot, *c_code, captures, *g2)
        {
            replacements.push(moves);
            let j_old_pc = pc + 1;
            replacements.push(vec![(Instr::Jump { target: 0 }, spans[pc + 1])]);
            jump_overrides.push((j_old_pc, skip_target));
            changed = true;
            in_guarded_fast_path = false;
            pc += 2;
            continue;
        }
        replacements.push(vec![(instrs[pc].clone(), spans[pc])]);
        pc += 1;
    }

    if !changed {
        return false;
    }

    let mut pc_map = vec![0usize; old_len + 1];
    let mut new_idx_of_old = vec![0usize; old_len];
    let mut out_instrs = Vec::with_capacity(old_len);
    let mut out_spans = Vec::with_capacity(old_len);
    for (old_pc, chunk) in replacements.into_iter().enumerate() {
        pc_map[old_pc] = out_instrs.len();
        new_idx_of_old[old_pc] = out_instrs.len();
        for (ins, sp) in chunk {
            out_instrs.push(ins);
            out_spans.push(sp);
        }
    }
    pc_map[old_len] = out_instrs.len();
    let overridden_new: BTreeSet<usize> = jump_overrides
        .iter()
        .map(|&(j_old, _)| new_idx_of_old[j_old])
        .collect();
    for (idx, ins) in out_instrs.iter_mut().enumerate() {
        if !overridden_new.contains(&idx) {
            remap_instr_targets(ins, &pc_map);
        }
    }
    for (j_old, skip_old_target) in jump_overrides {
        let j_new = new_idx_of_old[j_old];
        if let Instr::Jump { target } = &mut out_instrs[j_new] {
            *target = pc_map[skip_old_target];
        }
    }
    *instrs = out_instrs;
    *spans = out_spans;
    true
}

type GuardUnpackMatch = (Vec<(Instr, Option<MemorySpan>)>, usize);

fn match_guard_unpack(
    instrs: &[Instr],
    sp: Option<MemorySpan>,
    f_slot: usize,
    c_code: usize,
    captures: &[usize],
    g2: usize,
) -> Option<GuardUnpackMatch> {
    let Instr::GuardInlined {
        callee: Some((g_slot, g_code)),
        miss_pc,
    } = instrs.get(g2)?
    else {
        return None;
    };
    if *g_slot != f_slot || *g_code != c_code || *miss_pc <= g2 + 1 || *miss_pc > instrs.len() {
        return None;
    }
    let (moves, consumed_len) = match captures {
        [] => match instrs.get(g2 + 1)? {
            Instr::Drop { src } if *src == f_slot => (Vec::new(), 2),
            _ => return None,
        },
        [cap0] => match instrs.get(g2 + 1)? {
            Instr::Drop { src } if *src == f_slot => (vec![(Instr::Drop { src: *cap0 }, sp)], 2),
            Instr::ProjectOwned {
                dst,
                object,
                field: 0,
            } if *object == f_slot => {
                let mv = if *dst == *cap0 {
                    Vec::new()
                } else {
                    vec![(
                        Instr::Move {
                            dst: *dst,
                            src: *cap0,
                        },
                        sp,
                    )]
                };
                (mv, 2)
            }
            _ => return None,
        },
        [cap0, cap1] => match (instrs.get(g2 + 1)?, instrs.get(g2 + 2)?) {
            (
                Instr::Project {
                    dst: d0,
                    object: o0,
                    field: 0,
                },
                Instr::ProjectOwned {
                    dst: d1,
                    object: o1,
                    field: 1,
                },
            ) if *o0 == f_slot && *o1 == f_slot && *d0 != *cap1 && *d0 != *d1 => {
                let mut mv = Vec::new();
                if *d0 != *cap0 {
                    mv.push((
                        Instr::Move {
                            dst: *d0,
                            src: *cap0,
                        },
                        sp,
                    ));
                }
                if *d1 != *cap1 {
                    mv.push((
                        Instr::Move {
                            dst: *d1,
                            src: *cap1,
                        },
                        sp,
                    ));
                }
                (mv, 3)
            }
            _ => return None,
        },
        _ => return None,
    };
    let skip_to = g2 + consumed_len;
    if skip_to > *miss_pc {
        return None;
    }
    for sub in &instrs[skip_to..*miss_pc] {
        if instr_reads_slot(sub, f_slot) || instr_writes_slot(sub, f_slot) {
            return None;
        }
    }
    Some((moves, skip_to))
}
