//! Local `let rec` self-recursive curried-chain synthesis (`CapOrigin::SelfClos`)
//! for `#1819`.
//!
//! Eliminates both the outer closure allocation and every inner curried closure
//! allocation inside local `let rec` loops (`arity >= 2`) while keeping exact
//! Perceus RC balance for captured environment slots and a valid fallback that
//! reconstructs the original closure on guard miss or debugger attachment.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::MemorySpan;

use super::block_table::compute_block_lengths;
use super::opcode::{CompiledFunction, DirectCallOp, Instr, Prepared};
use super::opt_direct_body::{CapOrigin, CurriedChain, is_hoistable_arg_instr};
use super::opt_pc::{collect_jump_targets, compute_fallback_pcs, rewrite_with_pc_map};
use super::opt_slots::{
    collect_branch_targets, entry_block_end, instr_reads_slot, instr_writes_slot,
};

type SelfCallPatch = (Vec<(Instr, Option<MemorySpan>)>, usize, usize);

/// Synthesizes a direct entry point for a local `let rec` curried chain where
/// `leaf_caps` carries `CapOrigin::SelfClos` (`arity >= 2`).
#[expect(
    clippy::too_many_lines,
    reason = "single-pass self-rec unpack, self-call rewriting, and RC balancing"
)]
pub(super) fn synthesize_self_rec_direct(
    prepared: &Prepared,
    chain: &CurriedChain,
    direct_code: usize,
) -> Option<CompiledFunction> {
    let leaf = prepared.functions.get(chain.leaf_code)?;
    let self_slot = leaf.params[0];
    let last_arg_slot = leaf.params[1];
    let len = leaf.instructions.len();
    let entry_end = entry_block_end(&leaf.instructions);

    let mut self_death_pc: Option<usize> = None;
    let mut projs: Vec<(usize, usize, usize)> = Vec::new();
    for (pc, ins) in leaf.instructions.iter().enumerate().take(entry_end) {
        if !instr_reads_slot(ins, self_slot) && !instr_writes_slot(ins, self_slot) {
            continue;
        }
        if self_death_pc.is_some() {
            return None;
        }
        match ins {
            Instr::Project { dst, object, field }
                if *object == self_slot && *dst != self_slot && *field < chain.leaf_caps.len() =>
            {
                projs.push((pc, *dst, *field));
            }
            Instr::ProjectOwned { dst, object, field }
                if *object == self_slot && *dst != self_slot && *field < chain.leaf_caps.len() =>
            {
                projs.push((pc, *dst, *field));
                self_death_pc = Some(pc);
            }
            Instr::Drop { src } if *src == self_slot => {
                self_death_pc = Some(pc);
            }
            _ => return None,
        }
    }
    let death_pc = self_death_pc?;
    if leaf.instructions[entry_end..]
        .iter()
        .any(|ins| instr_reads_slot(ins, self_slot) || instr_writes_slot(ins, self_slot))
    {
        return None;
    }

    // Require `SelfClos` to be projected into exactly one `self_ref_slot`.
    let mut self_ref_proj: Option<(usize, usize)> = None;
    let mut outer_projs: Vec<(usize, usize, usize)> = Vec::new();
    let mut arg_uses: Vec<Vec<(usize, usize)>> = vec![Vec::new(); chain.arity - 1];
    for &(pc, dst, field) in &projs {
        match chain.leaf_caps[field] {
            CapOrigin::SelfClos => {
                if self_ref_proj.is_some() {
                    return None;
                }
                self_ref_proj = Some((pc, dst));
            }
            CapOrigin::OuterCap(c) if c < chain.outer_caps => {
                outer_projs.push((pc, dst, c));
            }
            CapOrigin::Arg(a) if a + 1 < chain.arity => {
                arg_uses[a].push((pc, dst));
            }
            _ => return None,
        }
    }
    let (self_ref_pc, self_ref_slot) = self_ref_proj?;
    if self_ref_slot == last_arg_slot {
        return None;
    }

    // Verify every post-unpack touch of `self_ref_slot` is either `Drop(self_ref_slot)`
    // or a saturated self-call chain `Apply(g1, self_ref_slot, a0) ... (Tail)Apply(...)`.
    let jump_targets = collect_jump_targets(&leaf.instructions);
    let fallback_pcs = compute_fallback_pcs(&leaf.instructions);
    let mut self_call_spans: Vec<SelfCallSpan> = Vec::new();
    let mut self_drop_pcs: Vec<usize> = Vec::new();
    let mut covered: BTreeSet<usize> = BTreeSet::new();

    for pc in 0..len {
        if pc == self_ref_pc || covered.contains(&pc) {
            continue;
        }
        let ins = &leaf.instructions[pc];
        if !instr_reads_slot(ins, self_ref_slot) && !instr_writes_slot(ins, self_ref_slot) {
            continue;
        }
        if pc <= death_pc || fallback_pcs[pc] || instr_writes_slot(ins, self_ref_slot) {
            return None;
        }
        if matches!(ins, Instr::Drop { src } if *src == self_ref_slot) {
            self_drop_pcs.push(pc);
            continue;
        }
        let span = match_self_call_span(
            &leaf.instructions,
            pc,
            self_ref_slot,
            chain.arity,
            &jump_targets,
            &fallback_pcs,
        )?;
        for s_pc in span.start_pc..=span.end_pc {
            covered.insert(s_pc);
        }
        self_call_spans.push(span);
    }
    if self_call_spans.is_empty() {
        return None;
    }

    let mut next_slot = leaf.slots;
    let mut env_slots = Vec::with_capacity(chain.outer_caps);
    for _ in 0..chain.outer_caps {
        env_slots.push(next_slot);
        next_slot += 1;
    }
    let tmp_clos_slot = next_slot;
    next_slot += 1;

    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = leaf
        .instructions
        .iter()
        .zip(&leaf.spans)
        .map(|(ins, &sp)| vec![(ins.clone(), sp)])
        .collect();
    if matches!(leaf.instructions[death_pc], Instr::Drop { src } if src == self_slot) {
        repls[death_pc].clear();
    }
    repls[self_ref_pc].clear();

    for &(pc, dst, c) in &outer_projs {
        repls[pc] = vec![(
            Instr::Dup {
                src: env_slots[c],
                dst,
            },
            leaf.spans[pc],
        )];
    }

    let mut params = env_slots.clone();
    let mut chosen_slots: BTreeSet<usize> = BTreeSet::from([last_arg_slot, self_ref_slot]);
    let mut death_drops: Vec<(Instr, Option<MemorySpan>)> = Vec::new();
    for uses in &arg_uses {
        match uses.as_slice() {
            [] => {
                let s = next_slot;
                next_slot += 1;
                params.push(s);
                death_drops.push((Instr::Drop { src: s }, leaf.spans[death_pc]));
            }
            &[(proj_pc, dst)] => {
                let can_bind_direct = !chosen_slots.contains(&dst)
                    && leaf.instructions[..proj_pc]
                        .iter()
                        .all(|ins| !instr_reads_slot(ins, dst) && !instr_writes_slot(ins, dst));
                if can_bind_direct {
                    chosen_slots.insert(dst);
                    params.push(dst);
                    repls[proj_pc].clear();
                } else {
                    let s = next_slot;
                    next_slot += 1;
                    params.push(s);
                    repls[proj_pc] = vec![(Instr::Move { dst, src: s }, leaf.spans[proj_pc])];
                }
            }
            many => {
                let s = next_slot;
                next_slot += 1;
                params.push(s);
                let last_idx = many.len() - 1;
                for (i, &(proj_pc, dst)) in many.iter().enumerate() {
                    let ins = if i < last_idx {
                        Instr::Dup { src: s, dst }
                    } else {
                        Instr::Move { dst, src: s }
                    };
                    repls[proj_pc] = vec![(ins, leaf.spans[proj_pc])];
                }
            }
        }
    }
    params.push(last_arg_slot);
    if !death_drops.is_empty() {
        repls[death_pc].extend(death_drops);
    }

    for drop_pc in self_drop_pcs {
        repls[drop_pc] = env_slots
            .iter()
            .map(|&s| (Instr::Drop { src: s }, leaf.spans[drop_pc]))
            .collect();
    }

    let mut pc_fixes: Vec<(usize, usize)> = Vec::new();
    let mut call_patches: BTreeMap<usize, SelfCallPatch> = BTreeMap::new();
    for span in self_call_spans {
        let mut chunk: Vec<(Instr, Option<MemorySpan>)> = Vec::new();
        for &pc in &span.hoisted_pcs {
            chunk.push((leaf.instructions[pc].clone(), leaf.spans[pc]));
        }
        let mut direct_args = env_slots.clone();
        direct_args.extend_from_slice(&span.args);
        let direct_idx_in_chunk = chunk.len();
        let op = Box::new(DirectCallOp {
            dsts: vec![span.result_dst],
            code: direct_code,
            args: direct_args,
            guard_globals: Vec::new(),
            hit_pc: 0,
        });
        let call_instr = if span.is_tail {
            Instr::TailCallDirect(op)
        } else {
            Instr::CallDirect(op)
        };
        chunk.push((call_instr, leaf.spans[span.end_pc]));
        chunk.push((
            Instr::Closure {
                dst: tmp_clos_slot,
                code: chain.entry_code,
                captures: env_slots.clone(),
            },
            leaf.spans[span.start_pc],
        ));
        for (idx, &apply_pc) in span.apply_pcs.iter().enumerate() {
            let mut fb_ins = leaf.instructions[apply_pc].clone();
            if idx == 0 {
                match &mut fb_ins {
                    Instr::Apply { function, .. } | Instr::TailApply { function, .. } => {
                        *function = tmp_clos_slot;
                    }
                    _ => unreachable!("apply_pcs holds Apply/TailApply"),
                }
            }
            chunk.push((fb_ins, leaf.spans[apply_pc]));
        }
        for slot in &mut repls[(span.start_pc + 1)..=span.end_pc] {
            slot.clear();
        }
        call_patches.insert(span.start_pc, (chunk, direct_idx_in_chunk, span.end_pc + 1));
    }

    let mut running_len = 0usize;
    for (pc, repl) in repls.iter_mut().enumerate().take(len) {
        if let Some((chunk, rel_idx, old_after)) = call_patches.remove(&pc) {
            pc_fixes.push((running_len + rel_idx, old_after));
            running_len += chunk.len();
            *repl = chunk;
        } else {
            running_len += repl.len();
        }
    }

    let (instrs, spans) = rewrite_with_pc_map(repls, &pc_fixes);
    let block_len = compute_block_lengths(&instrs);
    Some(CompiledFunction {
        params,
        slots: next_slot,
        instructions: instrs,
        spans,
        debug: leaf.debug.clone(),
        reserve: None,
        block_len,
    })
}

struct SelfCallSpan {
    start_pc: usize,
    end_pc: usize,
    hoisted_pcs: Vec<usize>,
    apply_pcs: Vec<usize>,
    args: Vec<usize>,
    result_dst: usize,
    is_tail: bool,
}

fn match_self_call_span(
    instrs: &[Instr],
    start_pc: usize,
    self_ref_slot: usize,
    arity: usize,
    jump_targets: &BTreeSet<usize>,
    fallback_pcs: &[bool],
) -> Option<SelfCallSpan> {
    let Instr::Apply {
        dst: first_dst,
        function,
        argument: first_arg,
    } = instrs[start_pc]
    else {
        return None;
    };
    if function != self_ref_slot || first_arg == self_ref_slot || first_dst == self_ref_slot {
        return None;
    }

    let mut cur_fn = first_dst;
    let mut chain_slots = BTreeSet::from([self_ref_slot, first_dst]);
    let mut apply_pcs = vec![start_pc];
    let mut args = vec![first_arg];
    let mut hoisted_pcs = Vec::new();
    let mut pc = start_pc + 1;

    while apply_pcs.len() < arity {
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
                if chain_slots.contains(&argument) || args.contains(&argument) {
                    return None;
                }
                apply_pcs.push(pc);
                args.push(argument);
                if apply_pcs.len() == arity {
                    return Some(SelfCallSpan {
                        start_pc,
                        end_pc: pc,
                        hoisted_pcs,
                        apply_pcs,
                        args,
                        result_dst: dst,
                        is_tail: false,
                    });
                }
                if chain_slots.contains(&dst) || args.contains(&dst) {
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
            } if function == cur_fn && apply_pcs.len() + 1 == arity => {
                if chain_slots.contains(&argument) || args.contains(&argument) {
                    return None;
                }
                apply_pcs.push(pc);
                args.push(argument);
                return Some(SelfCallSpan {
                    start_pc,
                    end_pc: pc,
                    hoisted_pcs,
                    apply_pcs,
                    args,
                    result_dst: dst,
                    is_tail: true,
                });
            }
            _ => {
                if !is_hoistable_arg_instr(ins) {
                    return None;
                }
                for &s in chain_slots.iter().chain(args.iter()) {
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

/// Moves a local `Closure { dst, code, captures }` down to immediately before
/// its consuming `Apply` / `TailApply` when they lie in the same straight-line
/// control-flow region and no intervening instruction touches `dst` or `captures`.
pub(super) fn sink_local_closures_to_apply(func: &mut CompiledFunction) {
    use super::opcode_meta::ControlFlow;
    let len = func.instructions.len();
    if len < 3 {
        return;
    }
    let branch_targets = collect_branch_targets(&func.instructions);
    let fallback_pcs = compute_fallback_pcs(&func.instructions);
    let mut moves: Vec<(usize, usize)> = Vec::new();
    let mut claimed_targets = BTreeSet::new();

    for def_pc in 0..len - 2 {
        if fallback_pcs[def_pc] {
            continue;
        }
        let Instr::Closure { dst, captures, .. } = &func.instructions[def_pc] else {
            continue;
        };
        let fn_slot = *dst;
        let mut pc = def_pc + 1;
        while pc < len {
            if branch_targets.contains(&pc) {
                break;
            }
            let ins = &func.instructions[pc];
            let touches_fn = instr_reads_slot(ins, fn_slot) || instr_writes_slot(ins, fn_slot);
            if touches_fn {
                if pc > def_pc + 1
                    && !fallback_pcs[pc]
                    && !claimed_targets.contains(&pc)
                    && matches!(
                        ins,
                        Instr::Apply { function, argument, .. }
                            | Instr::TailApply { function, argument, .. }
                            if *function == fn_slot
                                && *argument != fn_slot
                                && !captures.contains(argument)
                    )
                {
                    claimed_targets.insert(pc);
                    moves.push((def_pc, pc));
                }
                break;
            }
            if captures
                .iter()
                .any(|&c| instr_reads_slot(ins, c) || instr_writes_slot(ins, c))
            {
                break;
            }
            match ins.meta().control {
                ControlFlow::Branch | ControlFlow::Terminator => break,
                ControlFlow::GuardJump => {
                    let mut out_of_range = false;
                    ins.for_each_pc_target(|t| {
                        if t <= pc {
                            out_of_range = true;
                        }
                    });
                    if out_of_range {
                        break;
                    }
                }
                ControlFlow::Fallthrough | ControlFlow::Call => {}
            }
            pc += 1;
        }
    }

    if moves.is_empty() {
        return;
    }

    let mut repls: Vec<Vec<(Instr, Option<MemorySpan>)>> = func
        .instructions
        .iter()
        .zip(&func.spans)
        .map(|(ins, &sp)| vec![(ins.clone(), sp)])
        .collect();
    for (def_pc, use_pc) in moves {
        let entry = (func.instructions[def_pc].clone(), func.spans[def_pc]);
        repls[def_pc].clear();
        repls[use_pc].insert(0, entry);
    }
    let (new_instrs, new_spans) = rewrite_with_pc_map(repls, &[]);
    let block_len = compute_block_lengths(&new_instrs);
    func.instructions = new_instrs;
    func.spans = new_spans;
    func.block_len = block_len;
}
