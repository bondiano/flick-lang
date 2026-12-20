//! Closed dictionary pooling preparation pass (`#981` Commit 1).
//!
//! Evaluates pure closed dictionary-building instruction spans (including closed
//! globals, polymorphic instance builders, and pure superclass getters) once at
//! preparation time into [`Prepared::dict_pool`], emitting a guarded
//! [`Instr::LoadPool`] instruction in front of the original bytecode sequence.
//! On guard failure (e.g. a hot-swapped global initializer or test fault
//! injection), execution falls through to the original Engine instructions.
//!
//! Lean soundness lemmas: `Flick.Bytecode.poolClosedDicts_sim` and
//! `Flick.Bytecode.poolClosedDicts_translate_correct` in
//! `formal/Formal/Bytecode/Opt/ClosedDict.lean`.

use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use flick_core::ir::memory::MemorySpan;

use super::opcode::{Instr, Prepared};
use super::opt_const_eval::{ConstVal, EvalCtx, GlobalEvalCache, GuardSet, PoolInterner};
use super::opt_pc::{collect_jump_targets, is_block_end, rewrite_with_pc_map};

type KnownBlockMap = BTreeMap<usize, (ConstVal, GuardSet)>;

struct BestSpan {
    end_pc: usize,
    dst: usize,
    val: ConstVal,
    guards: GuardSet,
}

/// Runs closed-dictionary pooling across all functions in `prepared`.
pub(super) fn optimize_closed_dicts(prepared: &mut Prepared) {
    let mut interner = PoolInterner::new(mem::take(&mut prepared.dict_pool));
    let mut global_cache = GlobalEvalCache::new();
    let global_init_set: BTreeSet<usize> = prepared.globals.iter().copied().collect();

    let fn_count = prepared.functions.len();
    for code in 0..fn_count {
        if global_init_set.contains(&code) && prepared.functions[code].instructions.len() <= 2 {
            continue;
        }
        if let Some((new_instrs, new_spans)) =
            optimize_function(prepared, code, &mut interner, &mut global_cache)
        {
            prepared.functions[code].instructions = new_instrs;
            prepared.functions[code].spans = new_spans;
        }
    }
    prepared.dict_pool = interner.entries;
}

#[allow(clippy::too_many_lines)]
fn optimize_function(
    prepared: &Prepared,
    code: usize,
    interner: &mut PoolInterner,
    global_cache: &mut GlobalEvalCache,
) -> Option<(Vec<Instr>, Vec<Option<MemorySpan>>)> {
    let func = &prepared.functions[code];
    let instrs = &func.instructions;
    let spans = &func.spans;
    let jump_targets = collect_jump_targets(instrs);

    let mut selected: Vec<(usize, usize, usize, usize)> = Vec::new();
    let mut known_block_slots: KnownBlockMap = BTreeMap::new();

    let mut pc = 0usize;
    while pc < instrs.len() {
        if pc > 0 && jump_targets.contains(&pc) {
            known_block_slots.clear();
        }
        if is_block_end(&instrs[pc]) {
            known_block_slots.clear();
            pc += 1;
            continue;
        }

        if let Instr::Method {
            dst,
            dictionary,
            field,
        } = &instrs[pc]
            && *dst != *dictionary
            && let Some((recv_val, recv_guards)) = known_block_slots.get(dictionary).cloned()
        {
            let mut regs = vec![None; func.slots];
            regs[*dictionary] = Some(recv_val);
            let mut guards = recv_guards;
            let mut dict_ops = false;
            let mut ctx = EvalCtx {
                prepared,
                global_cache,
                active_globals: BTreeSet::new(),
                steps: 0,
            };
            if ctx
                .step_pure_instr(
                    &Instr::Method {
                        dst: *dst,
                        dictionary: *dictionary,
                        field: *field,
                    },
                    &mut regs,
                    &mut guards,
                    &mut dict_ops,
                    0,
                )
                .is_some()
                && let Some(out_val) = regs[*dst].take()
                && !out_val.contains_aggregate()
                && let Some(pool_id) = interner.intern_closure_or_dict_root(&out_val, &guards)
            {
                selected.push((pc, pc + 1, *dst, pool_id));
                known_block_slots.insert(*dst, (out_val, guards));
                pc += 1;
                continue;
            }
        }

        let mut regs: Vec<Option<ConstVal>> = vec![None; func.slots];
        let mut guards = BTreeSet::new();
        let mut dict_ops = false;
        let mut best: Option<BestSpan> = None;
        let mut ctx = EvalCtx {
            prepared,
            global_cache,
            active_globals: BTreeSet::new(),
            steps: 0,
        };

        let mut cursor = pc;
        while cursor < instrs.len() {
            if cursor > pc && jump_targets.contains(&cursor) {
                break;
            }
            if is_block_end(&instrs[cursor]) {
                break;
            }
            if ctx
                .step_pure_instr(&instrs[cursor], &mut regs, &mut guards, &mut dict_ops, 0)
                .is_none()
            {
                break;
            }
            cursor += 1;
            if dict_ops {
                let mut live_iter = regs
                    .iter()
                    .enumerate()
                    .filter_map(|(s, v)| v.as_ref().map(|val| (s, val)));
                if let Some((live_slot, live_val)) = live_iter.next()
                    && live_iter.next().is_none()
                    && !live_val.contains_aggregate()
                    && live_val.has_dict()
                {
                    best = Some(BestSpan {
                        end_pc: cursor,
                        dst: live_slot,
                        val: live_val.clone(),
                        guards: guards.clone(),
                    });
                }
            }
        }

        if let Some(BestSpan {
            end_pc,
            dst,
            val: out_val,
            guards: out_guards,
        }) = best
            && let Some(pool_id) = interner.intern_root(&out_val, &out_guards)
        {
            selected.push((pc, end_pc, dst, pool_id));
            known_block_slots.insert(dst, (out_val, out_guards));
            pc = end_pc;
            continue;
        }

        invalidate_touched_slots(&instrs[pc], &mut known_block_slots);
        pc += 1;
    }

    if selected.is_empty() {
        return None;
    }

    let mut replacements: Vec<Vec<(Instr, Option<MemorySpan>)>> = instrs
        .iter()
        .cloned()
        .zip(spans.iter().copied())
        .map(|pair| vec![pair])
        .collect();
    let mut extra_fixes = Vec::new();
    let mut new_idx_cursor = 0usize;
    let mut sel_iter = selected.iter().peekable();
    for (old_pc, chunk) in replacements.iter_mut().enumerate() {
        if let Some(&&(start_pc, end_pc, dst, pool_id)) = sel_iter.peek()
            && start_pc == old_pc
        {
            let span = chunk[0].1;
            chunk.insert(
                0,
                (
                    Instr::LoadPool {
                        dst,
                        pool_id,
                        hit_pc: 0,
                    },
                    span,
                ),
            );
            extra_fixes.push((new_idx_cursor, end_pc));
            sel_iter.next();
        }
        new_idx_cursor += chunk.len();
    }

    Some(rewrite_with_pc_map(replacements, &extra_fixes))
}

fn invalidate_touched_slots(instr: &Instr, known: &mut KnownBlockMap) {
    match instr {
        Instr::Drop { src } => {
            known.remove(src);
        }
        Instr::Closure { dst, captures, .. } => {
            for s in captures {
                known.remove(s);
            }
            known.remove(dst);
        }
        Instr::Dictionary { dst, entries } => {
            for (_, s, _) in entries {
                known.remove(s);
            }
            known.remove(dst);
        }
        Instr::Construct {
            dst, fields, dicts, ..
        } => {
            for s in fields.iter().chain(dicts.iter()) {
                known.remove(s);
            }
            known.remove(dst);
        }
        Instr::Record { dst, fields, .. } => {
            for (_, s) in fields {
                known.remove(s);
            }
            known.remove(dst);
        }
        Instr::ProjectOwned { dst, object, .. } => {
            known.remove(object);
            known.remove(dst);
        }
        Instr::Call { dst, args, .. } | Instr::TailCall { dst, args, .. } => {
            for s in args {
                known.remove(s);
            }
            known.remove(dst);
        }
        Instr::Apply {
            dst,
            function,
            argument,
        }
        | Instr::TailApply {
            dst,
            function,
            argument,
        } => {
            known.remove(function);
            known.remove(argument);
            known.remove(dst);
        }
        Instr::Dup { dst, .. }
        | Instr::Literal { dst, .. }
        | Instr::String { dst, .. }
        | Instr::Method { dst, .. }
        | Instr::Project { dst, .. }
        | Instr::Global { dst, .. } => {
            known.remove(dst);
        }
        _ => known.clear(),
    }
}
