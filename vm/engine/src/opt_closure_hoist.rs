//! Hoisted dictionary-method discovery, pool-to-constant conversion, and
//! constant materialization chunks for `#981` Commit 2.

use std::collections::BTreeSet;

use flick_core::ir::memory::{MemorySpan, ValueRep};

use super::opcode::{CompiledFunction, Instr, PoolEntry, PoolNodeKind, PoolVal, Prepared};
use super::opt_const_eval::{ConstVal, PoolInterner};
use super::opt_slots::{entry_block_end, instr_reads_slot, instr_writes_slot};

/// Returns `true` when `func` is a 2-parameter closure body whose `params[0]`
/// (`self`) is only ever projected (`Project`/`ProjectOwned`) or dropped (`Drop`).
pub(super) fn can_specialize_self_param(func: &CompiledFunction) -> bool {
    if func.params.len() != 2 {
        return false;
    }
    let self_slot = func.params[0];
    let arg_slot = func.params[1];
    if self_slot == arg_slot {
        return false;
    }
    for instr in &func.instructions {
        if instr_writes_slot(instr, self_slot) {
            return false;
        }
        if instr_reads_slot(instr, self_slot) {
            let ok = match instr {
                Instr::Project { dst, object, .. } | Instr::ProjectOwned { dst, object, .. } => {
                    *object == self_slot && *dst != self_slot
                }
                Instr::Drop { src } => *src == self_slot,
                _ => false,
            };
            if !ok {
                return false;
            }
        }
    }
    true
}

/// Collects dictionary field IDs that appear in `prepared` or `pool` exclusively
/// as `Getter` entries (`is_getter == true`), never as `Value` entries, so
/// `ClosureSpec` avoids hoisting always-getter superclass fields.
pub(super) fn collect_only_getter_fields(
    prepared: &Prepared,
    pool: &[PoolEntry],
) -> BTreeSet<usize> {
    let mut has_getter = BTreeSet::new();
    let mut has_value = BTreeSet::new();
    for func in &prepared.functions {
        for instr in &func.instructions {
            if let Instr::Dictionary { entries, .. } = instr {
                for &(fid, _, is_getter) in entries {
                    if is_getter {
                        has_getter.insert(fid);
                    } else {
                        has_value.insert(fid);
                    }
                }
            }
        }
    }
    for entry in pool {
        if let PoolNodeKind::Dictionary { entries } = &entry.kind {
            for &(fid, is_getter, _) in entries {
                if is_getter {
                    has_getter.insert(fid);
                } else {
                    has_value.insert(fid);
                }
            }
        }
    }
    has_getter.difference(&has_value).copied().collect()
}

/// Discovers `(runtime_orig_cap_idx, dict_field_id)` pairs accessed via `Method`
/// in `func`'s straight-line entry block on dictionaries projected from `params[0]`.
pub(super) fn find_hoistable_methods(
    func: &CompiledFunction,
    runtime_orig_caps: &BTreeSet<usize>,
    only_getter_fields: &BTreeSet<usize>,
) -> Vec<(usize, usize)> {
    if !can_specialize_self_param(func) || runtime_orig_caps.is_empty() {
        return Vec::new();
    }
    let self_slot = func.params[0];
    let instrs = &func.instructions;
    let end = entry_block_end(instrs);
    let mut hoisted: Vec<(usize, usize)> = Vec::new();

    for (def_pc, instr) in instrs.iter().enumerate().take(end) {
        let (d_slot, cap_idx, is_owned) = match instr {
            Instr::Project { dst, object, field } if *object == self_slot => (*dst, *field, false),
            Instr::ProjectOwned { dst, object, field } if *object == self_slot => {
                (*dst, *field, true)
            }
            _ => continue,
        };
        if !runtime_orig_caps.contains(&cap_idx) || func.params.contains(&d_slot) {
            continue;
        }
        let write_count = instrs
            .iter()
            .filter(|i| instr_writes_slot(i, d_slot))
            .count();
        if write_count != 1 {
            continue;
        }

        let mut self_touched_since_def = false;
        for step_instr in instrs.iter().take(end).skip(def_pc + 1) {
            if instr_reads_slot(step_instr, self_slot) || instr_writes_slot(step_instr, self_slot) {
                if is_owned {
                    break;
                }
                if matches!(
                    step_instr,
                    Instr::ProjectOwned { object, .. } if *object == self_slot
                ) || matches!(step_instr, Instr::Drop { src } if *src == self_slot)
                {
                    self_touched_since_def = true;
                }
            }
            if !self_touched_since_def
                && let Instr::Method {
                    dst: m_slot,
                    dictionary,
                    field: field_id,
                } = step_instr
                && *dictionary == d_slot
                && *m_slot != self_slot
                && *m_slot != d_slot
                && !only_getter_fields.contains(field_id)
                && !hoisted.contains(&(cap_idx, *field_id))
            {
                hoisted.push((cap_idx, *field_id));
            }
        }
    }
    hoisted
}

/// Emits unconditional bytecode materializing `val` into `dst`.
pub(super) fn materialize_const_chunk(
    dst: usize,
    val: &ConstVal,
    interner: &mut PoolInterner,
    span: Option<MemorySpan>,
    next_slot: &mut usize,
) -> (Vec<(Instr, Option<MemorySpan>)>, Option<usize>) {
    match val {
        ConstVal::Immediate(imm) => (vec![(Instr::Literal { dst, value: *imm }, span)], None),
        ConstVal::String(s) => (
            vec![(
                Instr::String {
                    dst,
                    value: s.clone(),
                },
                span,
            )],
            None,
        ),
        ConstVal::Closure { code, captures } if captures.is_empty() => (
            vec![(
                Instr::Closure {
                    dst,
                    code: *code,
                    captures: Vec::new(),
                },
                span,
            )],
            None,
        ),
        _ => {
            let empty_guards = BTreeSet::new();
            let mut chunk = Vec::new();
            let load_idx = if let Some(pool_id) = interner.intern_root(val, &empty_guards) {
                chunk.push((
                    Instr::LoadPool {
                        dst,
                        pool_id,
                        hit_pc: 0,
                    },
                    span,
                ));
                Some(0)
            } else {
                None
            };
            emit_const_fallback(dst, val, span, next_slot, &mut chunk);
            (chunk, load_idx)
        }
    }
}

fn alloc_slot(next_slot: &mut usize) -> usize {
    let s = *next_slot;
    *next_slot += 1;
    s
}

fn emit_const_fallback(
    dst: usize,
    val: &ConstVal,
    span: Option<MemorySpan>,
    next_slot: &mut usize,
    out: &mut Vec<(Instr, Option<MemorySpan>)>,
) {
    match val {
        ConstVal::Immediate(imm) => out.push((Instr::Literal { dst, value: *imm }, span)),
        ConstVal::String(s) => out.push((
            Instr::String {
                dst,
                value: s.clone(),
            },
            span,
        )),
        ConstVal::Closure { code, captures } => {
            let mut cap_slots = Vec::with_capacity(captures.len());
            for cap in captures {
                let s = alloc_slot(next_slot);
                emit_const_fallback(s, cap, span, next_slot, out);
                cap_slots.push(s);
            }
            out.push((
                Instr::Closure {
                    dst,
                    code: *code,
                    captures: cap_slots,
                },
                span,
            ));
        }
        ConstVal::Dictionary { entries } => {
            let mut built = Vec::with_capacity(entries.len());
            for &(fid, is_getter, ref v) in entries {
                let s = alloc_slot(next_slot);
                emit_const_fallback(s, v, span, next_slot, out);
                built.push((fid, s, is_getter));
            }
            out.push((
                Instr::Dictionary {
                    dst,
                    entries: built,
                },
                span,
            ));
        }
        ConstVal::Tagged {
            tag,
            fields,
            dicts,
            rep,
            layout,
        } => {
            let mut f_slots = Vec::with_capacity(fields.len());
            for v in fields {
                let s = alloc_slot(next_slot);
                emit_const_fallback(s, v, span, next_slot, out);
                f_slots.push(s);
            }
            let mut d_slots = Vec::with_capacity(dicts.len());
            for v in dicts {
                let s = alloc_slot(next_slot);
                emit_const_fallback(s, v, span, next_slot, out);
                d_slots.push(s);
            }
            out.push((
                Instr::Construct {
                    dst,
                    tag: *tag,
                    fields: f_slots,
                    dicts: d_slots,
                    rep: *rep,
                    layout: layout.clone().map(Box::new),
                },
                span,
            ));
        }
        ConstVal::Record { fields } => {
            let mut built = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                let s = alloc_slot(next_slot);
                emit_const_fallback(s, v, span, next_slot, out);
                built.push((k.clone(), s));
            }
            // a constant record is never a C struct: const evaluation refuses those
            out.push((
                Instr::Record {
                    dst,
                    fields: built,
                    rep: ValueRep::Cell,
                },
                span,
            ));
        }
    }
}

pub(super) fn pool_val_to_const(pool: &[PoolEntry], pv: &PoolVal) -> Option<ConstVal> {
    match pv {
        PoolVal::Immediate(imm) => Some(ConstVal::Immediate(*imm)),
        PoolVal::String(s) => Some(ConstVal::String(s.clone())),
        PoolVal::StaticClosure(code) => Some(ConstVal::Closure {
            code: *code,
            captures: Vec::new(),
        }),
        PoolVal::Node(id) => pool_entry_to_const(pool, *id),
    }
}

pub(super) fn pool_entry_to_const(pool: &[PoolEntry], id: usize) -> Option<ConstVal> {
    let entry = pool.get(id)?;
    match &entry.kind {
        PoolNodeKind::Closure { code, captures } => {
            let mut caps = Vec::with_capacity(captures.len());
            for c in captures {
                caps.push(pool_val_to_const(pool, c)?);
            }
            Some(ConstVal::Closure {
                code: *code,
                captures: caps,
            })
        }
        PoolNodeKind::Dictionary { entries } => {
            let mut built = Vec::with_capacity(entries.len());
            for &(fid, is_g, ref v) in entries {
                built.push((fid, is_g, pool_val_to_const(pool, v)?));
            }
            Some(ConstVal::Dictionary { entries: built })
        }
        PoolNodeKind::Tagged {
            tag,
            fields,
            dicts,
            rep,
            layout,
        } => {
            let mut fs = Vec::with_capacity(fields.len());
            for v in fields {
                fs.push(pool_val_to_const(pool, v)?);
            }
            let mut ds = Vec::with_capacity(dicts.len());
            for v in dicts {
                ds.push(pool_val_to_const(pool, v)?);
            }
            Some(ConstVal::Tagged {
                tag: *tag,
                fields: fs,
                dicts: ds,
                rep: *rep,
                layout: layout.clone(),
            })
        }
        PoolNodeKind::Record { fields } => {
            let mut built = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                built.push((k.clone(), pool_val_to_const(pool, v)?));
            }
            Some(ConstVal::Record { fields: built })
        }
    }
}
