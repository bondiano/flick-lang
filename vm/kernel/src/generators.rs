//! Shared strict/lazy sequence opening, iteration, generator yield, and
//! teardown across Reference and Engine VMs.

use std::collections::BTreeMap;
use std::mem;

use flick_core::ir::memory::CodeId;
use flick_vm_core::{Error, Value};

use crate::async_types::{GeneratorRun, GeneratorSlot};
use crate::kernel_heap_rt::KernelRuntimeHeap;
use crate::value::{KernelSeqKind, KernelSeqNext};

/// Classifies a `Seq` or `$list` source into either a sliced list view or a
/// resolved generator code/limit descriptor.
pub enum SeqSourceKind<Code, V = Value> {
    ListBacking(V),
    Generator { code: Code, limit: Option<usize> },
}

/// Decodes a sequence source value into `ListBacking` or `Generator` without
/// executing calls yet.
pub fn inspect_seq_source<H: KernelRuntimeHeap, Code, MapErr>(
    heap: &mut H,
    execution: usize,
    source: &H::Val,
    resolve_code: impl FnOnce(CodeId) -> Result<Code, MapErr>,
) -> Result<SeqSourceKind<Code, H::Val>, Result<MapErr, Error>> {
    match heap.k_inspect_seq(execution, source).map_err(Err)? {
        KernelSeqKind::ListBacking(backing) => Ok(SeqSourceKind::ListBacking(backing)),
        KernelSeqKind::Generator { code, limit } => {
            let mapped = resolve_code(code).map_err(Ok)?;
            Ok(SeqSourceKind::Generator {
                code: mapped,
                limit,
            })
        }
    }
}

/// Opens an iterator from `source`, returning `(iterator_handle, iterator_root)`.
pub fn open_iterator<H: KernelRuntimeHeap, CF, Code, B>(
    heap: &mut H,
    execution: usize,
    source: H::Val,
    id: usize,
    generators: &mut BTreeMap<usize, GeneratorSlot<CF, Code, B, H::Val>>,
    resolve_code: impl FnOnce(CodeId) -> Result<Code, Error>,
) -> Result<(H::Val, H::Val), Error> {
    if let Ok((backing_id, offset, len)) = heap.k_list_view(&source) {
        let backing = heap.k_dup_id(backing_id)?;
        heap.k_drop(source)?;
        return Ok(heap.k_alloc_list_iter(execution, backing, offset, offset + len));
    }
    let kind = match inspect_seq_source(heap, execution, &source, resolve_code) {
        Ok(k) => k,
        Err(Err(err) | Ok(err)) => {
            heap.k_drop(source)?;
            return Err(err);
        }
    };
    match kind {
        SeqSourceKind::ListBacking(inner_list) => {
            let (backing_id, offset, len) = heap.k_list_view(&inner_list)?;
            let backing = heap.k_dup_id(backing_id)?;
            heap.k_drop_values(vec![inner_list, source])?;
            Ok(heap.k_alloc_list_iter(execution, backing, offset, offset + len))
        }
        SeqSourceKind::Generator { code, limit } => {
            generators.insert(
                id,
                GeneratorSlot {
                    run: GeneratorRun::Fresh { seq: source, code },
                    remaining: limit,
                },
            );
            Ok(heap.k_alloc_gen_iter(execution, id))
        }
    }
}

/// Next step computed by advancing an `Iterator` handle.
pub enum SeqNextStep<V = Value> {
    Element(V),
    Exhausted,
    DriveGenerator(usize),
}

/// Advances `iter_val` one element, duplicating list items or returning a
/// generator id to step.
pub fn advance_iterator<H: KernelRuntimeHeap>(
    heap: &mut H,
    execution: usize,
    iter_val: &H::Val,
) -> Result<SeqNextStep<H::Val>, Error> {
    Ok(match heap.k_advance_iter(execution, iter_val)? {
        KernelSeqNext::Element(v) => SeqNextStep::Element(v),
        KernelSeqNext::Exhausted => SeqNextStep::Exhausted,
        KernelSeqNext::DriveGenerator(id) => SeqNextStep::DriveGenerator(id),
    })
}

/// Updates suspended generator bookkeeping when a generator executes `Yield`.
/// Returns `true` when the generator hit its take/limit budget of 0 and
/// must discard/abort remaining frames, or `false` when suspended cleanly.
pub fn suspend_yield_slot<CF: Default, Code, B, V>(
    generators: &mut BTreeMap<usize, GeneratorSlot<CF, Code, B, V>>,
    gen_id: usize,
    owner: usize,
    yield_binding: B,
) -> bool {
    if let Some(slot) = generators.get_mut(&gen_id) {
        if let Some(rem) = &mut slot.remaining {
            if *rem == 0 {
                slot.run = GeneratorRun::Done;
                return true;
            }
            *rem -= 1;
        }
        slot.run = GeneratorRun::Suspended {
            frames: CF::default(),
            owner,
            yield_binding,
        };
    }
    false
}

/// Marks a lazy generator done on unwind or EOF.
pub fn mark_generator_done<CF, Code, B, V>(
    generators: &mut BTreeMap<usize, GeneratorSlot<CF, Code, B, V>>,
    gen_id: usize,
) {
    if let Some(slot) = generators.get_mut(&gen_id) {
        slot.run = GeneratorRun::Done;
    }
}

/// Drains retained heap roots across all live generator slots on teardown.
pub fn cleanup_generators<CF, Code, B, V>(
    generators: &mut BTreeMap<usize, GeneratorSlot<CF, Code, B, V>>,
    roots: &mut Vec<V>,
    mut drain_frames: impl FnMut(CF, &mut Vec<V>),
) {
    for slot in mem::take(generators).into_values() {
        match slot.run {
            GeneratorRun::Fresh { seq, .. } => roots.push(seq),
            GeneratorRun::Suspended { frames, .. } => drain_frames(frames, roots),
            GeneratorRun::Running | GeneratorRun::Done => {}
        }
    }
}
