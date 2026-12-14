//! Shared strict/lazy sequence opening, iteration, generator yield, and
//! teardown across Reference and Engine VMs.

use std::collections::BTreeMap;
use std::mem;

use flick_core::ir::memory::CodeId;
use flick_vm_core::{
    Data, Error, Heap, IteratorHandle, IteratorState, ObjectToken, SeqData, Value,
};

use crate::async_types::{GeneratorRun, GeneratorSlot};

/// Classifies a `Data::Seq` or `$list` source into either a sliced list view or a
/// generator code/limit descriptor.
pub enum SeqSourceKind<Code> {
    ListBacking(Value),
    Generator { code: Code, limit: Option<usize> },
}

/// Decodes a sequence source value into `ListBacking` or `Generator` without
/// executing calls yet.
pub fn inspect_seq_source<Code, MapErr>(
    heap: &mut Heap,
    execution: usize,
    source: &Value,
    resolve_code: impl FnOnce(CodeId) -> Result<Code, MapErr>,
) -> Result<SeqSourceKind<Code>, Result<MapErr, Error>> {
    if let Ok((backing_id, _offset, _len)) = heap.list_view(source) {
        let backing = heap
            .dup(&Value::Object(ObjectToken::from_raw(backing_id)))
            .map_err(Err)?;
        return Ok(SeqSourceKind::ListBacking(backing));
    }
    let Value::Object(token) = source else {
        return Err(Err(Error::ExpectedSeq));
    };
    let seq_info = match &heap.object(token.id()).map_err(Err)?.data {
        Data::Seq(SeqData::FromList(list)) => Ok((true, list.representation(), None, None)),
        Data::Seq(SeqData::Generator {
            execution: seq_exec,
            code,
            limit,
            ..
        }) => {
            if *seq_exec != execution {
                return Err(Err(Error::ForeignSeq));
            }
            Ok((false, Value::Unit, Some(*code), *limit))
        }
        _ => Err(Err(Error::ExpectedSeq)),
    }?;
    let (from_list, inner_list, code_opt, limit) = seq_info;
    if from_list {
        let owned = heap.dup(&inner_list).map_err(Err)?;
        Ok(SeqSourceKind::ListBacking(owned))
    } else {
        let code_id = code_opt.expect("generator code");
        let mapped = resolve_code(code_id).map_err(Ok)?;
        Ok(SeqSourceKind::Generator {
            code: mapped,
            limit,
        })
    }
}

/// Opens an `IteratorState` (list cursor or lazy generator slot) from `source`.
pub fn open_iterator_state<CF, Code, B>(
    heap: &mut Heap,
    execution: usize,
    source: Value,
    id: usize,
    generators: &mut BTreeMap<usize, GeneratorSlot<CF, Code, B>>,
    resolve_code: impl FnOnce(CodeId) -> Result<Code, Error>,
) -> Result<IteratorState, Error> {
    if let Ok((backing_id, offset, len)) = heap.list_view(&source) {
        let backing = heap.dup(&Value::Object(ObjectToken::from_raw(backing_id)))?;
        heap.drop_value(source)?;
        return Ok(IteratorState::List {
            backing,
            next: offset,
            end: offset + len,
        });
    }
    let kind = match inspect_seq_source(heap, execution, &source, resolve_code) {
        Ok(k) => k,
        Err(Err(err) | Ok(err)) => {
            heap.drop_value(source)?;
            return Err(err);
        }
    };
    match kind {
        SeqSourceKind::ListBacking(inner_list) => {
            let (backing_id, offset, len) = heap.list_view(&inner_list)?;
            let backing = heap.dup(&Value::Object(ObjectToken::from_raw(backing_id)))?;
            heap.drop_values(vec![inner_list, source])?;
            Ok(IteratorState::List {
                backing,
                next: offset,
                end: offset + len,
            })
        }
        SeqSourceKind::Generator { code, limit } => {
            generators.insert(
                id,
                GeneratorSlot {
                    run: GeneratorRun::Fresh { seq: source, code },
                    remaining: limit,
                },
            );
            Ok(IteratorState::Generator { id })
        }
    }
}

/// Next step computed by advancing a `Data::Iterator` handle.
pub enum SeqNextStep {
    Element(Value),
    Exhausted,
    DriveGenerator(usize),
}

/// Advances `iter_val` one element, duplicating list items or returning a
/// generator id to step.
pub fn advance_iterator(
    heap: &mut Heap,
    execution: usize,
    iter_val: &Value,
) -> Result<SeqNextStep, Error> {
    let Value::Iterator(handle) = iter_val else {
        return Err(Error::ExpectedIterator);
    };
    let handle = IteratorHandle::from_raw(handle.id(), handle.execution());
    match heap.iterator_state_mut(execution, &handle)? {
        IteratorState::List { backing, next, end } => {
            if *next < *end {
                let index = *next;
                *next += 1;
                let Value::Object(backing_tok) = backing else {
                    return Err(Error::ExpectedObject);
                };
                let backing_id = backing_tok.id();
                let elem = {
                    let Data::Tagged { fields, .. } = &heap.object(backing_id)?.data else {
                        return Err(Error::ExpectedObject);
                    };
                    fields[index].representation()
                };
                let owned = heap.dup(&elem)?;
                Ok(SeqNextStep::Element(owned))
            } else {
                Ok(SeqNextStep::Exhausted)
            }
        }
        IteratorState::Generator { id } => Ok(SeqNextStep::DriveGenerator(*id)),
        IteratorState::Exhausted => Ok(SeqNextStep::Exhausted),
    }
}

/// Updates suspended generator bookkeeping when a generator executes `Yield`.
/// Returns `Ok(true)` when the generator hit its take/limit budget of 0 and
/// must discard/abort remaining frames, or `Ok(false)` when suspended cleanly.
pub fn suspend_yield_slot<CF: Default, Code, B>(
    generators: &mut BTreeMap<usize, GeneratorSlot<CF, Code, B>>,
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
pub fn mark_generator_done<CF, Code, B>(
    generators: &mut BTreeMap<usize, GeneratorSlot<CF, Code, B>>,
    gen_id: usize,
) {
    if let Some(slot) = generators.get_mut(&gen_id) {
        slot.run = GeneratorRun::Done;
    }
}

/// Drains retained heap roots across all live generator slots on teardown.
pub fn cleanup_generators<CF, Code, B>(
    generators: &mut BTreeMap<usize, GeneratorSlot<CF, Code, B>>,
    roots: &mut Vec<Value>,
    mut drain_frames: impl FnMut(CF, &mut Vec<Value>),
) {
    for slot in mem::take(generators).into_values() {
        match slot.run {
            GeneratorRun::Fresh { seq, .. } => roots.push(seq),
            GeneratorRun::Suspended { frames, .. } => drain_frames(frames, roots),
            GeneratorRun::Running | GeneratorRun::Done => {}
        }
    }
}
