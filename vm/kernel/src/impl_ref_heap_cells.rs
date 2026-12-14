//! Helper implementations for Reference [`Heap`] cells, arenas, lazy thunks,
//! and iterators.

use std::mem;

use flick_vm_core::{
    ArenaHandle, ArenaView, CauseToken, CellHandle, Data, DefectSpec, Error, Heap, IteratorHandle,
    IteratorState, LazyHandle, LazyState, ObjectId, ObjectToken, Value,
};

use crate::value::{KernelLazyStep, KernelSeqNext};

pub(crate) fn ref_arena_push(
    heap: &mut Heap,
    execution: usize,
    arena_val: &Value,
    item: Value,
) -> Result<Value, Result<DefectSpec, Error>> {
    let Value::Arena(arena) = arena_val else {
        let _ = heap.drop_value(item);
        return Err(Err(Error::ExpectedArena));
    };
    let handle = ArenaHandle::from_raw(arena.id(), arena.execution());
    let contents = match heap.arena_contents_mut(execution, &handle) {
        Ok(c) => c,
        Err(Error::ClosedArena) => {
            let _ = heap.drop_value(item);
            return Err(Ok(DefectSpec::arena_closed()));
        }
        Err(e) => {
            let _ = heap.drop_value(item);
            return Err(Err(e));
        }
    };
    let index = contents.len();
    contents.push(item);
    Ok(Value::ArenaView(ArenaView::from_raw(handle, index)))
}

pub(crate) fn ref_arena_get(
    heap: &mut Heap,
    execution: usize,
    view_val: &Value,
) -> Result<Value, Result<DefectSpec, Error>> {
    let Value::ArenaView(view) = view_val else {
        return Err(Err(Error::ExpectedArenaView));
    };
    let contents = match heap.arena_contents(execution, view.arena()) {
        Ok(c) => c,
        Err(Error::ClosedArena) => return Err(Ok(DefectSpec::arena_closed())),
        Err(e) => return Err(Err(e)),
    };
    let cur = contents
        .get(view.index())
        .ok_or_else(|| Err(Error::MissingArenaSlot(view.index())))?
        .representation();
    heap.dup(&cur).map_err(Err)
}

pub(crate) fn ref_force_lazy_step(
    heap: &mut Heap,
    execution: usize,
    handle_val: &Value,
    active_fiber: usize,
    has_reset_frame: bool,
) -> Result<(ObjectId, usize, KernelLazyStep<Value, CauseToken>), Error> {
    enum Act {
        Ret(Value),
        Fail(ObjectId),
        Wait,
        StartDup(Value),
        StartMove(Value),
    }
    let Value::Lazy(handle) = handle_val else {
        return Err(Error::ExpectedLazy);
    };
    let handle = LazyHandle::from_raw(handle.id(), handle.execution());
    let act = {
        let (slot, local_owner) = heap.lazy_slot_mut(execution, &handle)?;
        match slot {
            Some(LazyState::DoneOk(v)) => Act::Ret(v.representation()),
            Some(LazyState::DoneCause(c)) => Act::Fail(c.object_id()),
            Some(LazyState::Running { owner, .. }) => {
                if *owner == active_fiber {
                    return Err(Error::LazyCycle);
                }
                Act::Wait
            }
            Some(LazyState::RunningLocal { .. }) => return Err(Error::LazyCycle),
            Some(LazyState::Pending(_)) => {
                let Some(LazyState::Pending(task)) = slot.take() else {
                    unreachable!()
                };
                if let Some(creator) = local_owner {
                    if active_fiber != creator || has_reset_frame {
                        let rep = task.representation();
                        *slot = Some(LazyState::RunningLocal { task: Some(task) });
                        Act::StartDup(rep)
                    } else {
                        *slot = Some(LazyState::RunningLocal { task: None });
                        Act::StartMove(task)
                    }
                } else {
                    let rep = task.representation();
                    *slot = Some(LazyState::Running {
                        task,
                        owner: active_fiber,
                    });
                    Act::StartDup(rep)
                }
            }
            None => return Err(Error::ClosedLazy),
        }
    };
    let step = match act {
        Act::Ret(rep) => KernelLazyStep::Return(heap.dup(&rep)?),
        Act::Fail(cid) => KernelLazyStep::FailCause(heap.dup_cause_id(cid)?),
        Act::Wait => KernelLazyStep::Wait,
        Act::StartDup(rep) => KernelLazyStep::Start(heap.dup(&rep)?),
        Act::StartMove(t) => KernelLazyStep::Start(t),
    };
    Ok((handle.id(), handle.execution(), step))
}

pub(crate) fn ref_detach_lazy(
    heap: &mut Heap,
    root: &Value,
    detached: &mut Vec<Value>,
) -> Result<(), Error> {
    let Value::Object(tok) = root else {
        return Err(Error::ExpectedLazy);
    };
    let Data::Lazy { state, .. } = &mut heap.object_mut(tok.id())?.data else {
        return Err(Error::ExpectedLazy);
    };
    if let Some(prev) = state.take() {
        match prev {
            LazyState::Pending(v)
            | LazyState::Running { task: v, .. }
            | LazyState::RunningLocal { task: Some(v) }
            | LazyState::DoneOk(v) => detached.push(v),
            LazyState::DoneCause(c) => detached.push(c.into_value()),
            LazyState::RunningLocal { task: None } => {}
        }
    }
    Ok(())
}

pub(crate) fn ref_advance_iter(
    heap: &mut Heap,
    execution: usize,
    iter_val: &Value,
) -> Result<KernelSeqNext<Value>, Error> {
    let Value::Iterator(h) = iter_val else {
        return Err(Error::ExpectedIterator);
    };
    let h = IteratorHandle::from_raw(h.id(), h.execution());
    let rep = match heap.iterator_state_mut(execution, &h)? {
        IteratorState::List { backing, next, end } => {
            if *next < *end {
                let index = *next;
                *next += 1;
                let Value::Object(bt) = backing else {
                    return Err(Error::ExpectedObject);
                };
                let bid = bt.id();
                let Data::Tagged { fields, .. } = &heap.object(bid)?.data else {
                    return Err(Error::ExpectedObject);
                };
                Some(fields[index].representation())
            } else {
                return Ok(KernelSeqNext::Exhausted);
            }
        }
        IteratorState::Generator { id } => return Ok(KernelSeqNext::DriveGenerator(*id)),
        IteratorState::Exhausted => return Ok(KernelSeqNext::Exhausted),
    };
    if let Some(r) = rep {
        Ok(KernelSeqNext::Element(heap.dup(&r)?))
    } else {
        Ok(KernelSeqNext::Exhausted)
    }
}

pub(crate) fn ref_detach_iter(
    heap: &mut Heap,
    root: &Value,
    detached: &mut Vec<Value>,
) -> Option<usize> {
    let Value::Object(token) = root else {
        return None;
    };
    let Ok(object) = heap.object_mut(token.id()) else {
        return None;
    };
    let Data::Iterator { state, .. } = &mut object.data else {
        return None;
    };
    let prev = mem::replace(state, IteratorState::Exhausted);
    match prev {
        IteratorState::List { backing, .. } => {
            detached.push(backing);
            None
        }
        IteratorState::Generator { id } => Some(id),
        IteratorState::Exhausted => None,
    }
}

pub(crate) fn ref_apply_modify_pair(
    heap: &mut Heap,
    execution: usize,
    cell: &CellHandle,
    pair_val: Value,
) -> Result<Value, Error> {
    let Value::Object(token) = &pair_val else {
        let _ = heap.drop_value(pair_val);
        return Err(Error::ExpectedModifyPair);
    };
    let tag_check = match heap.object(token.id()) {
        Ok(obj) => match &obj.data {
            Data::Tagged {
                tag,
                ordinary_fields,
                fields,
                ..
            } => {
                if let Err(err) =
                    flick_vm_core::tagged_boundary(tag, *ordinary_fields, fields.len())
                {
                    let _ = heap.drop_value(pair_val);
                    return Err(err);
                }
                tag == "$tuple" && *ordinary_fields == 2 && fields.len() == 2
            }
            _ => false,
        },
        Err(err) => {
            let _ = heap.drop_value(pair_val);
            return Err(err);
        }
    };
    if !tag_check {
        let _ = heap.drop_value(pair_val);
        return Err(Error::ExpectedModifyPair);
    }
    let result = match heap.project(&pair_val, 0) {
        Ok(v) => v,
        Err(err) => {
            let _ = heap.drop_value(pair_val);
            return Err(err);
        }
    };
    let replacement = match heap.project(&pair_val, 1) {
        Ok(v) => v,
        Err(err) => {
            let _ = heap.drop_values(vec![result, pair_val]);
            return Err(err);
        }
    };
    let old = match heap.cell_contents_mut(execution, cell) {
        Ok(contents) => mem::replace(contents, replacement),
        Err(err) => {
            let _ = heap.drop_values(vec![result, replacement, pair_val]);
            return Err(err);
        }
    };
    heap.drop_values(vec![old, pair_val])?;
    Ok(result)
}

const _: fn(&ObjectToken) = |_| {};
