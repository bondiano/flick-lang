//! Step advancement and result completion helpers for [`super::list_cb`].

use std::mem;

use flick_core::ir::memory::ListCallbackIntrinsic;

use super::list_cb::{CallStage, DirectCbStep, ListCbState, StepOrDone, list_or_tuple_view};
use super::{Data, Error, Fuel, Heap, Value, charge, tagged_boundary};

pub(super) fn empty_result(
    heap: &mut Heap,
    op: ListCallbackIntrinsic,
    acc: Option<Value>,
) -> Result<Value, Error> {
    match op {
        ListCallbackIntrinsic::MapIndexed
        | ListCallbackIntrinsic::Filter
        | ListCallbackIntrinsic::FilterMap
        | ListCallbackIntrinsic::FlatMap => heap.construct("$list", Vec::new()),
        ListCallbackIntrinsic::Find | ListCallbackIntrinsic::FindIndex => {
            heap.construct("Prelude.Option.None", Vec::new())
        }
        ListCallbackIntrinsic::Any => Ok(Value::Bool(false)),
        ListCallbackIntrinsic::All => Ok(Value::Bool(true)),
        ListCallbackIntrinsic::Partition => {
            let yes = heap.construct("$list", Vec::new())?;
            let no = match heap.construct("$list", Vec::new()) {
                Ok(v) => v,
                Err(err) => {
                    let _ = heap.drop_value(yes);
                    return Err(err);
                }
            };
            heap.construct("$tuple", vec![yes, no])
        }
        ListCallbackIntrinsic::Fold | ListCallbackIntrinsic::FoldRight => {
            Ok(acc.expect("fold seed"))
        }
    }
}

pub(super) fn advance_element(
    state: &mut ListCbState,
    heap: &mut Heap,
    returned: Value,
    fuel: Fuel<'_>,
) -> Result<Option<Value>, Error> {
    match state.op {
        ListCallbackIntrinsic::MapIndexed => {
            state.out.push(returned);
            state.idx += 1;
            Ok(None)
        }
        ListCallbackIntrinsic::Fold => {
            state.acc = Some(returned);
            state.idx += 1;
            Ok(None)
        }
        ListCallbackIntrinsic::FoldRight => {
            state.acc = Some(returned);
            state.idx -= 1;
            Ok(None)
        }
        ListCallbackIntrinsic::Filter | ListCallbackIntrinsic::Partition => {
            advance_filter_partition(state, heap, returned)
        }
        ListCallbackIntrinsic::FilterMap => {
            if let Some(mapped) = unpack_option(heap, state, returned)? {
                state.out.push(mapped);
            }
            state.idx += 1;
            Ok(None)
        }
        ListCallbackIntrinsic::Find => advance_find(state, heap, returned),
        ListCallbackIntrinsic::FindIndex => advance_find_index(state, heap, returned),
        ListCallbackIntrinsic::Any => {
            let matched = expect_bool(heap, state, returned)?;
            if matched {
                state.drop_all_mut(heap)?;
                return Ok(Some(Value::Bool(true)));
            }
            state.idx += 1;
            Ok(None)
        }
        ListCallbackIntrinsic::All => {
            let matched = expect_bool(heap, state, returned)?;
            if !matched {
                state.drop_all_mut(heap)?;
                return Ok(Some(Value::Bool(false)));
            }
            state.idx += 1;
            Ok(None)
        }
        ListCallbackIntrinsic::FlatMap => {
            if let Err(err) = append_flat_map_row(state, heap, returned, fuel) {
                let _ = state.drop_all_mut(heap);
                return Err(err);
            }
            state.idx += 1;
            Ok(None)
        }
    }
}

fn advance_filter_partition(
    state: &mut ListCbState,
    heap: &mut Heap,
    returned: Value,
) -> Result<Option<Value>, Error> {
    let keep = expect_bool(heap, state, returned)?;
    if keep || state.op == ListCallbackIntrinsic::Partition {
        let elem = match state.elem_dup(heap, state.idx) {
            Ok(v) => v,
            Err(err) => {
                let _ = state.drop_all_mut(heap);
                return Err(err);
            }
        };
        if keep {
            state.out.push(elem);
        } else {
            state.out_second.push(elem);
        }
    }
    state.idx += 1;
    Ok(None)
}

fn advance_find(
    state: &mut ListCbState,
    heap: &mut Heap,
    returned: Value,
) -> Result<Option<Value>, Error> {
    let found = expect_bool(heap, state, returned)?;
    if found {
        let elem = match state.elem_dup(heap, state.idx) {
            Ok(v) => v,
            Err(err) => {
                let _ = state.drop_all_mut(heap);
                return Err(err);
            }
        };
        state.drop_all_mut(heap)?;
        return heap.construct("Prelude.Option.Some", vec![elem]).map(Some);
    }
    state.idx += 1;
    Ok(None)
}

fn advance_find_index(
    state: &mut ListCbState,
    heap: &mut Heap,
    returned: Value,
) -> Result<Option<Value>, Error> {
    let found = expect_bool(heap, state, returned)?;
    if found {
        let Ok(i) = i32::try_from(state.idx) else {
            let _ = state.drop_all_mut(heap);
            return Err(Error::ConstructorFieldOverflow);
        };
        state.drop_all_mut(heap)?;
        return heap
            .construct("Prelude.Option.Some", vec![Value::Int(i)])
            .map(Some);
    }
    state.idx += 1;
    Ok(None)
}

pub(super) fn next_step(state: &mut ListCbState, heap: &mut Heap) -> Result<StepOrDone, Error> {
    if is_done(state) {
        return finish_state(state, heap).map(StepOrDone::Done);
    }
    state.call = CallStage::First;
    let arg = match next_first_stage_arg(state, heap) {
        Ok(arg) => arg,
        Err(err) => {
            let _ = state.drop_all_mut(heap);
            return Err(err);
        }
    };
    let callee = match heap.dup(&state.cb) {
        Ok(c) => c,
        Err(err) => {
            let _ = heap.drop_value(arg);
            let _ = state.drop_all_mut(heap);
            return Err(err);
        }
    };
    Ok(StepOrDone::Call { callee, arg })
}

pub(super) fn next_direct_step(
    state: &mut ListCbState,
    heap: &mut Heap,
) -> Result<DirectCbStep, Error> {
    if is_done(state) {
        return finish_state(state, heap).map(DirectCbStep::Return);
    }
    state.call = CallStage::First;
    if !state.is_binary_callback() {
        let arg = match state.elem_dup(heap, state.idx) {
            Ok(v) => v,
            Err(err) => {
                let _ = state.drop_all_mut(heap);
                return Err(err);
            }
        };
        return Ok(DirectCbStep::Call1 { arg });
    }
    let (arg0, arg1) = match state.op {
        ListCallbackIntrinsic::MapIndexed => {
            let Ok(i) = i32::try_from(state.idx) else {
                let _ = state.drop_all_mut(heap);
                return Err(Error::ConstructorFieldOverflow);
            };
            let idx = Value::Int(i);
            let elem = match state.elem_dup(heap, state.idx) {
                Ok(v) => v,
                Err(err) => {
                    let _ = state.drop_all_mut(heap);
                    return Err(err);
                }
            };
            (idx, elem)
        }
        ListCallbackIntrinsic::Fold => {
            let elem = match state.elem_dup(heap, state.idx) {
                Ok(v) => v,
                Err(err) => {
                    let _ = state.drop_all_mut(heap);
                    return Err(err);
                }
            };
            let acc = state.acc.take().expect("fold acc");
            (acc, elem)
        }
        ListCallbackIntrinsic::FoldRight => {
            let elem = match state.elem_dup(heap, state.idx - 1) {
                Ok(v) => v,
                Err(err) => {
                    let _ = state.drop_all_mut(heap);
                    return Err(err);
                }
            };
            let acc = state.acc.take().expect("fold_right acc");
            (elem, acc)
        }
        _ => unreachable!("verified binary callback"),
    };
    state.call = CallStage::Second;
    Ok(DirectCbStep::Call2 { arg0, arg1 })
}

const fn is_done(state: &ListCbState) -> bool {
    match state.op {
        ListCallbackIntrinsic::FoldRight => state.idx == 0,
        _ => state.idx == state.len,
    }
}

fn next_first_stage_arg(state: &mut ListCbState, heap: &mut Heap) -> Result<Value, Error> {
    match state.op {
        ListCallbackIntrinsic::MapIndexed => i32::try_from(state.idx)
            .map(Value::Int)
            .map_err(|_| Error::ConstructorFieldOverflow),
        ListCallbackIntrinsic::Fold => Ok(state.acc.take().expect("fold acc")),
        ListCallbackIntrinsic::FoldRight => state.elem_dup(heap, state.idx - 1),
        _ => state.elem_dup(heap, state.idx),
    }
}

fn finish_state(state: &mut ListCbState, heap: &mut Heap) -> Result<Value, Error> {
    let op = state.op;
    let acc = state.acc.take();
    let out = mem::take(&mut state.out);
    let out_second = mem::take(&mut state.out_second);
    if let Err(err) = state.drop_all_mut(heap) {
        if let Some(a) = acc {
            let _ = heap.drop_value(a);
        }
        let _ = heap.drop_values(out);
        let _ = heap.drop_values(out_second);
        return Err(err);
    }
    match op {
        ListCallbackIntrinsic::MapIndexed
        | ListCallbackIntrinsic::Filter
        | ListCallbackIntrinsic::FilterMap
        | ListCallbackIntrinsic::FlatMap => heap.construct("$list", out),
        ListCallbackIntrinsic::Partition => {
            let yes = match heap.construct("$list", out) {
                Ok(v) => v,
                Err(err) => {
                    let _ = heap.drop_values(out_second);
                    return Err(err);
                }
            };
            let no = match heap.construct("$list", out_second) {
                Ok(v) => v,
                Err(err) => {
                    let _ = heap.drop_value(yes);
                    return Err(err);
                }
            };
            heap.construct("$tuple", vec![yes, no])
        }
        ListCallbackIntrinsic::Find | ListCallbackIntrinsic::FindIndex => {
            heap.construct("Prelude.Option.None", Vec::new())
        }
        ListCallbackIntrinsic::Any => Ok(Value::Bool(false)),
        ListCallbackIntrinsic::All => Ok(Value::Bool(true)),
        ListCallbackIntrinsic::Fold | ListCallbackIntrinsic::FoldRight => {
            Ok(acc.expect("fold accumulator"))
        }
    }
}

fn expect_bool(heap: &mut Heap, state: &mut ListCbState, val: Value) -> Result<bool, Error> {
    if let Value::Bool(b) = val {
        Ok(b)
    } else {
        let _ = heap.drop_value(val);
        let _ = state.drop_all_mut(heap);
        Err(Error::ExpectedBoolean)
    }
}

fn unpack_option(
    heap: &mut Heap,
    state: &mut ListCbState,
    val: Value,
) -> Result<Option<Value>, Error> {
    match val {
        Value::Aggregate {
            ref tag,
            ordinary_fields,
            ref fields,
        } if tag == "Prelude.Option.Some" && ordinary_fields == 1 && fields.len() == 1 => {
            let inner = match heap.dup(&fields[0].representation()) {
                Ok(v) => v,
                Err(err) => {
                    let _ = heap.drop_value(val);
                    let _ = state.drop_all_mut(heap);
                    return Err(err);
                }
            };
            heap.drop_value(val)?;
            Ok(Some(inner))
        }
        Value::Aggregate {
            ref tag,
            ordinary_fields,
            ref fields,
        } if tag == "Prelude.Option.None" && ordinary_fields == 0 && fields.is_empty() => {
            heap.drop_value(val)?;
            Ok(None)
        }
        Value::Object(tok) => {
            enum OptKind {
                Some(Value),
                None,
                Bad,
            }
            let kind = match &heap.object(tok.id())?.data {
                Data::Tagged {
                    tag,
                    ordinary_fields,
                    fields,
                    ..
                } => {
                    if let Err(err) = tagged_boundary(tag, *ordinary_fields, fields.len()) {
                        let _ = heap.drop_value(Value::Object(tok));
                        let _ = state.drop_all_mut(heap);
                        return Err(err);
                    }
                    if tag == "Prelude.Option.Some" && *ordinary_fields == 1 && fields.len() == 1 {
                        OptKind::Some(fields[0].representation())
                    } else if tag == "Prelude.Option.None"
                        && *ordinary_fields == 0
                        && fields.is_empty()
                    {
                        OptKind::None
                    } else {
                        OptKind::Bad
                    }
                }
                _ => OptKind::Bad,
            };
            match kind {
                OptKind::Some(rep) => {
                    let inner = match heap.dup(&rep) {
                        Ok(v) => v,
                        Err(err) => {
                            let _ = heap.drop_value(Value::Object(tok));
                            let _ = state.drop_all_mut(heap);
                            return Err(err);
                        }
                    };
                    heap.drop_value(Value::Object(tok))?;
                    Ok(Some(inner))
                }
                OptKind::None => {
                    heap.drop_value(Value::Object(tok))?;
                    Ok(None)
                }
                OptKind::Bad => {
                    let _ = heap.drop_value(Value::Object(tok));
                    let _ = state.drop_all_mut(heap);
                    Err(Error::PatternKind("Prelude.Option"))
                }
            }
        }
        other => {
            let _ = heap.drop_value(other);
            let _ = state.drop_all_mut(heap);
            Err(Error::PatternKind("Prelude.Option"))
        }
    }
}

fn append_flat_map_row(
    state: &mut ListCbState,
    heap: &mut Heap,
    row: Value,
    fuel: Fuel<'_>,
) -> Result<(), Error> {
    if let Value::Aggregate {
        ref tag,
        ordinary_fields,
        ref fields,
    } = row
    {
        if tag != "$tuple" {
            let _ = heap.drop_value(row);
            return Err(Error::PatternKind("list"));
        }
        if let Err(err) = tagged_boundary(tag, ordinary_fields, fields.len()) {
            let _ = heap.drop_value(row);
            return Err(err);
        }
        if let Err(err) = charge(fuel, fields.len()) {
            let _ = heap.drop_value(row);
            return Err(err);
        }
        let Value::Aggregate { fields, .. } = row else {
            unreachable!();
        };
        state.out.extend(fields);
        return Ok(());
    }

    let (backing, offset, len) = match list_or_tuple_view(heap, &row, true) {
        Ok(view) => view,
        Err(err) => {
            let _ = heap.drop_value(row);
            return Err(err);
        }
    };
    if let Err(err) = charge(fuel, len) {
        let _ = heap.drop_value(row);
        return Err(err);
    }
    state.out.reserve(len);
    for i in 0..len {
        let rep = {
            let Data::Tagged { fields, .. } = &heap.object(backing)?.data else {
                let _ = heap.drop_value(row);
                return Err(Error::PatternKind("list"));
            };
            fields[offset + i].representation()
        };
        match heap.dup(&rep) {
            Ok(v) => state.out.push(v),
            Err(err) => {
                let _ = heap.drop_value(row);
                return Err(err);
            }
        }
    }
    heap.drop_value(row)
}
