//! Step advancement and result completion helpers for [`super::list_cb`].

use std::mem;

use flick_core::ir::memory::ListCallbackIntrinsic;

use super::list_cb::{CallStage, GenericDirectCbStep, GenericListCbState, StepOrDone};
use super::list_vm_heap::ListVmHeap;
use super::{Error, Fuel};

pub(super) fn empty_result<H: ListVmHeap>(
    heap: &mut H,
    op: ListCallbackIntrinsic,
    acc: Option<H::Val>,
) -> Result<H::Val, Error> {
    match op {
        ListCallbackIntrinsic::Map
        | ListCallbackIntrinsic::MapIndexed
        | ListCallbackIntrinsic::Filter
        | ListCallbackIntrinsic::FilterMap
        | ListCallbackIntrinsic::FlatMap => heap.construct_list(Vec::new()),
        ListCallbackIntrinsic::Find | ListCallbackIntrinsic::FindIndex => heap.construct_none(),
        ListCallbackIntrinsic::Any => Ok(H::bool_val(false)),
        ListCallbackIntrinsic::All => Ok(H::bool_val(true)),
        ListCallbackIntrinsic::Partition => {
            let yes = heap.construct_list(Vec::new())?;
            let no = match heap.construct_list(Vec::new()) {
                Ok(v) => v,
                Err(err) => {
                    let _ = heap.drop_val(yes);
                    return Err(err);
                }
            };
            heap.construct_tuple(vec![yes, no])
        }
        ListCallbackIntrinsic::Fold | ListCallbackIntrinsic::FoldRight => {
            Ok(acc.expect("fold seed"))
        }
    }
}

pub(super) fn advance_element<H: ListVmHeap>(
    state: &mut GenericListCbState<H>,
    heap: &mut H,
    returned: H::Val,
    fuel: Fuel<'_>,
) -> Result<Option<H::Val>, Error> {
    match state.op {
        ListCallbackIntrinsic::Map | ListCallbackIntrinsic::MapIndexed => {
            if state.in_place {
                heap.swap_item(&state.list, state.idx, returned)?;
            } else {
                state.out.push(returned);
            }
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
                return Ok(Some(H::bool_val(true)));
            }
            state.idx += 1;
            Ok(None)
        }
        ListCallbackIntrinsic::All => {
            let matched = expect_bool(heap, state, returned)?;
            if !matched {
                state.drop_all_mut(heap)?;
                return Ok(Some(H::bool_val(false)));
            }
            state.idx += 1;
            Ok(None)
        }
        ListCallbackIntrinsic::FlatMap => {
            if let Err(err) = heap.append_flat_map_row(returned, &mut state.out, fuel) {
                let _ = state.drop_all_mut(heap);
                return Err(err);
            }
            state.idx += 1;
            Ok(None)
        }
    }
}

fn advance_filter_partition<H: ListVmHeap>(
    state: &mut GenericListCbState<H>,
    heap: &mut H,
    returned: H::Val,
) -> Result<Option<H::Val>, Error> {
    let keep = expect_bool(heap, state, returned)?;
    if keep || state.op == ListCallbackIntrinsic::Partition {
        let elem = match state.elem(heap, state.idx) {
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

fn advance_find<H: ListVmHeap>(
    state: &mut GenericListCbState<H>,
    heap: &mut H,
    returned: H::Val,
) -> Result<Option<H::Val>, Error> {
    let found = expect_bool(heap, state, returned)?;
    if found {
        let elem = match state.elem(heap, state.idx) {
            Ok(v) => v,
            Err(err) => {
                let _ = state.drop_all_mut(heap);
                return Err(err);
            }
        };
        state.drop_all_mut(heap)?;
        return heap.construct_some(elem).map(Some);
    }
    state.idx += 1;
    Ok(None)
}

fn advance_find_index<H: ListVmHeap>(
    state: &mut GenericListCbState<H>,
    heap: &mut H,
    returned: H::Val,
) -> Result<Option<H::Val>, Error> {
    let found = expect_bool(heap, state, returned)?;
    if found {
        let Ok(i) = i32::try_from(state.idx) else {
            let _ = state.drop_all_mut(heap);
            return Err(Error::ConstructorFieldOverflow);
        };
        state.drop_all_mut(heap)?;
        return heap.construct_some(H::int_val(i)).map(Some);
    }
    state.idx += 1;
    Ok(None)
}

pub(super) fn next_step<H: ListVmHeap>(
    state: &mut GenericListCbState<H>,
    heap: &mut H,
) -> Result<StepOrDone<H::Val>, Error> {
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
            let _ = heap.drop_val(arg);
            let _ = state.drop_all_mut(heap);
            return Err(err);
        }
    };
    Ok(StepOrDone::Call { callee, arg })
}

pub(super) fn next_direct_step<H: ListVmHeap>(
    state: &mut GenericListCbState<H>,
    heap: &mut H,
) -> Result<GenericDirectCbStep<H>, Error> {
    if is_done(state) {
        return finish_state(state, heap).map(GenericDirectCbStep::Return);
    }
    state.call = CallStage::First;
    if !state.is_binary_callback() {
        let arg = match state.elem(heap, state.idx) {
            Ok(v) => v,
            Err(err) => {
                let _ = state.drop_all_mut(heap);
                return Err(err);
            }
        };
        return Ok(GenericDirectCbStep::Call1 { arg });
    }
    let (arg0, arg1) = match state.op {
        ListCallbackIntrinsic::MapIndexed => {
            let Ok(i) = i32::try_from(state.idx) else {
                let _ = state.drop_all_mut(heap);
                return Err(Error::ConstructorFieldOverflow);
            };
            let idx = H::int_val(i);
            let elem = match state.elem(heap, state.idx) {
                Ok(v) => v,
                Err(err) => {
                    let _ = state.drop_all_mut(heap);
                    return Err(err);
                }
            };
            (idx, elem)
        }
        ListCallbackIntrinsic::Fold => {
            let elem = match state.elem(heap, state.idx) {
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
            let elem = match state.elem(heap, state.idx - 1) {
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
    Ok(GenericDirectCbStep::Call2 { arg0, arg1 })
}

const fn is_done<H: ListVmHeap>(state: &GenericListCbState<H>) -> bool {
    match state.op {
        ListCallbackIntrinsic::FoldRight => state.idx == 0,
        _ => state.idx == state.len,
    }
}

fn next_first_stage_arg<H: ListVmHeap>(
    state: &mut GenericListCbState<H>,
    heap: &mut H,
) -> Result<H::Val, Error> {
    match state.op {
        ListCallbackIntrinsic::MapIndexed => i32::try_from(state.idx)
            .map(H::int_val)
            .map_err(|_| Error::ConstructorFieldOverflow),
        ListCallbackIntrinsic::Fold => Ok(state.acc.take().expect("fold acc")),
        ListCallbackIntrinsic::FoldRight => state.elem(heap, state.idx - 1),
        _ => state.elem(heap, state.idx),
    }
}

fn finish_state<H: ListVmHeap>(
    state: &mut GenericListCbState<H>,
    heap: &mut H,
) -> Result<H::Val, Error> {
    let op = state.op;
    if state.in_place {
        let list = mem::replace(&mut state.list, H::unit_val());
        return match state.drop_all_mut(heap) {
            Ok(()) => Ok(list),
            Err(err) => {
                let _ = heap.drop_val(list);
                Err(err)
            }
        };
    }
    let acc = state.acc.take();
    let out = mem::take(&mut state.out);
    let out_second = mem::take(&mut state.out_second);
    if let Err(err) = state.drop_all_mut(heap) {
        if let Some(a) = acc {
            let _ = heap.drop_val(a);
        }
        let _ = heap.drop_vals(out);
        let _ = heap.drop_vals(out_second);
        return Err(err);
    }
    match op {
        ListCallbackIntrinsic::Map
        | ListCallbackIntrinsic::MapIndexed
        | ListCallbackIntrinsic::Filter
        | ListCallbackIntrinsic::FilterMap
        | ListCallbackIntrinsic::FlatMap => heap.construct_list(out),
        ListCallbackIntrinsic::Partition => {
            let yes = match heap.construct_list(out) {
                Ok(v) => v,
                Err(err) => {
                    let _ = heap.drop_vals(out_second);
                    return Err(err);
                }
            };
            let no = match heap.construct_list(out_second) {
                Ok(v) => v,
                Err(err) => {
                    let _ = heap.drop_val(yes);
                    return Err(err);
                }
            };
            heap.construct_tuple(vec![yes, no])
        }
        ListCallbackIntrinsic::Find | ListCallbackIntrinsic::FindIndex => heap.construct_none(),
        ListCallbackIntrinsic::Any => Ok(H::bool_val(false)),
        ListCallbackIntrinsic::All => Ok(H::bool_val(true)),
        ListCallbackIntrinsic::Fold | ListCallbackIntrinsic::FoldRight => {
            Ok(acc.expect("fold accumulator"))
        }
    }
}

fn expect_bool<H: ListVmHeap>(
    heap: &mut H,
    state: &mut GenericListCbState<H>,
    val: H::Val,
) -> Result<bool, Error> {
    if let Some(b) = H::as_bool(&val) {
        Ok(b)
    } else {
        let _ = heap.drop_val(val);
        let _ = state.drop_all_mut(heap);
        Err(Error::ExpectedBoolean)
    }
}

fn unpack_option<H: ListVmHeap>(
    heap: &mut H,
    state: &mut GenericListCbState<H>,
    val: H::Val,
) -> Result<Option<H::Val>, Error> {
    match heap.unpack_option(val) {
        Ok(opt) => Ok(opt),
        Err(err) => {
            let _ = state.drop_all_mut(heap);
            Err(err)
        }
    }
}
