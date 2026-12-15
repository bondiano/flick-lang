//! Tier-neutral continuation state machine for `Intrinsic::ListCallback`.
//!
//! Keeps the input backing list/slice/tuple alive in `self.list` and indexes
//! elements in place in O(1) per element without copying the input vector up
//! front, supporting early exit (`Find`, `FindIndex`, `Any`, `All`), exact
//! left-to-right and right-to-left traversal, effects, errors, and zero-leak
//! unwinding.

use std::{mem, slice};

use flick_core::ir::memory::ListCallbackIntrinsic;

use super::list_cb_step::{advance_element, empty_result, next_direct_step, next_step};
use super::{Data, Error, Fuel, Heap, ObjectId, Value, charge, tagged_boundary};

/// Next control action requested of the driving VM tier.
#[derive(Debug)]
pub enum ListCbStep {
    /// Callback iteration completed with an owned result value.
    Return(Value),
    /// Invoke `callee(arg)` on the VM frame stack and resume via [`resume_list_cb`].
    Call {
        callee: Value,
        arg: Value,
        state: Box<ListCbState>,
    },
}

/// Next control action when invoking a unary or fused 2-arg callback in place.
#[derive(Debug)]
pub enum DirectCbStep {
    /// Iteration completed with an owned result value.
    Return(Value),
    /// Invoke the cached unary closure with `arg` (mutating `ListCbState` in place).
    Call1 { arg: Value },
    /// Invoke the cached direct binary entry with `(arg0, arg1)` in place.
    Call2 { arg0: Value, arg1: Value },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum CallStage {
    First,
    Second,
}

/// Resumable state owned by a VM frame continuation for `Intrinsic::ListCallback`.
#[derive(Debug)]
pub struct ListCbState {
    pub(super) op: ListCallbackIntrinsic,
    pub(super) cb: Value,
    pub(super) list: Value,
    pub(super) backing: ObjectId,
    pub(super) offset: usize,
    pub(super) len: usize,
    pub(super) idx: usize,
    pub(super) acc: Option<Value>,
    pub(super) out: Vec<Value>,
    pub(super) out_second: Vec<Value>,
    pub(super) call: CallStage,
    pub(super) direct_entry: Option<(usize, bool)>,
}

impl ListCbState {
    /// Returns the cached `(code_id, has_captures)` entry when direct frame reuse is enabled.
    #[must_use]
    pub const fn direct_entry(&self) -> Option<(usize, bool)> {
        self.direct_entry
    }

    /// Records the cached direct closure entry for subsequent callback invocations.
    pub fn set_direct_entry(&mut self, code: usize, has_captures: bool) {
        self.direct_entry = Some((code, has_captures));
    }

    /// Borrows the original callback closure kept alive by this state.
    #[must_use]
    pub const fn cb_value(&self) -> &Value {
        &self.cb
    }

    /// Returns `true` when the next callback transition starts an element (stage 1).
    #[must_use]
    pub const fn is_first_stage(&self) -> bool {
        matches!(self.call, CallStage::First)
    }

    /// Returns `true` when the callback takes two curried arguments.
    #[must_use]
    pub const fn is_binary_callback(&self) -> bool {
        self.op.callback_arity() == 2
    }

    /// Transitions a binary operation from curried stage 1 directly into calling
    /// `f(arg0, arg1)`, returning the second argument.
    pub fn advance_to_second_arg(&mut self, heap: &mut Heap) -> Result<Value, Error> {
        if self.call != CallStage::First || !self.is_binary_callback() {
            return Err(Error::UnsupportedPrimitive(
                "list callback second-stage requested out of order".into(),
            ));
        }
        self.call = CallStage::Second;
        match self.op {
            ListCallbackIntrinsic::MapIndexed | ListCallbackIntrinsic::Fold => {
                self.elem_dup(heap, self.idx)
            }
            ListCallbackIntrinsic::FoldRight => Ok(self.acc.take().expect("fold_right acc")),
            _ => unreachable!("verified binary callback"),
        }
    }

    /// Transfers all owned heap roots kept alive by this state into `roots` for
    /// error, exception, effect-discard, or interruption unwinding.
    pub fn drain_roots(self, roots: &mut Vec<Value>) {
        roots.push(self.cb);
        roots.push(self.list);
        if let Some(acc) = self.acc {
            roots.push(acc);
        }
        roots.extend(self.out);
        roots.extend(self.out_second);
    }

    pub(super) fn take_owned_roots(&mut self) -> Vec<Value> {
        let mut roots = Vec::with_capacity(3 + self.out.len() + self.out_second.len());
        roots.push(mem::replace(&mut self.cb, Value::Unit));
        roots.push(mem::replace(&mut self.list, Value::Unit));
        if let Some(acc) = self.acc.take() {
            roots.push(acc);
        }
        roots.append(&mut self.out);
        roots.append(&mut self.out_second);
        roots
    }

    pub(super) fn drop_all_mut(&mut self, heap: &mut Heap) -> Result<(), Error> {
        let roots = self.take_owned_roots();
        heap.drop_values(roots)
    }

    pub(super) fn drop_all(mut self, heap: &mut Heap) -> Result<(), Error> {
        self.drop_all_mut(heap)
    }

    pub(super) fn elem_dup(&self, heap: &mut Heap, index: usize) -> Result<Value, Error> {
        let rep = {
            let Data::Tagged { fields, .. } = &heap.object(self.backing)?.data else {
                return Err(Error::PatternKind("list"));
            };
            fields[self.offset + index].representation()
        };
        heap.dup(&rep)
    }

    /// Resumes `self` in place after a cached unary or binary direct callback returns.
    pub fn resume_direct_in_place(
        &mut self,
        heap: &mut Heap,
        returned: Value,
        fuel: Fuel<'_>,
    ) -> Result<DirectCbStep, Error> {
        if let Err(err) = charge(fuel, 1) {
            let _ = heap.drop_value(returned);
            let _ = self.drop_all_mut(heap);
            return Err(err);
        }
        if let Some(result) = advance_element(self, heap, returned, fuel)? {
            return Ok(DirectCbStep::Return(result));
        }
        next_direct_step(self, heap)
    }
}

/// Begins `ListCallbackIntrinsic`, consuming owned operands (`[cb, list]` or `[cb, init, list]`).
pub fn start_list_cb(
    heap: &mut Heap,
    op: ListCallbackIntrinsic,
    cb: Value,
    acc: Option<Value>,
    list: Value,
    fuel: Fuel<'_>,
) -> Result<ListCbStep, Error> {
    let drop_inputs = |heap: &mut Heap, cb: Value, acc: Option<Value>, list: Value| {
        let mut roots = Vec::with_capacity(3);
        roots.push(cb);
        roots.push(list);
        if let Some(a) = acc {
            roots.push(a);
        }
        let _ = heap.drop_values(roots);
    };
    if let Err(err) = heap.admit_values(slice::from_ref(&cb)) {
        drop_inputs(heap, cb, acc, list);
        return Err(err);
    }
    if let Some(ref acc_val) = acc
        && let Err(err) = heap.admit_values(slice::from_ref(acc_val))
    {
        drop_inputs(heap, cb, acc, list);
        return Err(err);
    }
    if let Err(err) = heap.admit_values(slice::from_ref(&list)) {
        drop_inputs(heap, cb, acc, list);
        return Err(err);
    }

    let allow_tuple = matches!(
        op,
        ListCallbackIntrinsic::Any | ListCallbackIntrinsic::FlatMap
    );
    let list = if allow_tuple && matches!(list, Value::Aggregate { .. }) {
        match normalize_aggregate_tuple(heap, list) {
            Ok(v) => v,
            Err(err) => {
                if let Some(a) = acc {
                    let _ = heap.drop_values(vec![cb, a]);
                } else {
                    let _ = heap.drop_value(cb);
                }
                return Err(err);
            }
        }
    } else {
        list
    };

    let (backing, offset, len) = match list_or_tuple_view(heap, &list, allow_tuple) {
        Ok(view) => view,
        Err(err) => {
            drop_inputs(heap, cb, acc, list);
            return Err(err);
        }
    };
    if let Err(err) = charge(fuel, 1) {
        drop_inputs(heap, cb, acc, list);
        return Err(err);
    }
    if len == 0 {
        if let Err(err) = heap.drop_values(vec![cb, list]) {
            if let Some(a) = acc {
                let _ = heap.drop_value(a);
            }
            return Err(err);
        }
        return empty_result(heap, op, acc).map(ListCbStep::Return);
    }

    let out = if op == ListCallbackIntrinsic::MapIndexed {
        Vec::with_capacity(len)
    } else {
        Vec::new()
    };
    let idx = if op == ListCallbackIntrinsic::FoldRight {
        len
    } else {
        0
    };
    let mut state = Box::new(ListCbState {
        op,
        cb,
        list,
        backing,
        offset,
        len,
        idx,
        acc,
        out,
        out_second: Vec::new(),
        call: CallStage::First,
        direct_entry: None,
    });
    next_step(state.as_mut(), heap).map(|step| match step {
        StepOrDone::Done(val) => ListCbStep::Return(val),
        StepOrDone::Call { callee, arg } => ListCbStep::Call { callee, arg, state },
    })
}

/// Resumes `state` after a curried or unary VM callback call returns `returned`.
pub fn resume_list_cb(
    mut state: ListCbState,
    heap: &mut Heap,
    returned: Value,
    fuel: Fuel<'_>,
) -> Result<ListCbStep, Error> {
    if let Err(err) = charge(fuel, 1) {
        let _ = heap.drop_value(returned);
        let _ = state.drop_all(heap);
        return Err(err);
    }
    if state.is_binary_callback() && state.call == CallStage::First {
        let second_arg = match state.op {
            ListCallbackIntrinsic::MapIndexed | ListCallbackIntrinsic::Fold => {
                match state.elem_dup(heap, state.idx) {
                    Ok(arg) => arg,
                    Err(err) => {
                        let _ = heap.drop_value(returned);
                        let _ = state.drop_all(heap);
                        return Err(err);
                    }
                }
            }
            ListCallbackIntrinsic::FoldRight => state.acc.take().expect("fold_right acc"),
            _ => unreachable!("verified binary callback"),
        };
        state.call = CallStage::Second;
        return Ok(ListCbStep::Call {
            callee: returned,
            arg: second_arg,
            state: Box::new(state),
        });
    }

    if let Some(result) = advance_element(&mut state, heap, returned, fuel)? {
        return Ok(ListCbStep::Return(result));
    }
    match next_step(&mut state, heap)? {
        StepOrDone::Done(val) => Ok(ListCbStep::Return(val)),
        StepOrDone::Call { callee, arg } => Ok(ListCbStep::Call {
            callee,
            arg,
            state: Box::new(state),
        }),
    }
}

pub(super) enum StepOrDone {
    Done(Value),
    Call { callee: Value, arg: Value },
}

pub(super) fn list_or_tuple_view(
    heap: &Heap,
    value: &Value,
    allow_tuple: bool,
) -> Result<(ObjectId, usize, usize), Error> {
    match heap.list_view(value) {
        Ok(view) => Ok(view),
        Err(Error::PatternKind("list")) if allow_tuple => {
            let Value::Object(token) = value else {
                return Err(Error::PatternKind("list"));
            };
            let Data::Tagged {
                tag,
                ordinary_fields,
                fields,
                ..
            } = &heap.object(token.id())?.data
            else {
                return Err(Error::PatternKind("list"));
            };
            if tag != "$tuple" {
                return Err(Error::PatternKind("list"));
            }
            tagged_boundary(tag, *ordinary_fields, fields.len())?;
            Ok((token.id(), 0, fields.len()))
        }
        Err(err) => Err(err),
    }
}

fn normalize_aggregate_tuple(heap: &mut Heap, val: Value) -> Result<Value, Error> {
    let Value::Aggregate {
        tag,
        ordinary_fields,
        fields,
    } = val
    else {
        return Ok(val);
    };
    if tag != "$tuple" {
        let _ = heap.drop_values(fields);
        return Err(Error::PatternKind("list"));
    }
    tagged_boundary(&tag, ordinary_fields, fields.len())?;
    heap.construct("$list", fields)
}

#[cfg(test)]
#[path = "list_cb_tests.rs"]
mod tests;
