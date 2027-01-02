//! Tier-neutral continuation state machine for `Intrinsic::ListCallback`.
//!
//! Keeps the input backing list/slice/tuple alive in `self.list` and indexes
//! elements in place in O(1) per element without copying the input vector up
//! front, supporting early exit (`Find`, `FindIndex`, `Any`, `All`), exact
//! left-to-right and right-to-left traversal, effects, errors, and zero-leak
//! unwinding.

use std::{mem, slice};

use flick_core::ir::memory::ListCallbackIntrinsic;
use flick_vm_core::flat::{FlatHeap, FlatVal};

use super::list_cb_step::{advance_element, empty_result, next_direct_step, next_step};
use super::list_vm_heap::ListVmHeap;
use super::{Error, Fuel, Heap, charge};

/// Next control action requested of the driving VM tier.
#[derive(Debug)]
pub enum GenericListCbStep<H: ListVmHeap> {
    /// Callback iteration completed with an owned result value.
    Return(H::Val),
    /// Invoke `callee(arg)` on the VM frame stack and resume via [`resume_list_cb_on`].
    Call {
        callee: H::Val,
        arg: H::Val,
        state: Box<GenericListCbState<H>>,
    },
}

pub type ListCbStep = GenericListCbStep<Heap>;
pub type FlatListCbStep = GenericListCbStep<FlatHeap>;

/// Next control action when invoking a unary or fused 2-arg callback in place.
#[derive(Debug)]
pub enum GenericDirectCbStep<H: ListVmHeap> {
    /// Iteration completed with an owned result value.
    Return(H::Val),
    /// Invoke the cached unary closure with `arg` (mutating callback state in place).
    Call1 { arg: H::Val },
    /// Invoke the cached direct binary entry with `(arg0, arg1)` in place.
    Call2 { arg0: H::Val, arg1: H::Val },
}

pub type DirectCbStep = GenericDirectCbStep<Heap>;
pub type FlatDirectCbStep = GenericDirectCbStep<FlatHeap>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum CallStage {
    First,
    Second,
}

/// Resumable state owned by a VM frame continuation for `Intrinsic::ListCallback`.
#[derive(Debug)]
pub struct GenericListCbState<H: ListVmHeap> {
    pub(super) op: ListCallbackIntrinsic,
    pub(super) cb: H::Val,
    pub(super) list: H::Val,
    pub(super) backing: H::Id,
    pub(super) offset: usize,
    pub(super) len: usize,
    pub(super) idx: usize,
    /// Whether a map changes `list` itself, which nothing else has.
    pub(super) in_place: bool,
    pub(super) acc: Option<H::Val>,
    /// The object of an earlier item, for the next one.
    pub(super) spare: H::Val,
    pub(super) out: H::Out,
    pub(super) out_second: H::Out,
    pub(super) call: CallStage,
    pub(super) direct_entry: Option<(usize, bool)>,
    /// An owned list consumed by a lookup, available for the next fold call.
    kept_capture: Option<H::Val>,
}

pub type ListCbState = GenericListCbState<Heap>;
pub type FlatListCbState = GenericListCbState<FlatHeap>;

impl GenericListCbState<FlatHeap> {
    /// Takes ownership only when this list can supply the entire environment
    /// of the next direct call. The closure itself stays rooted throughout.
    #[must_use]
    pub fn keep_list_capture(&mut self, heap: &FlatHeap, list: FlatVal) -> bool {
        if matches!(
            self.op,
            ListCallbackIntrinsic::Fold | ListCallbackIntrinsic::FoldRight
        ) && matches!(self.direct_entry, Some((_, true)))
            && self.kept_capture.is_none()
            && heap.captures_only(self.cb, list)
        {
            self.kept_capture = Some(list);
            return true;
        }
        false
    }

    #[must_use]
    pub const fn has_kept_capture(&self) -> bool {
        self.kept_capture.is_some()
    }

    pub const fn take_kept_capture(&mut self) -> Option<FlatVal> {
        self.kept_capture.take()
    }
}

impl<H: ListVmHeap> GenericListCbState<H> {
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
    pub const fn cb_value(&self) -> &H::Val {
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
    pub fn advance_to_second_arg(&mut self, heap: &mut H) -> Result<H::Val, Error> {
        if self.call != CallStage::First || !self.is_binary_callback() {
            return Err(Error::UnsupportedPrimitive(
                "list callback second-stage requested out of order".into(),
            ));
        }
        self.call = CallStage::Second;
        match self.op {
            ListCallbackIntrinsic::MapIndexed | ListCallbackIntrinsic::Fold => {
                self.elem(heap, self.idx)
            }
            ListCallbackIntrinsic::FoldRight => Ok(self.acc.take().expect("fold_right acc")),
            _ => unreachable!("verified binary callback"),
        }
    }

    /// Transfers all owned heap roots kept alive by this state into `roots` for
    /// error, exception, effect-discard, or interruption unwinding.
    pub fn drain_roots(mut self, roots: &mut Vec<H::Val>) {
        self.take_owned_roots(roots);
    }

    fn take_owned_roots(&mut self, roots: &mut Vec<H::Val>) {
        for root in [&mut self.cb, &mut self.list, &mut self.spare] {
            roots.push(mem::replace(root, H::unit_val()));
        }
        roots.extend(self.acc.take());
        roots.extend(self.kept_capture.take());
        H::drain_out(&mut self.out, roots);
        H::drain_out(&mut self.out_second, roots);
    }

    pub(super) fn drop_all_mut(&mut self, heap: &mut H) -> Result<(), Error> {
        let mut roots = Vec::with_capacity(4);
        self.take_owned_roots(&mut roots);
        heap.drop_vals(roots)
    }

    pub(super) fn drop_all(mut self, heap: &mut H) -> Result<(), Error> {
        self.drop_all_mut(heap)
    }

    /// The item at `index`, which the list keeps unless a map changes it in place.
    pub(super) fn elem(&mut self, heap: &mut H, index: usize) -> Result<H::Val, Error> {
        if self.in_place {
            return heap.take_item(&self.list, index, &mut self.spare);
        }
        heap.elem_dup(self.backing, self.offset + index, &mut self.spare)
    }

    /// Resumes `self` in place after a cached unary or binary direct callback returns.
    pub fn resume_direct_in_place(
        &mut self,
        heap: &mut H,
        returned: H::Val,
        fuel: Fuel<'_>,
    ) -> Result<GenericDirectCbStep<H>, Error> {
        if let Err(err) = charge(fuel, 1) {
            let _ = heap.drop_val(returned);
            let _ = self.drop_all_mut(heap);
            return Err(err);
        }
        if let Some(result) = advance_element(self, heap, returned, fuel)? {
            return Ok(GenericDirectCbStep::Return(result));
        }
        next_direct_step(self, heap)
    }
}

/// Begins `ListCallbackIntrinsic` on Reference `Heap`, consuming owned operands.
pub fn start_list_cb(
    heap: &mut Heap,
    op: ListCallbackIntrinsic,
    cb: super::Value,
    acc: Option<super::Value>,
    list: super::Value,
    fuel: Fuel<'_>,
) -> Result<ListCbStep, Error> {
    start_list_cb_on(heap, op, cb, acc, list, fuel)
}

/// Begins `ListCallbackIntrinsic`, consuming owned operands (`[cb, list]` or `[cb, init, list]`).
pub fn start_list_cb_on<H: ListVmHeap>(
    heap: &mut H,
    op: ListCallbackIntrinsic,
    cb: H::Val,
    acc: Option<H::Val>,
    list: H::Val,
    fuel: Fuel<'_>,
) -> Result<GenericListCbStep<H>, Error> {
    let drop_inputs = |heap: &mut H, cb: H::Val, acc: Option<H::Val>, list: H::Val| {
        let mut roots = Vec::with_capacity(3);
        roots.push(cb);
        roots.push(list);
        if let Some(a) = acc {
            roots.push(a);
        }
        let _ = heap.drop_vals(roots);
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
    let list = match heap.normalize_cb_input(list, allow_tuple) {
        Ok(v) => v,
        Err(err) => {
            if let Some(a) = acc {
                let _ = heap.drop_vals(vec![cb, a]);
            } else {
                let _ = heap.drop_val(cb);
            }
            return Err(err);
        }
    };

    let (backing, offset, len) = match heap.list_or_tuple_view(&list, allow_tuple) {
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
        if let Err(err) = heap.drop_vals(vec![cb, list]) {
            if let Some(a) = acc {
                let _ = heap.drop_val(a);
            }
            return Err(err);
        }
        return empty_result(heap, op, acc).map(GenericListCbStep::Return);
    }

    let is_map = matches!(
        op,
        ListCallbackIntrinsic::Map | ListCallbackIntrinsic::MapIndexed
    );
    let in_place = is_map && heap.is_own_list(&list)?;
    let room = if is_map && !in_place { len } else { 0 };
    let idx = if op == ListCallbackIntrinsic::FoldRight {
        len
    } else {
        0
    };
    let mut state = Box::new(GenericListCbState {
        op,
        cb,
        list,
        backing,
        offset,
        len,
        idx,
        in_place,
        acc,
        spare: H::unit_val(),
        out: H::new_out(room),
        out_second: H::new_out(0),
        call: CallStage::First,
        direct_entry: None,
        kept_capture: None,
    });
    next_step(state.as_mut(), heap).map(|step| match step {
        StepOrDone::Done(val) => GenericListCbStep::Return(val),
        StepOrDone::Call { callee, arg } => GenericListCbStep::Call { callee, arg, state },
    })
}

/// Resumes `state` on Reference `Heap` after a curried or unary VM callback call returns `returned`.
pub fn resume_list_cb(
    state: ListCbState,
    heap: &mut Heap,
    returned: super::Value,
    fuel: Fuel<'_>,
) -> Result<ListCbStep, Error> {
    resume_list_cb_on(state, heap, returned, fuel)
}

/// Resumes `state` after a curried or unary VM callback call returns `returned`.
pub fn resume_list_cb_on<H: ListVmHeap>(
    mut state: GenericListCbState<H>,
    heap: &mut H,
    returned: H::Val,
    fuel: Fuel<'_>,
) -> Result<GenericListCbStep<H>, Error> {
    if let Err(err) = charge(fuel, 1) {
        let _ = heap.drop_val(returned);
        let _ = state.drop_all(heap);
        return Err(err);
    }
    if state.is_binary_callback() && state.call == CallStage::First {
        let second_arg = match state.op {
            ListCallbackIntrinsic::MapIndexed | ListCallbackIntrinsic::Fold => {
                match state.elem(heap, state.idx) {
                    Ok(arg) => arg,
                    Err(err) => {
                        let _ = heap.drop_val(returned);
                        let _ = state.drop_all(heap);
                        return Err(err);
                    }
                }
            }
            ListCallbackIntrinsic::FoldRight => state.acc.take().expect("fold_right acc"),
            _ => unreachable!("verified binary callback"),
        };
        state.call = CallStage::Second;
        return Ok(GenericListCbStep::Call {
            callee: returned,
            arg: second_arg,
            state: Box::new(state),
        });
    }

    if let Some(result) = advance_element(&mut state, heap, returned, fuel)? {
        return Ok(GenericListCbStep::Return(result));
    }
    match next_step(&mut state, heap)? {
        StepOrDone::Done(val) => Ok(GenericListCbStep::Return(val)),
        StepOrDone::Call { callee, arg } => Ok(GenericListCbStep::Call {
            callee,
            arg,
            state: Box::new(state),
        }),
    }
}

pub(super) enum StepOrDone<V> {
    Done(V),
    Call { callee: V, arg: V },
}

#[cfg(test)]
#[path = "list_cb_tests.rs"]
mod tests;
