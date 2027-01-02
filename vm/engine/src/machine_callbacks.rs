//! The calls that `List` functions make to the functions they are given.
//!
//! A callback that native code covers is called from here until the list is at its
//! end. Another one gets a frame, whose end comes back here.

use std::mem;

use flick_vm_core::Error;
use flick_vm_core::flat::FlatVal;
use flick_vm_stdlib::{FlatDirectCbStep, FlatDirectSortStep, FuelCounter};

use super::machine::{End, Machine};
#[cfg(feature = "wasm-region-emit")]
use super::machine_native_region::RegionResult;

/// The function that a callback runs, and what each call of it gets first.
#[derive(Clone, Copy)]
pub(super) struct Callback {
    pub(super) code: usize,
    pub(super) closure: FlatVal,
    pub(super) first: First,
}

#[derive(Clone, Copy)]
pub(super) enum First {
    Closure,
    Captures,
    Nothing,
}

impl First {
    pub(super) const fn of_binary(has_captures: bool) -> Self {
        if has_captures {
            Self::Captures
        } else {
            Self::Nothing
        }
    }
}

impl Machine<'_, '_> {
    /// Goes on with the list of `end` after a call returned `returned`.
    pub(super) fn resume_callbacks(
        &mut self,
        callback: Callback,
        mut end: End,
        returned: FlatVal,
    ) -> Result<(), Error> {
        let step = self.next_callback(&mut end, returned)?;
        if let End::ListCb { state, .. } = &mut end
            && let FlatDirectCbStep::Call2 { arg0, arg1 } = &step
            && !self.has_native_region_for(callback.code)
            && let Some(capture) = state.take_kept_capture()
        {
            return self.push_call(callback.code, [capture, *arg0, *arg1], end);
        }
        self.run_callbacks(callback, end, step)
    }

    /// Makes the calls from `step` on.
    pub(super) fn run_callbacks(
        &mut self,
        callback: Callback,
        mut end: End,
        mut step: FlatDirectCbStep,
    ) -> Result<(), Error> {
        let mut args = Vec::new();
        let mut kept = None;
        loop {
            let (first, second) = match step {
                FlatDirectCbStep::Return(value) => {
                    self.heap.drop_values(args)?;
                    let (End::ListCb { dst, .. } | End::ListSort { dst, .. }) = end else {
                        unreachable!("the end of a callback");
                    };
                    return self.store_value(dst, value);
                }
                FlatDirectCbStep::Call1 { arg } => (arg, None),
                FlatDirectCbStep::Call2 { arg0, arg1 } => (arg0, Some(arg1)),
            };
            let kept = match kept {
                Some(kept) => kept,
                None => match self.first_args(callback) {
                    Ok(first) => {
                        args = first;
                        *kept.insert(args.len())
                    }
                    Err(error) => {
                        let mut roots = vec![first];
                        roots.extend(second);
                        self.drain_end_roots(end, &mut roots);
                        let _ = self.heap.drop_values(roots);
                        return Err(error);
                    }
                },
            };
            args.push(first);
            args.extend(second);
            let Some((returned, after)) = self.call_back(callback.code, &mut args, kept, end)?
            else {
                return Ok(());
            };
            end = after;
            step = match self.next_callback(&mut end, returned) {
                Ok(step) => step,
                Err(error) => {
                    let _ = self.heap.drop_values(args);
                    return Err(error);
                }
            };
        }
    }

    fn first_args(&mut self, callback: Callback) -> Result<Vec<FlatVal>, Error> {
        match callback.first {
            First::Nothing => Ok(Vec::new()),
            First::Closure => Ok(vec![self.heap.dup(callback.closure)?]),
            First::Captures => {
                let captures = self.heap.closure_captures(callback.closure);
                let captures = captures.ok_or_else(|| {
                    Error::UnsupportedPrimitive("a list callback lost its closure".into())
                })?;
                let mut owned = Vec::with_capacity(captures.len() + 2);
                for capture in captures {
                    match self.heap.dup(capture) {
                        Ok(capture) => owned.push(capture),
                        Err(error) => {
                            let _ = self.heap.drop_values(owned);
                            return Err(error);
                        }
                    }
                }
                Ok(owned)
            }
        }
    }

    /// `Some` when native code ran the call: what it returned, and `end`. The first
    /// `kept` of `args` are then still there for the next call.
    #[cfg_attr(
        not(feature = "wasm-region-emit"),
        expect(unused_variables, reason = "no native code")
    )]
    fn call_back(
        &mut self,
        code: usize,
        args: &mut Vec<FlatVal>,
        kept: usize,
        end: End,
    ) -> Result<Option<(FlatVal, End)>, Error> {
        // the next step looks for interruptions and the turns of others
        #[cfg(feature = "wasm-region-emit")]
        if self.has_native_region(code)
            && self.quantum > 0
            && self.pending_handler.is_none()
            && let Some(result) = self.try_run_native_region(code, args, 1)
        {
            let RegionResult::Returned(value) = result else {
                self.finish_native_region(result, mem::take(args), Some(end))?;
                return Ok(None);
            };
            for arg in args.drain(kept..) {
                self.heap.drop_val(arg)?;
            }
            self.collect_refs()?;
            return Ok(Some((value, end)));
        }
        self.push_call(code, mem::take(args), end)?;
        Ok(None)
    }

    fn next_callback(
        &mut self,
        end: &mut End,
        returned: FlatVal,
    ) -> Result<FlatDirectCbStep, Error> {
        let fuel = &mut FuelCounter(&mut self.fuel);
        match end {
            End::ListCb { state, .. } => state.resume_direct_in_place(self.heap, returned, fuel),
            End::ListSort { state, .. } => {
                let step = state.resume_direct_in_place(self.heap, returned, fuel)?;
                Ok(match step {
                    FlatDirectSortStep::Return(value) => FlatDirectCbStep::Return(value),
                    FlatDirectSortStep::Compare { lhs, rhs } => FlatDirectCbStep::Call2 {
                        arg0: lhs,
                        arg1: rhs,
                    },
                })
            }
            _ => unreachable!("the end of a callback"),
        }
    }
}
