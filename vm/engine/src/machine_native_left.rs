//! Frames for the functions that native code left, with its handlers and
//! continuations.

#![cfg(feature = "wasm-region-emit")]

use std::mem;

use flick_vm_core::Error;
use flick_vm_core::flat::FlatVal;
use flick_vm_kernel::kernel_heap_rt::KernelRuntimeHeap;

use super::machine::{
    Activation, CapturedContinuation, CapturedSlot, End, Frame, InstalledOperation, Machine, RegVal,
};
use crate::native::region::heap::left::{LeftFrame, LeftHandler, LeftPart};

impl Machine<'_, '_> {
    /// Puts what a region was in on the stack. The first function gets `end`, or else the
    /// place of the running frame.
    pub(super) fn push_left(
        &mut self,
        parts: Vec<LeftPart>,
        end: Option<End>,
    ) -> Result<(), Error> {
        let end = end.or_else(|| {
            let frame = self.frames.pop()?;
            self.registers.truncate(frame.base);
            Some(frame.end)
        });
        self.push_parts(parts, end).map(|_| ())
    }

    /// Pushes `parts`, the first of which gets `end`, and returns what gets the result of
    /// the next frame.
    fn push_parts(
        &mut self,
        parts: Vec<LeftPart>,
        mut end: Option<End>,
    ) -> Result<Option<End>, Error> {
        for part in parts {
            match part {
                LeftPart::Frame(mut left) => {
                    let next = left.next.take();
                    let end = mem::replace(&mut end, next).expect("a function that waits");
                    self.push_left_frame(left, end)?;
                }
                LeftPart::Handler(handler) => {
                    let activation = self.install_left(handler)?;
                    end = Some(End::Handle {
                        activation,
                        dst: stored(end.as_ref()),
                    });
                }
            }
        }
        Ok(end)
    }

    fn push_left_frame(&mut self, left: LeftFrame, mut end: End) -> Result<(), Error> {
        let mut slots = left.slots;
        if let Some((slot, parts)) = left.continuation {
            let (cont_id, value) = self.capture_left(parts)?;
            slots.push((slot, value));
            // what the arm does not go on with ends when it returns
            end = End::Discontinue {
                cont_id,
                dst: stored(Some(&end)),
            };
        }
        let function = &self.image.functions[left.code];
        let base = self.registers.len();
        if let Some(need) = function.reserve {
            self.reserve_stack(need, self.frames.len(), base);
        }
        self.registers
            .resize_with(base + function.slots, || RegVal::UNINIT);
        for (slot, value) in slots {
            self.registers[base + slot] = value;
        }
        let mut frame = Frame::new(left.code, base, self.current_evidence, end);
        frame.pc = left.pc;
        for var in left.vars {
            frame.push_var(var);
        }
        for iterator in left.iterators {
            frame.push_iterator(iterator);
        }
        self.frames.push(frame);
        Ok(())
    }

    fn install_left(&mut self, handler: LeftHandler) -> Result<usize, Error> {
        let operations = (handler.arms.into_iter())
            .map(|arm| InstalledOperation {
                key: arm.op,
                class: arm.class,
                dicts: 0,
                arity: arm.arity,
                record: arm.record,
                function: arm.closure,
                scalar_arm: self.fold_installed_scalar_arm(arm.class, 0, arm.arity, arm.closure),
                unit_memo: self.init_installed_unit_memo(arm.class, 0, arm.arity, arm.closure),
                place: None,
            })
            .collect();
        let id = self.handler_identity()?;
        let activation = Activation {
            operations,
            ret: handler.ret,
            errors: None,
            owner: self.current_owner,
        };
        self.activations.insert(id, activation);
        self.bump_handler_epoch();
        Ok(id)
    }

    /// Makes a continuation of `parts` and returns its number and its value.
    fn capture_left(&mut self, parts: Vec<LeftPart>) -> Result<(usize, FlatVal), Error> {
        let at = self.frames.len();
        // the slot is that of whatever goes on with it
        let binding = self.push_parts(parts, Some(End::Store(0)))?;
        let captured = CapturedContinuation {
            frames: self.split_frames(at),
            owner: self.current_owner,
            binding: stored(binding.as_ref()),
        };
        let id = self.handler_identity()?;
        self.continuations.insert(
            id,
            CapturedSlot {
                continuation: Some(captured),
                perform_span: None,
            },
        );
        self.bump_handler_epoch();
        Ok((id, self.heap.k_alloc_continuation(self.execution, id)))
    }
}

/// The slot that gets the result of a call with a handler or a continuation.
fn stored(end: Option<&End>) -> usize {
    match end {
        Some(&End::Store(dst)) => dst,
        _ => unreachable!("only a call has a handler or a continuation around it"),
    }
}
