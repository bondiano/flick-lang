//! What the buffers of a machine take from the system, noted when a fiber
//! gives way to another and at the end: a buffer keeps the size it grew to.

use std::collections::VecDeque;

use flick_vm_core::MachineBytes;
use flick_vm_core::flat::val::FlatVal;

use super::machine::Machine;
use super::machine_frame::Frame;
use super::machine_state::FiberContext;

const VALUE: usize = size_of::<FlatVal>();

fn buffers(
    frames: &Vec<Frame>,
    registers: &Vec<FlatVal>,
    arguments: &VecDeque<FlatVal>,
    scratch: &Vec<FlatVal>,
) -> MachineBytes {
    MachineBytes {
        frames: frames.capacity() * size_of::<Frame>(),
        registers: registers.capacity() * VALUE,
        arguments: arguments.capacity() * VALUE,
        scratch: scratch.capacity() * VALUE,
        fibers: 0,
    }
}

fn of_fiber(ctx: &FiberContext) -> usize {
    buffers(&ctx.frames, &ctx.registers, &ctx.arguments, &ctx.scratch).sum()
}

impl Machine<'_, '_> {
    /// Notes the buffers of the fiber that runs beside those of the ones that
    /// wait, `waiting` in number.
    pub(super) fn note_storage(&mut self, waiting: usize) {
        let mut now = buffers(
            &self.frames,
            &self.registers,
            &self.arguments,
            &self.scratch,
        );
        now.fibers = *self.heap.waiting_mut() + waiting * size_of::<FiberContext>();
        self.heap.note_machine(now);
    }

    pub(super) fn starts_waiting(&mut self, ctx: &FiberContext) {
        *self.heap.waiting_mut() += of_fiber(ctx);
    }

    pub(super) fn stops_waiting(&mut self, ctx: &FiberContext) {
        self.note_storage(self.parked_fibers.len() + 1);
        let waiting = self.heap.waiting_mut();
        *waiting = waiting.saturating_sub(of_fiber(ctx));
    }
}
