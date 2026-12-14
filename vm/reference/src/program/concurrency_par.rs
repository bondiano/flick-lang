// Parallel, race, timeout, Effect.all, Fiber.*_all via flick_vm_kernel::coords.

impl Machine<'_, '_> {
    fn parallel_race_intrinsic(&mut self, op: AsyncIntrinsic, binding: Local) -> Result<(), Error> {
        let mut args = mem::take(&mut self.scratch);
        let res = coords::exec_parallel_race_intrinsic(self, op, &mut args, binding);
        if !args.is_empty() {
            if res.is_ok() {
                self.heap.drop_values(args)?;
            } else {
                self.scratch.extend(args);
            }
        }
        res
    }

    fn exec_fiber_all(&mut self, mode: AllMode, binding: Local) -> Result<(), Error> {
        let list_val = self.scratch.pop().expect("fibers");
        coords::exec_fiber_all(self, mode, list_val, binding)
    }

    fn exec_fiber_interrupt_all(&mut self, by: Option<u64>, binding: Local) -> Result<(), Error> {
        let list_val = self.scratch.pop().expect("fibers");
        coords::exec_fiber_interrupt_all(self, list_val, by, binding)
    }
}
