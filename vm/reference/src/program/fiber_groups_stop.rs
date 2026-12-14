// Fiber group stop, join, and child completion helpers via flick_vm_kernel::fiber_groups_stop.

impl Machine<'_, '_> {
    fn stop_fiber_group_for_close(
        &mut self,
        group_id: usize,
        owner: usize,
    ) -> Result<Option<usize>, Error> {
        fiber_groups_stop::stop_fiber_group_for_close(self, group_id, owner)
    }

    fn on_group_child_done(
        &mut self,
        group_id: usize,
        entry_id: usize,
        child_id: usize,
    ) -> Result<(), Error> {
        fiber_groups_stop::on_group_child_done(self, group_id, entry_id, child_id)
    }
}
