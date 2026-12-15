// Coordinator timeout, interrupt, spawn snapshot, and root cleanup via flick_vm_kernel.

impl Machine<'_, '_> {
    fn on_timeout_timer(&mut self, coord_id: usize) -> Result<(), Error> {
        race::on_timeout_timer(self, coord_id)
    }

    fn interrupt_coord_parent(
        &mut self,
        coord_id: usize,
        parent: usize,
        by: u64,
    ) -> Result<(), Error> {
        race::interrupt_coord_parent(self, coord_id, parent, by)
    }

    fn fiber_services_for_spawn(&mut self, fid: usize) -> Result<Vec<Value>, Error> {
        if fid == self.active_fiber {
            return self.snapshot_active_services();
        }
        let caller = self.active_fiber;
        self.switch_to_fiber(fid);
        let res = self.snapshot_active_services();
        self.switch_to_fiber(caller);
        res
    }

    fn fiber_refs_for_spawn(&mut self, fid: usize) -> Result<flick_vm_core::StringMap<Value>, Error> {
        if fid == self.active_fiber {
            return self.snapshot_fiber_refs();
        }
        let caller = self.active_fiber;
        self.switch_to_fiber(fid);
        let res = self.snapshot_fiber_refs();
        self.switch_to_fiber(caller);
        res
    }

    fn fiber_evidence(&self, fid: usize) -> Option<OwnerEvidence> {
        if fid == self.active_fiber {
            self.current_evidence
        } else {
            self.parked_fibers
                .get(&fid)
                .and_then(|c| c.current_evidence)
        }
    }

    fn cleanup_coords_and_groups(&mut self, roots: &mut Vec<Value>) {
        coords_done::cleanup_coords_and_groups(
            self.heap,
            &mut self.deferreds,
            &mut self.cached_cells,
            &mut self.coords,
            &mut self.fiber_groups,
            roots,
        );
    }
}
