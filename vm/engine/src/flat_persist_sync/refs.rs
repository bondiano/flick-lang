//! A paused flat stack is invisible to the session heap. Retain its live
//! cells there, without making every transient mirror a permanent root.

use flick_vm_core::flat::{FlatVal, OBJ_CELL, word0_kind};
use flick_vm_core::{Error, Heap, Value};
use flick_vm_stdlib::session_types::SessionPersistentState;

use super::{Machine, PersistSync};

impl PersistSync {
    pub(super) fn collect_synced_refs(
        &mut self,
        cold: &mut Heap,
        machine: &mut Machine<'_, '_>,
        persistent: &mut SessionPersistentState,
    ) -> Result<(), Error> {
        let n = self.synced_cells;
        // An unsuccessful import may have restored only a partial prefix.
        if n == 0 || persistent.cells.len() != n || machine.cells.len() != n {
            return Ok(());
        }
        let pins = machine.host_ref_pins();
        let local_dead = machine.heap.unreachable_refs(&machine.cells, &pins);
        self.suspended_refs = cold.pin_refs(
            persistent
                .cells
                .iter()
                .zip(&local_dead)
                .filter_map(|(root, &dead)| (!dead).then_some(root)),
        );

        if self
            .ref_schedule
            .due(n, machine.heap.live_bytes(), machine.heap.byte_limit())
        {
            // sync_out has copied the current contents of every cell. The
            // cold trial now sees both sets of roots, including other tasks.
            let dead = cold.unreachable_refs(&persistent.cells);
            self.release_mirrors(machine, &dead)?;
            cold.release_refs(&mut persistent.cells, &dead)?;
            self.ref_schedule.scanned(
                self.synced_cells,
                machine.heap.live_bytes(),
                machine.heap.byte_limit(),
            );
        }
        Ok(())
    }

    pub(super) fn resume_refs(
        &mut self,
        machine: &mut Machine<'_, '_>,
        persistent: &SessionPersistentState,
    ) -> Result<(), Error> {
        self.suspended_refs.clear();
        // Another task may have collected old mirrors and appended new ones.
        // Match by full cold identity, including generation, never by length.
        let mut next = 0;
        let mut dead = Vec::new();
        for (i, &val) in machine.cells.iter().enumerate() {
            let removed = val.ptr_word_idx().is_some_and(|ptr| {
                word0_kind(machine.heap.word0(ptr)) == OBJ_CELL
                    && self.flat_to_cold_rep.get(&ptr).and_then(Value::object_id)
                        != persistent.cells.get(next).and_then(Value::object_id)
            });
            if removed {
                dead.resize(machine.cells.len(), false);
                dead[i] = true;
            } else {
                next += 1;
            }
        }
        if !dead.is_empty() {
            self.release_mirrors(machine, &dead)?;
        }
        Ok(())
    }

    fn release_mirrors(
        &mut self,
        machine: &mut Machine<'_, '_>,
        dead: &[bool],
    ) -> Result<(), Error> {
        for (&root, &remove) in machine.cells.iter().zip(dead) {
            if remove
                && let Some(ptr) = FlatVal::ptr_word_idx(root)
                && let Some(val) = self.flat_to_cold_rep.remove(&ptr)
                && let Some(id) = val.object_id()
            {
                self.cold_to_flat.remove(&id);
            }
        }
        machine.heap.release_refs(&mut machine.cells, dead)?;
        self.synced_cells = machine.cells.len();
        machine.shared_cells = self.synced_cells;
        Ok(())
    }
}
