use std::iter;

use super::{FlatHeap, FlatVal, HEADER_WORDS, OBJ_CELL, object_slots, word0_kind, word0_refcount};
use crate::Error;
use crate::ref_collection::{RefGraph, unreachable};

impl FlatHeap {
    /// Persistent graphs are now owned by a different heap. Break even
    /// reachable flat cycles before discarding the exporting machine.
    pub fn detach_exported_refs(&mut self, cells: &[FlatVal], values: &mut Vec<FlatVal>) {
        for &root in cells {
            if let Some(ptr) = root.ptr_word_idx()
                && word0_kind(self.word0(ptr)) == OBJ_CELL
            {
                let _ = self.detach_cell(root, values);
            }
        }
    }

    /// The arena and every handle already contribute to the flat count.
    /// Uncounted host mirrors and persistent cold aliases are explicit pins.
    #[must_use]
    pub fn unreachable_refs(&self, cells: &[FlatVal], pins: &[FlatVal]) -> Vec<bool> {
        let roots: Vec<_> = cells
            .iter()
            .map(|root| {
                let ptr = root.ptr_word_idx()?;
                (word0_kind(self.word0(ptr)) == OBJ_CELL).then_some(ptr as usize)
            })
            .collect();
        let pins: Vec<_> = pins
            .iter()
            .filter_map(|v| v.ptr_word_idx().map(|p| p as usize))
            .collect();
        unreachable(self, &roots, &pins)
    }

    pub fn release_refs(&mut self, cells: &mut Vec<FlatVal>, dead: &[bool]) -> Result<(), Error> {
        let prefix = cells.len() - dead.len();
        let mut detached = Vec::new();
        for (&root, &remove) in cells[prefix..].iter().zip(dead) {
            if remove {
                self.detach_cell(root, &mut detached)?;
                detached.push(root);
            }
        }
        let mut flags = iter::repeat_n(false, prefix).chain(dead.iter().copied());
        cells.retain(|_| !flags.next().expect("one flag per root"));
        self.drop_values(detached)
    }
}

impl RefGraph for FlatHeap {
    fn owners(&self, key: usize) -> usize {
        word0_refcount(self.word0(u32::try_from(key).expect("flat index"))) as usize
    }

    fn children(&self, key: usize, edges: &mut Vec<usize>) {
        let ptr = u32::try_from(key).expect("flat index");
        let (w0, w1) = (self.word0(ptr), self.word1(ptr));
        let mut visit = |child: FlatVal| {
            if let Some(idx) = child.ptr_word_idx() {
                edges.push(idx as usize);
            }
        };
        // Same physical edges as deferred_drop::release_newest, without
        // decrementing counts or removing any slot from the cold slab.
        for i in 0..object_slots(w0, w1) {
            visit(FlatVal::from_raw(self.words[key + HEADER_WORDS + i]));
        }
        if let Some(obj) = Self::cold_idx_of_header(w0, w1).and_then(|i| self.cold_get(i)) {
            obj.each_child(&mut visit);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Error, FlatHeap, FlatVal};

    #[test]
    fn external_pins_and_shared_prefix_protect_cycles_across_safepoints() -> Result<(), Error> {
        let mut heap = FlatHeap::new();
        heap.set_drop_budget(Some(1));
        let (a, ra) = heap.cell_allocate(1, FlatVal::UNIT);
        let (b, rb) = heap.cell_allocate(1, FlatVal::UNIT);
        heap.cell_write_val(1, ra, b)?;
        heap.cell_write_val(1, rb, a)?;
        let mut cells = vec![ra, rb];
        assert_eq!(heap.unreachable_refs(&cells[1..], &[]), [false]);
        assert_eq!(heap.unreachable_refs(&cells, &[rb]), [false, false]);
        let dead = heap.unreachable_refs(&cells, &[]);
        assert_eq!(dead, [true, true]);
        heap.release_refs(&mut cells, &dead)?;
        heap.drain_all_drops()?;
        assert!(cells.is_empty());
        let stats = heap.finish()?;
        assert_eq!(stats.cells_freed, 2);
        Ok(())
    }
}
