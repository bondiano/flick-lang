#[cfg(test)]
mod tests {
    use super::{CellHandle, Data, Error, Heap, Lit, Value};

    #[test]
    fn a_cached_zero_cannot_hide_an_occupied_allocation() {
        let mut heap = Heap::new();
        let value = heap.construct("Live", vec![]).expect("object");
        heap.stats.live_objects = 0;
        assert_eq!(
            heap.finish(),
            Err(Error::LiveCountMismatch {
                tracked: 0,
                actual: 1
            })
        );
        heap.stats.live_objects = 1;
        heap.drop_value(value).expect("explicit release");
        assert!(heap.finish().is_ok());
    }

    #[test]
    fn a_nonowning_cell_handle_does_not_hide_or_release_arena_storage() {
        let mut heap = Heap::new();
        let value = heap
            .literal(&Lit::String("contents".into()))
            .expect("value");
        let root = heap.allocate(Data::Cell {
            execution: 0,
            contents: Some(value),
        });
        let id = root.object_id().expect("root identity");
        let handle = Value::Cell(CellHandle::from_raw(id, 0));
        assert_eq!(heap.finish(), Err(Error::LiveObjects(2)));
        heap.drop_value(handle).expect("nonowning handle release");
        assert_eq!(heap.finish(), Err(Error::LiveObjects(2)));
        let Data::Cell { contents, .. } = &mut heap.object_mut(id).expect("cell allocation").data
        else {
            panic!("cell root");
        };
        let detached = contents.take().expect("strong contents root");
        heap.drop_value(detached).expect("detached value");
        assert_eq!(heap.finish(), Err(Error::LiveObjects(1)));
        heap.drop_value(root).expect("arena owner release");
        let stats = heap.finish().expect("no live storage");
        assert_eq!(stats.cells_allocated, 1);
        assert_eq!(stats.cells_freed, 1);
    }
    #[test]
    fn private_stale_handle_injection_is_rejected() {
        let mut heap = Heap::new();
        let old = heap.construct("Old", vec![]).expect("old");
        // Only private model internals can manufacture this uncounted copy.
        let stale = old.representation();
        let old_id = old.object_id().expect("old id");
        heap.drop_value(old).expect("release old");
        let current = heap.construct("Current", vec![]).expect("new allocation");
        assert_ne!(current.object_id(), Some(old_id));
        assert_eq!(heap.dup(&stale), Err(Error::InvalidObject(old_id)));
        heap.drop_value(current).expect("release current");
        assert!(heap.finish().is_ok());
    }

    #[test]
    fn moving_an_owned_token_out_and_back_does_not_duplicate_it() {
        let mut heap = Heap::new();
        let Value::Object(token) = heap.construct("Value", vec![]).expect("object") else {
            panic!("construct returns an object")
        };
        let value = Value::Object(token);
        assert_eq!(heap.reference_count(&value), Ok(1));
        heap.drop_value(value).expect("original owned token");
        assert!(heap.finish().is_ok());
    }
}

#[cfg(test)]
mod service_tag_tests {
    use super::*;
    #[test]
    fn weak_service_index_retires_exact_last_identity() {
        let mut heap = Heap::new();
        let tag = heap.service_tag("key").expect("tag");
        let id = tag.object_id().expect("identity");
        let alias = heap.dup(&tag).expect("alias");
        assert_eq!(heap.service_tags.get("key"), Some(&id));
        heap.drop_value(tag).expect("release");
        assert_eq!(heap.service_tags.get("key"), Some(&id));
        heap.drop_value(alias).expect("last release");
        assert!(
            heap.service_tags.is_empty(),
            "weak entries are removed, not swept"
        );
        heap.finish().expect("no hidden tag owner");
    }
}

#[cfg(test)]
mod lease_tests {
    use super::*;
    use crate::heap_snap::HeapSnapper;
    use flick_core::ir::memory::Name;

    /// An arena of `execution` 0 with a pool of one slot, leased and in the
    /// hands of the host.
    fn in_flight(heap: &mut Heap) -> (Value, ArenaView, u64) {
        let (id, _, root) = heap.alloc_placed_arena(0, 64).expect("arena");
        let arena = ArenaHandle::from_raw(id, 0);
        let (block, _) = heap.arena_block_mut(0, &arena).expect("open");
        let slot = block.reserve_pool(1, 0, 2, 1).expect("fits");
        assert_eq!(block.pool_acquire(slot, 0), Some(Some(slot)));
        let lease = ArenaView::from_raw(arena, slot);
        let (generation, bytes) = heap.hand_over_lease(&lease).expect("leased");
        assert_eq!(bytes, [0, 0]);
        (root, lease, generation)
    }

    #[test]
    fn a_closed_arena_keeps_its_block_until_the_host_is_done() {
        let mut heap = Heap::new();
        let (root, lease, generation) = in_flight(&mut heap);
        assert_eq!(heap.hand_over_lease(&lease), None, "the host has it");
        heap.detach_mutable_root(lease.arena.id, &mut Vec::new())
            .expect("closed");
        heap.drop_value(root).expect("released");
        let kept = heap.live_bytes();
        assert!(kept >= 64, "{kept} bytes are still charged");
        assert!(!heap.complete_lease(&lease, generation + 1, &[]));
        assert_eq!(heap.live_bytes(), kept);
        assert!(heap.complete_lease(&lease, generation, &[1]));
        assert_eq!(heap.live_bytes(), 0);
        assert!(!heap.complete_lease(&lease, generation, &[1]));
        heap.finish().expect("no hidden arena");
    }

    #[test]
    fn a_lease_of_another_heap_ends_nothing() {
        let (mut old, mut heap) = (Heap::new(), Heap::new());
        let (_, stale, old_generation) = in_flight(&mut old);
        let (_, lease, generation) = in_flight(&mut heap);
        assert_eq!(old_generation, generation);
        assert_eq!(stale.arena.id.index, lease.arena.id.index);
        assert!(!heap.complete_lease(&stale, generation, &[9]));
        assert!(!heap.lease_in_flight(&stale, generation));
        assert!(heap.lease_in_flight(&lease, generation));
    }

    #[test]
    fn a_snapshot_refuses_a_lease_in_the_hands_of_the_host() {
        let mut heap = Heap::new();
        let (_, lease, _) = in_flight(&mut heap);
        let global = Name::new("Main", "lease");
        let refused = HeapSnapper::new(&heap).snapshot_root(&global, &Value::ArenaView(lease));
        assert!(refused.is_err());
    }

    #[test]
    fn objects_left_in_a_flat_heap_are_a_leak_of_the_heap_it_merges_into() {
        let mut heap = Heap::new();
        let mut flat = crate::flat::FlatHeap::new();
        let text = flat.alloc_string("left".into());
        flat.drop_val(text).expect("drop the text");
        heap.merge_flat_heap(&flat);
        heap.finish().expect("nothing is left");

        flat.alloc_string("left".into());
        heap.merge_flat_heap(&flat);
        assert!(heap.finish().is_err());
    }
}
