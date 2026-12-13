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
        let handle = Value::Cell(CellHandle { id, execution: 0 });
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
