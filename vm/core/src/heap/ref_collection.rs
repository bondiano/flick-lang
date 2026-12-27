use std::mem;
use std::sync::Arc;

use super::{CellHandle, Data, Error, Heap, LazyState, ObjectId, Value, push_data_child_refs};
use crate::ref_collection::{RefGraph, unreachable};

impl Heap {
    /// The witness counts handle copies, never the cell storage or its payload.
    /// Raw cells created by low-level callers without a witness stay pinned.
    pub fn allocate_ref(&mut self, execution: usize, contents: Option<Value>) -> (Value, Value) {
        let root = self.allocate(Data::Cell {
            execution,
            contents,
        });
        let id = root.object_id().expect("cell id");
        self.object_mut(id).expect("new cell").ref_handles = Some(Arc::new(()));
        (self.ref_alias(id, execution), root)
    }

    /// Rebuild a handle for a cell already registered by the image or session.
    #[must_use]
    pub fn ref_alias(&self, id: ObjectId, execution: usize) -> Value {
        let witness = self.object(id).ok().and_then(|o| o.ref_handles.clone());
        Value::Cell(CellHandle {
            id,
            execution,
            witness,
        })
    }

    /// Keep a rollback boundary stable until the transaction finishes.
    pub fn pin_refs<'a>(&self, cells: impl IntoIterator<Item = &'a Value>) -> Vec<Arc<()>> {
        cells
            .into_iter()
            .filter_map(|cell| self.object(cell.object_id()?).ok()?.ref_handles.clone())
            .collect()
    }

    pub fn collect_refs(&mut self, cells: &mut Vec<Value>) -> Result<(), Error> {
        if self
            .ref_schedule
            .due(cells.len(), self.live_bytes, self.byte_limit)
        {
            let dead = self.unreachable_refs(cells);
            self.release_refs(cells, &dead)?;
            self.ref_schedule
                .scanned(cells.len(), self.live_bytes, self.byte_limit);
        }
        Ok(())
    }

    /// Only registered cells can be retired by the Ref collector.
    #[must_use]
    pub fn is_tracked_ref(&self, id: ObjectId) -> bool {
        self.object(id).is_ok_and(|obj| obj.ref_handles.is_some())
    }

    /// One flag per arena entry. Non-Ref roots are never candidates.
    #[must_use]
    pub fn unreachable_refs(&self, cells: &[Value]) -> Vec<bool> {
        let roots: Vec<_> = cells
            .iter()
            .map(|root| {
                let id = root.object_id()?;
                self.is_tracked_ref(id).then_some(id.index)
            })
            .collect();
        unreachable(self, &roots, &[])
    }

    /// Detach the entire batch before releasing any token. This also keeps
    /// reclamation compatible with the ordinary deferred-drop queue.
    pub fn release_refs(&mut self, cells: &mut Vec<Value>, dead: &[bool]) -> Result<(), Error> {
        assert_eq!(dead.len(), cells.len());
        let mut detached = Vec::new();
        for (root, &remove) in cells.iter().zip(dead) {
            if remove {
                self.detach_mutable_root(
                    root.object_id().ok_or(Error::ExpectedCell)?,
                    &mut detached,
                )?;
            }
        }
        let mut flags = dead.iter();
        cells.retain_mut(|root| {
            if *flags.next().expect("one flag per root") {
                detached.push(mem::replace(root, Value::Unit));
                return false;
            }
            true
        });
        self.drop_values(detached)
    }
}

impl ObjectId {
    /// The [`RefGraph`] key of the object.
    pub(crate) const fn key(self) -> usize {
        self.index
    }
}

impl Heap {
    /// The object a [`RefGraph`] key names.
    pub(crate) fn id_of_key(&self, key: usize) -> ObjectId {
        ObjectId {
            heap: self.identity,
            index: key,
            generation: self.objects[key].generation,
        }
    }
}

impl RefGraph for Heap {
    fn owners(&self, key: usize) -> usize {
        let object = self.objects[key].object.as_ref().expect("live object");
        // The extra Arc held by the cell itself is not a language handle.
        object.references
            + object
                .ref_handles
                .as_ref()
                .map_or(0, |w| Arc::strong_count(w) - 1)
    }

    fn children(&self, key: usize, edges: &mut Vec<usize>) {
        let data = &self.objects[key].object.as_ref().expect("live object").data;
        let mut values = Vec::new();
        push_data_child_refs(data, &mut values);
        if let Data::Lazy {
            state: Some(LazyState::DoneCause(cause)),
            ..
        } = data
        {
            edges.push(cause.object_id().index);
        }
        while let Some(value) = values.pop() {
            let id = match value {
                Value::Aggregate { fields, .. } => {
                    values.extend(fields.iter());
                    continue;
                }
                Value::Object(token) => token.id,
                Value::Cell(cell) if cell.witness.is_some() => cell.id,
                _ => continue,
            };
            if self.object(id).is_ok() {
                edges.push(id.index);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Data, Error, Heap, Value};

    #[test]
    fn shared_payload_and_duplicate_edges_keep_a_cycle_alive_only_while_reachable()
    -> Result<(), Error> {
        let mut heap = Heap::new();
        heap.set_drop_budget(Some(1));
        let (handle, root) = heap.allocate_ref(7, Some(Value::Unit));
        let id = root.object_id().expect("cell id");
        let other = heap.dup(&handle)?;
        let payload = heap.construct("Pair", vec![handle, other])?;
        let alias = heap.dup(&payload)?;
        let mut cells = vec![root];
        let Data::Cell { contents, .. } = &mut heap.object_mut(id)?.data else {
            unreachable!()
        };
        *contents = Some(payload);
        assert_eq!(heap.unreachable_refs(&cells), [false]);
        heap.drop_value(alias)?;
        let pins = heap.pin_refs(&cells);
        assert_eq!(heap.unreachable_refs(&cells), [false]);
        drop(pins);
        let dead = heap.unreachable_refs(&cells);
        assert_eq!(dead, [true]);
        heap.release_refs(&mut cells, &dead)?;
        heap.drain_all_drops()?;
        assert!(cells.is_empty());
        assert!(heap.object(id).is_err());
        assert_eq!(heap.finish()?.cells_freed, 1);
        Ok(())
    }

    #[test]
    fn nested_aggregate_handles_and_untracked_roots_are_not_lost() -> Result<(), Error> {
        let mut heap = Heap::new();
        let (handle, root) = heap.allocate_ref(3, Some(Value::Int(17)));
        let raw = heap.allocate(Data::Cell {
            execution: 3,
            contents: Some(Value::Unit),
        });
        let value = Value::Aggregate {
            tag: "Wrap".into(),
            ordinary_fields: 1,
            fields: vec![handle],
        };
        let (owner, outer) = heap.allocate_ref(3, Some(value));
        let mut cells = vec![raw, root, outer];
        assert_eq!(heap.unreachable_refs(&cells), [false, false, false]);
        heap.drop_value(owner)?;
        let dead = heap.unreachable_refs(&cells);
        assert_eq!(dead, [false, true, true]);
        heap.release_refs(&mut cells, &dead)?;
        assert_eq!(cells.len(), 1);
        heap.drop_values(cells)?;
        assert_eq!(heap.finish()?.cells_freed, 3);
        Ok(())
    }
}
