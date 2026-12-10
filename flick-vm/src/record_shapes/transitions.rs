use std::mem::size_of;
use std::sync::Arc;

use super::{RecordShapeStats, canonical_record_key_cmp};
use crate::reference::{Data, Error, Heap, ObjectId, RecordShape, Value};
use crate::stdlib::Accounting;

const MAX_TRANSITIONS: usize = 32;
const MAX_TARGET_BYTES: usize = 8 * 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Edit {
    Add,
    Remove,
}

#[derive(Debug)]
struct Transition {
    source: u64,
    edit: Edit,
    slot: usize,
    target: Arc<RecordShape>,
}

/// FIFO with strong target descriptors so successive transient records can reuse a transition.
#[derive(Debug)]
pub(crate) struct ShapeTransitions {
    entries: Vec<Transition>,
    next: usize,
    hits: u64,
    misses: u64,
    allocations: u64,
}

impl ShapeTransitions {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            next: 0,
            hits: 0,
            misses: 0,
            allocations: 1,
        }
    }

    fn lookup(
        &mut self,
        source: &RecordShape,
        edit: Edit,
        name: &str,
    ) -> Option<(Arc<RecordShape>, usize)> {
        for entry in &self.entries {
            if entry.source == source.id() && entry.edit == edit {
                let labels = match edit {
                    Edit::Add => entry.target.labels(),
                    Edit::Remove => source.labels(),
                };
                if labels[entry.slot] == name {
                    self.hits += 1;
                    return Some((Arc::clone(&entry.target), entry.slot));
                }
            }
        }
        self.misses += 1;
        None
    }

    fn remember(&mut self, source: u64, edit: Edit, slot: usize, target: &Arc<RecordShape>) {
        if target.retained_bytes() > MAX_TARGET_BYTES {
            return;
        }
        let entry = Transition {
            source,
            edit,
            slot,
            target: Arc::clone(target),
        };
        if self.entries.len() == MAX_TRANSITIONS {
            self.entries[self.next] = entry;
            self.next = (self.next + 1) % MAX_TRANSITIONS;
        } else {
            if self.entries.len() == self.entries.capacity() {
                self.allocations += 1;
            }
            self.entries.push(entry);
        }
    }

    pub(crate) fn write_stats(&self, stats: &mut RecordShapeStats) {
        stats.transition_cache_entries = self.entries.len();
        stats.transition_cache_bytes =
            size_of::<Self>() + self.entries.capacity() * size_of::<Transition>();
        stats.transition_cache_hits = self.hits;
        stats.transition_cache_misses = self.misses;
        stats.transition_cache_allocations = self.allocations;
    }
}

impl Heap {
    /// Structural add/remove returns a fresh record in canonical presentation order.
    pub(crate) fn edit_record_shape(
        &mut self,
        object: ObjectId,
        source: &Arc<RecordShape>,
        name: &str,
        addition: Option<&Value>,
        fuel: &mut dyn Accounting,
    ) -> Result<Value, Error> {
        let edit = if addition.is_some() {
            Edit::Add
        } else {
            Edit::Remove
        };
        let cached = if self.record_shape_config().cache_transitions() {
            self.shape_transitions
                .get_or_insert_with(|| Box::new(ShapeTransitions::new()))
                .lookup(source, edit, name)
        } else {
            None
        };
        let labels = source.labels();
        let work = labels
            .len()
            .saturating_add(if edit == Edit::Add { 2 } else { 1 });
        let (target, slot) = if let Some((target, slot)) = cached {
            fuel.charge_fuel(work)?;
            (target, Some(slot))
        } else {
            let position = labels.binary_search_by(|label| canonical_record_key_cmp(label, name));
            if edit == Edit::Add && position.is_ok() {
                return Err(Error::DuplicateField(name.to_owned()));
            }
            fuel.charge_fuel(work)?;
            match (edit, position) {
                (Edit::Remove, Err(_)) => (Arc::clone(source), None),
                (Edit::Add, Err(slot)) | (Edit::Remove, Ok(slot)) => {
                    let mut keys = labels.to_vec();
                    match edit {
                        Edit::Add => keys.insert(slot, name.to_owned()),
                        Edit::Remove => {
                            keys.remove(slot);
                        }
                    }
                    let target = self.intern_record_shape(keys);
                    if let Some(cache) = &mut self.shape_transitions {
                        cache.remember(source.id(), edit, slot, &target);
                    }
                    (target, Some(slot))
                }
                (Edit::Add, Ok(_)) => unreachable!("an add to an existing label was rejected"),
            }
        };

        let Data::Record(fields) = &self.object(object)?.data else {
            return Err(Error::ExpectedRecord);
        };
        let values = fields
            .canonical_values()
            .expect("a shape identifies canonical record values");
        let (before, after) = values.split_at(slot.unwrap_or(values.len()));
        let after = if edit == Edit::Remove && slot.is_some() {
            &after[1..]
        } else {
            after
        };
        let mut output: Vec<_> = before
            .iter()
            .chain(addition)
            .chain(after)
            .map(Value::representation)
            .collect();
        for index in 0..output.len() {
            match self.dup(&output[index]) {
                Ok(owned) => output[index] = owned,
                Err(error) => {
                    output.truncate(index);
                    self.drop_values(output)?;
                    return Err(error);
                }
            }
        }
        self.allocate_shaped_record(target, output)
    }
}
