//! Heap-local weak interning of the canonical label sequence. Shape IDs are never recycled.

use std::collections::hash_map::RandomState;
use std::hash::{BuildHasher, Hash, Hasher};
use std::mem::{self, size_of};
use std::sync::{Arc, Weak};

use crate::record_shapes::{RecordShapeConfig, RecordShapeStats, canonical_record_key_cmp};

use super::{Data, Error, Heap, RecordFields, RecordShape, Value};

#[derive(Debug, Default)]
pub(super) struct ShapePool {
    hash_builder: RandomState,
    // Sorted by hash. A collision still compares the complete label sequence.
    index: Vec<(u64, Weak<RecordShape>)>,
    allocations: u64,
    until_sweep: usize,
}

impl ShapePool {
    fn lookup<'a>(
        &self,
        labels: impl ExactSizeIterator<Item = &'a String> + Clone,
    ) -> (u64, Option<Arc<RecordShape>>) {
        let mut hasher = self.hash_builder.build_hasher();
        labels.len().hash(&mut hasher);
        let comparison = labels.clone();
        for label in labels {
            label.hash(&mut hasher);
        }
        let hash = hasher.finish();
        let start = self.index.partition_point(|(key, _)| *key < hash);
        let shape = self.index[start..]
            .iter()
            .take_while(|(key, _)| *key == hash)
            .filter_map(|(_, weak)| weak.upgrade())
            .find(|shape| shape.labels.iter().eq(comparison.clone()));
        (hash, shape)
    }

    fn insert(&mut self, hash: u64, labels: Vec<String>) -> Arc<RecordShape> {
        if self.until_sweep == 0 {
            self.index.retain(|(_, entry)| entry.strong_count() != 0);
            if self.index.capacity() > self.index.len().saturating_mul(4).max(64) {
                self.index.shrink_to_fit();
            }
            self.until_sweep = self.index.len().max(64);
        }
        self.until_sweep -= 1;
        self.allocations = self
            .allocations
            .checked_add(1)
            .expect("fewer than u64::MAX allocated record shapes in one heap");
        let bytes = size_of::<RecordShape>()
            + 2 * size_of::<usize>()
            + labels.len() * size_of::<String>()
            + labels.iter().map(String::capacity).sum::<usize>();
        let shape = Arc::new(RecordShape {
            id: self.allocations,
            labels: labels.into_boxed_slice(),
            bytes,
        });
        let index = self.index.partition_point(|(key, _)| *key < hash);
        self.index.insert(index, (hash, Arc::downgrade(&shape)));
        shape
    }

    fn write_stats(&self, stats: &mut RecordShapeStats) {
        // Requested allocation sizes, excluding allocator-specific headers and rounding.
        let shell_bytes = size_of::<RecordShape>() + 2 * size_of::<usize>();
        stats.descriptor_allocations = self.allocations;
        stats.interner_bytes =
            size_of::<Self>() + self.index.capacity() * size_of::<(u64, Weak<RecordShape>)>();
        for (_, weak) in &self.index {
            if let Some(shape) = weak.upgrade() {
                stats.descriptor_bytes += shape.retained_bytes();
            } else {
                stats.interner_bytes += shell_bytes;
            }
        }
    }

    fn share(&mut self, mut fields: Vec<(String, Value)>) -> RecordFields {
        let mut order = Box::default();
        if !fields
            .windows(2)
            .all(|pair| canonical_record_key_cmp(&pair[0].0, &pair[1].0).is_lt())
        {
            let mut indices: Vec<_> = (0..fields.len()).collect();
            let n = indices.len();
            let mut gap = 1usize;
            while gap < n / 3 {
                gap = gap * 3 + 1;
            }
            while gap > 0 {
                for i in gap..n {
                    let mut j = i;
                    while j >= gap
                        && canonical_record_key_cmp(
                            &fields[indices[j - gap]].0,
                            &fields[indices[j]].0,
                        )
                        .is_gt()
                    {
                        indices.swap(j - gap, j);
                        j -= gap;
                    }
                }
                gap /= 3;
            }
            // Some unchecked host/image paths can supply duplicate names. Preserve their existing lookup semantics.
            if indices
                .windows(2)
                .any(|pair| fields[pair[0]].0 == fields[pair[1]].0)
            {
                return RecordFields::Named(fields);
            }
            order = vec![0; fields.len()].into_boxed_slice();
            fields = indices
                .into_iter()
                .enumerate()
                .map(|(slot, input)| {
                    order[input] = slot;
                    mem::replace(&mut fields[input], (String::new(), Value::Unit))
                })
                .collect();
        }
        let (hash, found) = self.lookup(fields.iter().map(|(label, _)| label));
        let (shape, values) = if let Some(shape) = found {
            (shape, fields.into_iter().map(|(_, value)| value).collect())
        } else {
            let (labels, values) = fields.into_iter().unzip();
            (self.insert(hash, labels), values)
        };
        RecordFields::Shared {
            shape,
            values,
            order,
        }
    }
}

impl Heap {
    /// Creates a heap with the selected record storage and the Engine lookup policy.
    pub fn with_record_shapes(config: RecordShapeConfig) -> Self {
        let mut heap = Self::new();
        heap.record_shape_config = config;
        if config != RecordShapeConfig::Named {
            heap.shape_pool = Some(Box::default());
        }
        heap
    }

    /// Returns the record policy selected when this heap was created.
    pub fn record_shape_config(&self) -> RecordShapeConfig {
        self.record_shape_config
    }

    /// Returns the current descriptor and cache allocation statistics for this heap.
    pub fn record_shape_stats(&self) -> RecordShapeStats {
        let mut stats = RecordShapeStats::default();
        for object in self.objects.iter().filter_map(|slot| slot.object.as_ref()) {
            if let Data::Record(fields) = &object.data {
                let (bytes, buffers) = fields.storage();
                stats.record_storage_bytes += bytes;
                stats.record_storage_buffers += buffers;
            }
        }
        if let Some(pool) = &self.shape_pool {
            pool.write_stats(&mut stats);
        }
        if let Some(transitions) = &self.shape_transitions {
            transitions.write_stats(&mut stats);
        }
        stats
    }

    pub fn record_data(&mut self, fields: Vec<(String, Value)>) -> Data {
        let fields = match &mut self.shape_pool {
            Some(pool) if cfg!(feature = "record-shapes") => pool.share(fields),
            _ => RecordFields::Named(fields),
        };
        Data::Record(fields)
    }

    pub fn allocate_record(&mut self, fields: Vec<(String, Value)>) -> Value {
        let data = self.record_data(fields);
        self.allocate(data)
    }

    /// `labels` must already be distinct and in canonical descriptor order.
    pub fn intern_record_shape(&mut self, labels: Vec<String>) -> Arc<RecordShape> {
        let pool = self
            .shape_pool
            .as_deref_mut()
            .expect("shape transitions require a configured shape pool");
        let (hash, found) = pool.lookup(labels.iter());
        found.unwrap_or_else(|| pool.insert(hash, labels))
    }

    /// Takes owned values in canonical slot order for a compiler- or primitive-validated shape.
    pub fn allocate_shaped_record(
        &mut self,
        shape: Arc<RecordShape>,
        values: Vec<Value>,
    ) -> Result<Value, Error> {
        debug_assert_eq!(
            shape.labels.len(),
            values.len(),
            "one owned value per shape label"
        );
        self.ensure_owned(values.iter())?;
        if let Err(error) = self.admit_values(values.iter()) {
            self.drop_values(values)?;
            return Err(error);
        }
        self.try_allocate(Data::Record(RecordFields::Shared {
            shape,
            values,
            order: Box::default(),
        }))
    }
}
