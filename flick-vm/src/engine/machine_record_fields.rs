//! Guarded record slots and execution-local caches for open record reads.

use crate::record_shapes::{RecordReadCache, RecordShapeConfig};
use crate::reference::{Data, Error, Value};

use super::machine::Machine;
use super::profile::EngineMetrics;

#[derive(Clone, Copy)]
struct Entry {
    shape: u64,
    slot: usize,
}

const VACANT: Entry = Entry {
    shape: 0,
    slot: usize::MAX,
};

#[derive(Default)]
pub(super) struct Sites<const N: usize> {
    sites: Vec<Option<Box<[Entry; N]>>>,
}

impl<const N: usize> Sites<N> {
    fn lookup(&self, site: usize, shape: u64) -> Option<usize> {
        self.sites
            .get(site)?
            .as_ref()?
            .iter()
            .find(|entry| entry.shape == shape && entry.slot != VACANT.slot)
            .map(|entry| entry.slot)
    }

    fn insert(&mut self, site: usize, entry: Entry) -> u64 {
        let mut allocations = 0;
        if site >= self.sites.len() {
            allocations += u64::from(site >= self.sites.capacity());
            self.sites.resize_with(site + 1, || None);
        }
        let entries = self.sites[site].get_or_insert_with(|| {
            allocations += 1;
            Box::new([VACANT; N])
        });
        // FIFO evicts the oldest distinct layout when a site exceeds its capacity.
        entries.rotate_right(1);
        entries[0] = entry;
        allocations
    }

    fn snapshot(&self, metrics: &mut EngineMetrics) {
        let mut bytes = self.sites.capacity() * size_of::<Option<Box<[Entry; N]>>>();
        let mut entries = 0;
        for site in self.sites.iter().flatten() {
            bytes += size_of::<[Entry; N]>();
            entries += site
                .iter()
                .filter(|entry| entry.slot != VACANT.slot)
                .count();
        }
        metrics.record_cache_entries = entries as u64;
        metrics.record_cache_bytes = bytes as u64;
    }
}

pub(super) enum ReadCaches {
    Off,
    Mono(Sites<1>),
    Poly(Sites<4>),
}

impl ReadCaches {
    pub(super) fn new(mode: RecordReadCache) -> Self {
        match mode {
            RecordReadCache::Off => Self::Off,
            RecordReadCache::Mono => Self::Mono(Sites::default()),
            RecordReadCache::Poly => Self::Poly(Sites::default()),
        }
    }

    fn lookup(&self, site: usize, shape: u64) -> Option<usize> {
        match self {
            Self::Mono(sites) => sites.lookup(site, shape),
            Self::Poly(sites) => sites.lookup(site, shape),
            Self::Off => None,
        }
    }

    fn insert(&mut self, site: usize, entry: Entry) -> u64 {
        match self {
            Self::Mono(sites) => sites.insert(site, entry),
            Self::Poly(sites) => sites.insert(site, entry),
            Self::Off => 0,
        }
    }

    pub(super) fn snapshot(&self, metrics: &mut EngineMetrics) {
        match self {
            Self::Mono(sites) => sites.snapshot(metrics),
            Self::Poly(sites) => sites.snapshot(metrics),
            Self::Off => {}
        }
    }
}

impl Machine<'_, '_> {
    pub(super) fn read_record_slot(
        &mut self,
        object: usize,
        field: &str,
        slot: usize,
    ) -> Result<Value, Error> {
        let receiver = self.peek_value(object)?.representation();
        if let Value::Object(token) = &receiver
            && let Data::Record(fields) = &self.heap.object(token.id)?.data
            && let Some((label, value)) = fields.get(slot)
        {
            if let Some(inst) = self.instrumentation.as_deref_mut() {
                inst.metrics.record_label_comparisons += 1;
            }
            if label == field {
                let value = value.representation();
                self.heap.admit_ordinary(&value)?;
                return self.heap.dup(&value);
            }
        }
        // Records from a host or an image may use a different physical order.
        if let Some(inst) = self.instrumentation.as_deref_mut() {
            inst.metrics.record_slot_fallbacks += 1;
        }
        self.read_record_field(&receiver, field, None)
    }

    pub(super) fn read_record_field(
        &mut self,
        receiver: &Value,
        field: &str,
        site: Option<usize>,
    ) -> Result<Value, Error> {
        if self.heap.record_shape_config() == RecordShapeConfig::Named
            && self.instrumentation.is_none()
        {
            return self.heap.project_named(receiver, field);
        }
        let fields = match receiver {
            Value::Object(token) => match &self.heap.object(token.id)?.data {
                Data::Record(fields) => Some(fields),
                _ => None,
            },
            _ => None,
        };
        let Some(fields) = fields else {
            if let Some(inst) = self.instrumentation.as_deref_mut() {
                inst.metrics.record_name_reads += 1;
            }
            return self.heap.project_named(receiver, field);
        };
        let key = if matches!(self.record_reads, ReadCaches::Off) {
            None
        } else {
            site.zip(fields.shape().map(|shape| shape.id()))
        };
        let mut metrics = self
            .instrumentation
            .as_deref_mut()
            .map(|inst| &mut inst.metrics);
        let cached = key.and_then(|(site, shape)| self.record_reads.lookup(site, shape));
        let slot = if let Some(slot) = cached {
            if let Some(metrics) = metrics {
                metrics.record_cache_hits += 1;
            }
            slot
        } else {
            let slot = if let Some(metrics) = metrics.as_deref_mut() {
                metrics.record_cache_misses += u64::from(key.is_some());
                metrics.record_name_reads += 1;
                fields.lookup_slot_by(|label| {
                    metrics.record_label_comparisons += 1;
                    label == field
                })
            } else {
                fields.lookup_slot(field)
            }
            .ok_or_else(|| Error::MissingNamedField(field.into()))?;
            if let Some((site, shape)) = key {
                let growths = self.record_reads.insert(site, Entry { shape, slot });
                if let Some(metrics) = metrics {
                    metrics.record_cache_allocations += growths;
                }
            }
            slot
        };
        let value = fields
            .canonical_value(slot)
            .expect("slot belongs to this immutable record layout")
            .representation();
        self.heap.admit_ordinary(&value)?;
        self.heap.dup(&value)
    }
}
