//! Guarded record slots and execution-local caches for open record reads.

use flick_vm_core::Error;
use flick_vm_core::flat::cold::ColdObject;
use flick_vm_core::flat::{
    FieldId, FlatVal, OBJ_FLAG_COLD_PAYLOAD, OBJ_FLAG_REORDERED_RECORD, OBJ_RECORD, ShapeId,
    word0_flags, word0_kind, word1_aux_id,
};
use flick_vm_core::record_shapes::RecordReadCache;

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
        fid: FieldId,
        field: &str,
        slot: usize,
    ) -> Result<FlatVal, Error> {
        let receiver = self.peek_value_rep(object)?;
        if receiver.is_ptr()
            && let Ok(ptr) = self.heap.check_ptr(receiver)
        {
            let w0 = self.heap.word0(ptr);
            if word0_kind(w0) == OBJ_RECORD && (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
                let shape = ShapeId::from_raw(word1_aux_id(self.heap.word1(ptr)));
                if let Some(&label_id) = shape.fields().get(slot) {
                    if let Some(inst) = self.instrumentation.as_deref_mut() {
                        inst.metrics.record_label_comparisons += 1;
                    }
                    if (word0_flags(w0) & OBJ_FLAG_REORDERED_RECORD) == 0 && label_id == fid {
                        let value = self.heap.slot(ptr, slot);
                        self.heap.admit_ordinary(value)?;
                        return self.heap.dup(value);
                    }
                }
            }
        }
        // Records from a host or an image may use a different physical order.
        if let Some(inst) = self.instrumentation.as_deref_mut() {
            inst.metrics.record_slot_fallbacks += 1;
        }
        self.read_record_field(receiver, fid, field, None)
    }

    pub(super) fn read_record_field(
        &mut self,
        receiver: FlatVal,
        fid: FieldId,
        field: &str,
        site: Option<usize>,
    ) -> Result<FlatVal, Error> {
        if self.instrumentation.is_none() && matches!(self.record_reads, ReadCaches::Off) {
            let val = self.heap.record_field_by_id(receiver, fid, None)?;
            self.heap.admit_ordinary(val)?;
            return Ok(val);
        }
        if field == "_tag"
            && let Some(tid) = self.heap.nominal_tag_id_of(receiver)
        {
            if let Some(inst) = self.instrumentation.as_deref_mut() {
                inst.metrics.record_name_reads += 1;
            }
            return Ok(self.heap.alloc_string(tid.as_str().to_owned()));
        }
        let Ok(ptr) = self.heap.check_ptr(receiver) else {
            if let Some(inst) = self.instrumentation.as_deref_mut() {
                inst.metrics.record_name_reads += 1;
            }
            return Err(Error::ExpectedRecord);
        };
        let w0 = self.heap.word0(ptr);
        if word0_kind(w0) != OBJ_RECORD {
            if let Some(inst) = self.instrumentation.as_deref_mut() {
                inst.metrics.record_name_reads += 1;
            }
            return Err(Error::ExpectedRecord);
        }
        let w1 = self.heap.word1(ptr);
        let cold_payload = (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) != 0;
        let cold_shape = || match self.heap.cold_get(word1_aux_id(w1)) {
            Some(ColdObject::LargeRecord { shape, .. }) => Some(*shape),
            Some(ColdObject::CStruct(data)) => data.shape(),
            _ => None,
        };
        let shape = if !cold_payload {
            ShapeId::from_raw(word1_aux_id(w1))
        } else if let Some(shape) = cold_shape() {
            shape
        } else {
            if let Some(inst) = self.instrumentation.as_deref_mut() {
                inst.metrics.record_name_reads += 1;
            }
            return Err(Error::ExpectedRecord);
        };
        let key = if matches!(self.record_reads, ReadCaches::Off) {
            None
        } else {
            site.map(|s| (s, u64::from(shape.raw())))
        };
        let mut metrics = self
            .instrumentation
            .as_deref_mut()
            .map(|inst| &mut inst.metrics);
        let cached = key.and_then(|(site, s_id)| self.record_reads.lookup(site, s_id));
        let slot = if let Some(slot) = cached {
            if let Some(metrics) = metrics {
                metrics.record_cache_hits += 1;
            }
            slot
        } else {
            let fields = shape.fields();
            let found = if let Some(metrics) = metrics.as_deref_mut() {
                metrics.record_cache_misses += u64::from(key.is_some());
                metrics.record_name_reads += 1;
                fields.iter().position(|&label_id| {
                    metrics.record_label_comparisons += 1;
                    label_id == fid
                })
            } else {
                fields.iter().position(|&label_id| label_id == fid)
            };
            let slot = found.ok_or_else(|| Error::MissingNamedField(field.into()))?;
            if let Some((site, s_id)) = key {
                let growths = self.record_reads.insert(site, Entry { shape: s_id, slot });
                if let Some(metrics) = metrics {
                    metrics.record_cache_allocations += growths;
                }
            }
            slot
        };
        let value = if cold_payload {
            match self.heap.cold_get(word1_aux_id(w1)) {
                Some(ColdObject::LargeRecord { fields, .. }) => fields[slot],
                Some(ColdObject::CStruct(data)) => data.field(slot).ok_or(Error::ExpectedRecord)?,
                _ => return Err(Error::ExpectedRecord),
            }
        } else {
            self.heap.slot(ptr, slot)
        };
        self.heap.admit_ordinary(value)?;
        self.heap.dup(value)
    }
}
