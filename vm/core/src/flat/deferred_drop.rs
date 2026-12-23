//! Bounded deferred drop queue for [`FlatHeap`], keeping frame-time drop
//! cascades bounded without changing C0-C6 finalizer ordering or zero-leak
//! verification.

use super::cold::{
    ColdObject, FlatDictVal, FlatExitData, FlatIteratorState, FlatLayerData, FlatLazyState,
    FlatQueueStatus, FlatSeqData,
};
use super::heap::FlatHeap;
use super::layout::{HEADER_WORDS, word0_slot_count};
use super::val::FlatVal;
use crate::heap::{Data, Error};

pub(crate) enum PendingFlatDrop {
    Single(FlatVal),
    Batch(Vec<FlatVal>),
}

impl FlatHeap {
    /// Returns the per-drop work budget (`None` means unbounded eager freeing).
    #[must_use]
    pub const fn drop_budget(&self) -> Option<usize> {
        self.drop_budget
    }

    /// Sets the maximum number of deferred drop steps performed eagerly per
    /// `drop_val` / `drop_values` call. `None` restores unbounded eager drops.
    pub const fn set_drop_budget(&mut self, budget: Option<usize>) {
        self.drop_budget = budget;
    }

    /// Returns the number of queued deferred drop items waiting to be drained.
    #[must_use]
    pub const fn pending_drop_count(&self) -> usize {
        self.pending_drop_items
    }

    #[inline]
    pub(crate) const fn should_defer_drops(&self) -> bool {
        self.drop_budget.is_some() && self.live_eager_finalizers == 0
    }

    #[inline]
    pub(crate) fn is_eager_finalizer_cold(obj: &ColdObject) -> bool {
        matches!(
            obj,
            ColdObject::Leaf(leaf)
                if matches!(
                    &**leaf,
                    Data::Continuation { .. }
                        | Data::ForeignHandle { .. }
                        | Data::ForeignCycle { .. }
                )
        )
    }

    pub(crate) fn push_pending_val(&mut self, val: FlatVal) {
        if val.is_ptr() {
            self.pending_drops.push(PendingFlatDrop::Single(val));
            self.pending_drop_items += 1;
        }
    }

    pub(crate) fn push_pending_batch(&mut self, values: Vec<FlatVal>) {
        if !values.is_empty() {
            self.pending_drop_items += values.len();
            self.pending_drops.push(PendingFlatDrop::Batch(values));
        }
    }

    fn pop_pending_val(&mut self) -> Option<FlatVal> {
        loop {
            match self.pending_drops.last_mut()? {
                PendingFlatDrop::Single(_) => {
                    if let Some(PendingFlatDrop::Single(v)) = self.pending_drops.pop() {
                        self.pending_drop_items -= 1;
                        return Some(v);
                    }
                }
                PendingFlatDrop::Batch(batch) => {
                    if let Some(v) = batch.pop() {
                        self.pending_drop_items -= 1;
                        if batch.is_empty() {
                            self.pending_drops.pop();
                        }
                        return Some(v);
                    }
                    self.pending_drops.pop();
                }
            }
        }
    }

    pub(crate) fn release_single_ptr_deferred(&mut self, ptr: u32) {
        let w0 = self.words[ptr as usize];
        let w1 = self.words[ptr as usize + 1];
        let slot_count = word0_slot_count(w0) as usize;
        for i in 0..slot_count {
            let child = FlatVal::from_raw(self.words[ptr as usize + HEADER_WORDS + i]);
            if child.is_ptr() {
                self.push_pending_val(child);
            }
        }
        let mut bytes = Self::block_cap_words(w0, w1) as usize * 8;
        if let Some(cold_idx) = Self::cold_idx_of_header(w0, w1)
            && let Some(cold_obj) = self.take_cold(cold_idx)
        {
            bytes += cold_obj.byte_size();
            self.note_cold_drop(&cold_obj);
            self.push_cold_children_deferred(cold_obj);
        }
        let cap_words = Self::block_cap_words(w0, w1);
        self.clear_layout_flag(ptr, w0);
        self.stats.frees += 1;
        self.stats.live_objects -= 1;
        self.sub_live_bytes(bytes);
        self.free_block(ptr, cap_words);
    }

    fn push_cold_children_deferred(&mut self, cold_obj: ColdObject) {
        match cold_obj {
            ColdObject::LocalArray { fields, .. }
            | ColdObject::LargeTagged { fields, .. }
            | ColdObject::LargeRecord { fields, .. }
            | ColdObject::LargeAggregate { fields, .. }
            | ColdObject::Arena {
                contents: fields, ..
            }
            | ColdObject::LargeClosure {
                captures: fields, ..
            }
            | ColdObject::Task {
                captures: fields, ..
            }
            | ColdObject::HamtBranch {
                children: fields, ..
            }
            | ColdObject::Seq(FlatSeqData::Generator {
                captures: fields, ..
            })
            | ColdObject::Layer(FlatLayerData::MergeAll(fields)) => {
                self.push_pending_batch(fields);
            }
            ColdObject::Cell { contents, .. }
            | ColdObject::RecoveryResult {
                selected: contents, ..
            } => {
                if let Some(v) = contents {
                    self.push_pending_val(v);
                }
            }
            ColdObject::Lazy {
                state: Some(st), ..
            } => match st {
                FlatLazyState::Pending(v)
                | FlatLazyState::DoneOk(v)
                | FlatLazyState::DoneCause(v)
                | FlatLazyState::Running { task: v, .. } => self.push_pending_val(v),
                FlatLazyState::RunningLocal { task } => {
                    if let Some(v) = task {
                        self.push_pending_val(v);
                    }
                }
            },
            ColdObject::Iterator {
                state: FlatIteratorState::List { backing, .. },
                ..
            }
            | ColdObject::Seq(FlatSeqData::FromList(backing))
            | ColdObject::Exit(FlatExitData::Success(backing) | FlatExitData::Failure(backing))
            | ColdObject::ExitTask(
                FlatExitData::Success(backing) | FlatExitData::Failure(backing),
            )
            | ColdObject::ContextRef {
                default_fn: backing,
                ..
            }
            | ColdObject::MaskedTask { task: backing, .. }
            | ColdObject::BoxedAgg { value: backing, .. } => self.push_pending_val(backing),
            ColdObject::Dictionary { entries } => {
                let mut vals = Vec::with_capacity(entries.len());
                for (_, val) in entries {
                    match val {
                        FlatDictVal::Value(v) | FlatDictVal::Getter(v) if v.is_ptr() => {
                            vals.push(v);
                        }
                        _ => {}
                    }
                }
                self.push_pending_batch(vals);
            }
            ColdObject::Queue(q) => self.push_queue_children_deferred(*q),
            other => {
                let mut children = Vec::new();
                other.push_children(&mut children);
                self.push_pending_batch(children);
            }
        }
    }

    fn push_queue_children_deferred(&mut self, q: super::cold::FlatQueueState) {
        let mut vals = Vec::new();
        vals.extend(q.items.into_iter().filter(|v| v.is_ptr()));
        if q.done_d.is_ptr() {
            vals.push(q.done_d);
        }
        if let FlatQueueStatus::Failed(v) = q.status
            && v.is_ptr()
        {
            vals.push(v);
        }
        for o in q.offers {
            if o.item.is_ptr() {
                vals.push(o.item);
            }
            if o.deferred.is_ptr() {
                vals.push(o.deferred);
            }
        }
        for t in q.takes {
            if t.deferred.is_ptr() {
                vals.push(t.deferred);
            }
        }
        self.push_pending_batch(vals);
    }

    /// Processes up to `budget` queued deferred drop items in LIFO order.
    /// Returns the number of queued drop items processed.
    pub fn drain_drops(&mut self, budget: usize) -> Result<usize, Error> {
        let mut drained = 0usize;
        while drained < budget {
            let Some(v) = self.pop_pending_val() else {
                break;
            };
            drained += 1;
            if !v.is_ptr() {
                continue;
            }
            let ptr = self.check_ptr(v)?;
            self.stats.drops += 1;
            let rc = self.dec_rc(ptr);
            if rc > 1 {
                continue;
            }
            self.release_single_ptr_deferred(ptr);
        }
        Ok(drained)
    }

    /// Drains every remaining item in the deferred drop queue.
    pub fn drain_all_drops(&mut self) -> Result<usize, Error> {
        let mut total = 0usize;
        while self.pending_drop_items > 0 {
            let step = self.drain_drops(usize::MAX)?;
            total = total.saturating_add(step);
            if step == 0 {
                break;
            }
        }
        Ok(total)
    }

    /// Drains deferred drops until `self.live_bytes <= cap` or the queue is empty.
    pub(crate) fn drain_drops_until_under_limit(&mut self) {
        let Some(cap) = self.byte_limit else {
            return;
        };
        while self.pending_drop_items > 0 && self.live_bytes > cap {
            if self.drain_drops(64).unwrap_or(0) == 0 {
                break;
            }
        }
    }

    pub fn set_byte_limit(&mut self, limit: Option<usize>) {
        self.byte_limit = limit;
        if let Some(cap) = limit
            && self.live_bytes > cap
        {
            self.drain_drops_until_under_limit();
            if self.live_bytes > cap {
                self.byte_limit_exceeded = true;
            }
        }
    }

    pub(crate) fn note_cold_drop(&mut self, obj: &ColdObject) {
        if Self::is_eager_finalizer_cold(obj) {
            self.live_eager_finalizers = self.live_eager_finalizers.saturating_sub(1);
        }
        if let ColdObject::Leaf(leaf) = obj
            && let Data::Continuation { execution, id } = &**leaf
        {
            self.dropped_continuations
                .entry(*execution)
                .or_default()
                .push(*id);
        }
    }

    pub fn add_live_bytes(&mut self, bytes: usize) {
        self.live_bytes = self.live_bytes.saturating_add(bytes);
        if let Some(cap) = self.byte_limit
            && self.live_bytes > cap
        {
            self.drain_drops_until_under_limit();
            if self.live_bytes > cap {
                self.byte_limit_exceeded = true;
            }
        }
        self.peak_live_bytes = self.peak_live_bytes.max(self.live_bytes);
    }

    pub fn sub_live_bytes(&mut self, bytes: usize) {
        self.live_bytes = self.live_bytes.saturating_sub(bytes);
    }
}
