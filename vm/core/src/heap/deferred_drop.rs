// Bounded deferred drop queue for `Heap`, keeping frame-time drop cascades
// bounded without changing C0-C6 finalizer ordering or zero-leak guarantees.

#[derive(Debug)]
enum PendingDrop {
    Single(Value),
    Batch(Vec<Value>),
}

impl Heap {
    /// Returns the per-drop work budget (`None` means unbounded eager freeing).
    #[must_use]
    pub const fn drop_budget(&self) -> Option<usize> {
        self.drop_budget
    }

    /// Sets the maximum number of deferred drop steps performed eagerly per
    /// `drop_value` / `drop_values` call. `None` restores unbounded eager drops.
    pub const fn set_drop_budget(&mut self, budget: Option<usize>) {
        self.drop_budget = budget;
    }

    /// Returns the number of queued deferred drop items waiting to be drained.
    #[must_use]
    pub const fn pending_drop_count(&self) -> usize {
        self.pending_drop_items
    }

    #[inline]
    const fn should_defer_drops(&self) -> bool {
        self.drop_budget.is_some() && self.live_eager_finalizers == 0
    }

    fn push_pending_value(&mut self, value: Value) {
        if matches!(value, Value::Object(_) | Value::Aggregate { .. }) {
            self.pending_drops.push(PendingDrop::Single(value));
            self.pending_drop_items += 1;
        }
    }

    fn push_pending_batch(&mut self, values: Vec<Value>) {
        if !values.is_empty() {
            self.pending_drop_items += values.len();
            self.pending_drops.push(PendingDrop::Batch(values));
        }
    }

    fn pop_pending_value(&mut self) -> Option<Value> {
        loop {
            match self.pending_drops.last_mut()? {
                PendingDrop::Single(_) => {
                    if let Some(PendingDrop::Single(v)) = self.pending_drops.pop() {
                        self.pending_drop_items -= 1;
                        return Some(v);
                    }
                }
                PendingDrop::Batch(batch) => {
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

    /// Releases `object.data` by enqueuing its child references onto the
    /// deferred drop queue in O(1) for vector-backed containers.
    fn release_data_deferred(&mut self, id: ObjectId, data: Data) {
        match data {
            Data::Continuation { execution, id } => {
                self.live_eager_finalizers = self.live_eager_finalizers.saturating_sub(1);
                self.dropped_continuations.push((execution, id));
            }
            Data::ForeignHandle { execution, host_id }
            | Data::ForeignCycle { execution, host_id } => {
                self.live_eager_finalizers = self.live_eager_finalizers.saturating_sub(1);
                self.released_foreign_handles.push((execution, host_id));
            }
            Data::NativeHandle(handle) => handle.finalize_on_drop(),
            Data::Cell { contents, .. } => {
                self.stats.cells_freed += 1;
                if let Some(v) = contents {
                    self.push_pending_value(v);
                }
            }
            Data::Arena { contents, .. } => {
                self.stats.arenas_freed += 1;
                self.push_pending_batch(contents);
            }
            Data::ServiceTag { key } => {
                if self.service_tags.get(&key) == Some(&id) {
                    self.service_tags.remove(&key);
                }
            }
            Data::Tagged { fields, .. }
            | Data::LocalArray { fields, .. }
            | Data::Closure {
                captures: fields, ..
            }
            | Data::Task {
                captures: fields, ..
            }
            | Data::Seq(SeqData::Generator {
                captures: fields, ..
            })
            | Data::HamtBranch {
                children: fields, ..
            } => self.push_pending_batch(fields),
            other => {
                let mut children = Vec::new();
                release_data_children(other, &mut children);
                self.push_pending_batch(children);
            }
        }
    }

    fn free_slot_to_pending(&mut self, id: ObjectId) {
        let slot = &mut self.objects[id.index];
        let object = slot.object.take().expect("the released object exists");
        slot.generation = slot.generation.wrapping_add(1);
        self.free_list.push(id.index);
        self.stats.frees += 1;
        self.stats.live_objects -= 1;
        self.live_bytes = self.live_bytes.saturating_sub(object.bytes);
        if object.ascii_state == AsciiState::NonAscii {
            self.evict_utf16_cache(id.index);
        }
        self.release_data_deferred(id, object.data);
    }

    /// Processes up to `budget` queued deferred drop items in LIFO order.
    /// Returns the number of queued drop items processed.
    pub fn drain_drops(&mut self, budget: usize) -> Result<usize, Error> {
        let mut drained = 0usize;
        let mut failure = None;
        while drained < budget {
            let Some(value) = self.pop_pending_value() else {
                break;
            };
            drained += 1;
            match value {
                Value::Object(id) => {
                    let object = match self.object_mut(id.id) {
                        Ok(object) => object,
                        Err(error) => {
                            failure.get_or_insert(error);
                            continue;
                        }
                    };
                    object.references -= 1;
                    let dead = object.references == 0;
                    self.stats.drops += 1;
                    if dead {
                        self.free_slot_to_pending(id.id);
                    }
                }
                Value::Aggregate { fields, .. } => self.push_pending_batch(fields),
                _ => {}
            }
        }
        failure.map_or(Ok(drained), Err)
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

    /// Drains deferred drops until `self.live_bytes + extra_bytes <= cap` or
    /// the queue is empty, preventing spurious `HeapMemory` limit errors.
    pub(crate) fn drain_drops_until_under_limit(&mut self, extra_bytes: usize) {
        let Some(cap) = self.byte_limit else {
            return;
        };
        while self.pending_drop_items > 0
            && self.live_bytes.saturating_add(extra_bytes) > cap
        {
            if self.drain_drops(64).unwrap_or(0) == 0 {
                break;
            }
        }
    }
}
