// Counted heap live-byte accounting and `heap_bytes` limit enforcement.

/// Deterministic per-object base overhead (bytes) shared identically across
/// native 64-bit and `wasm32` hosts so heap limits are platform-independent.
const OBJECT_HEADER_BYTES: usize = 64;

/// Deterministic inline cost per owned `Value` slot inside a container object.
pub const VALUE_SLOT_BYTES: usize = 16;

#[inline]
pub fn value_inline_bytes(value: &Value) -> usize {
    if !matches!(value, Value::Aggregate { .. }) {
        return VALUE_SLOT_BYTES;
    }
    value_inline_bytes_aggregate(value)
}

#[cold]
fn value_inline_bytes_aggregate(value: &Value) -> usize {
    let mut total = 0usize;
    let mut stack = vec![value];
    while let Some(current) = stack.pop() {
        total = total.saturating_add(VALUE_SLOT_BYTES);
        if let Value::Aggregate { tag, fields, .. } = current {
            total = total.saturating_add(tag.len());
            stack.extend(fields.iter());
        }
    }
    total
}

fn data_byte_size(data: &Data) -> usize {
    let payload = match data {
        Data::String(s) | Data::BigInt(s) | Data::Label(s) | Data::ServiceTag { key: s } => s.len(),
        Data::Utf16(units) => units.len().saturating_mul(2),
        Data::Bytes(buf) => buf.len(),
        Data::Tagged { tag, fields, .. } => {
            tag.len().saturating_add(fields.iter().map(value_inline_bytes).sum())
        }
        Data::Record(fields) => fields
            .iter()
            .map(|(k, v)| k.len().saturating_add(value_inline_bytes(v)))
            .sum(),
        Data::Dictionary(entries) => entries
            .iter()
            .map(|(k, v)| k.byte_len().saturating_add(value_inline_bytes(v.value())))
            .sum(),
        Data::Closure { captures, .. }
        | Data::Task { captures, .. }
        | Data::Seq(SeqData::Generator { captures, .. }) => {
            captures.iter().map(value_inline_bytes).sum()
        }
        // A budgeted arena's slot table never grows past what was reserved.
        Data::Arena {
            contents,
            block: Some(block),
            ..
        } => block
            .reserved_bytes()
            .saturating_add(contents.capacity().saturating_mul(VALUE_SLOT_BYTES)),
        Data::Arena { contents, .. }
        | Data::LocalArray { fields: contents, .. } => {
            contents.iter().map(value_inline_bytes).sum()
        }
        Data::Context(entries) => entries
            .iter()
            .map(|(k, v)| k.len().saturating_add(value_inline_bytes(v)))
            .sum(),
        Data::CapturedEnv { services, refs } => {
            let svc: usize = services.iter().map(value_inline_bytes).sum();
            let rfs: usize = refs
                .iter()
                .map(|(k, v)| k.len().saturating_add(value_inline_bytes(v)))
                .sum();
            svc.saturating_add(rfs)
        }
        Data::Cause(cause) => cause.reasons.len().saturating_mul(24),
        Data::BoxedAggregate { value, .. } => value_inline_bytes(value),
        Data::RegExp { pattern, flags, .. } => pattern
            .len()
            .saturating_add(flags.len())
            .saturating_add(256),
        Data::BigDecimal { value, .. } => {
            usize::try_from(value.bits() / 8).unwrap_or(usize::MAX).saturating_add(16)
        }
        Data::Graph(g) => g
            .nodes
            .len()
            .saturating_mul(24)
            .saturating_add(g.edges.len().saturating_mul(32)),
        Data::GraphWalker(w) => w
            .indices
            .len()
            .saturating_add(w.values.len())
            .saturating_mul(VALUE_SLOT_BYTES),
        Data::Layer(LayerData::MergeAll(layers)) => {
            layers.iter().map(value_inline_bytes).sum()
        }
        Data::CliSpec(spec) => spec.byte_size(),
        Data::Queue(queue) => queue.byte_size(),
        Data::TransientSession(session) => session.byte_size(),
        Data::HamtLeaf { entries, .. } => entries
            .iter()
            .map(|(k, v)| value_inline_bytes(k).saturating_add(value_inline_bytes(v)))
            .sum(),
        Data::HamtBranch { children, .. } => children.len().saturating_mul(VALUE_SLOT_BYTES),
        _ => 0,
    };
    OBJECT_HEADER_BYTES.saturating_add(payload)
}

impl Heap {
    /// Returns the currently live accounted byte count across all occupied slots.
    #[must_use]
    pub const fn live_bytes(&self) -> usize {
        self.live_bytes
    }

    /// Returns the peak live accounted byte count observed on this heap.
    #[must_use]
    pub const fn peak_live_bytes(&self) -> usize {
        self.peak_live_bytes
    }

    /// Returns the active heap-byte ceiling, if configured.
    #[must_use]
    pub const fn byte_limit(&self) -> Option<usize> {
        self.byte_limit
    }

    /// Configures or clears the live heap-byte ceiling.
    pub fn set_byte_limit(&mut self, limit: Option<usize>) {
        self.byte_limit = limit;
        if let Some(cap) = limit {
            self.byte_limit_exceeded = self.live_bytes > cap;
            self.enforce_utf16_cache_limit();
        } else {
            self.byte_limit_exceeded = false;
        }
    }

    /// Returns whether any allocation has crossed [`Self::byte_limit`].
    #[must_use]
    pub const fn is_byte_limit_exceeded(&self) -> bool {
        self.byte_limit_exceeded
    }

    /// Clears the latched byte-limit-exceeded flag (used while entering finalizer unwind).
    pub fn clear_byte_limit_exceeded(&mut self) {
        self.byte_limit_exceeded = false;
    }

    /// Latches the byte-limit-exceeded flag when a pre-flight capacity check fails.
    pub fn mark_byte_limit_exceeded(&mut self) {
        self.byte_limit_exceeded = true;
    }

    /// Returns `Err(Error::LimitExceeded(LimitKind::HeapMemory))` if the active
    /// heap-byte ceiling has been exceeded.
    pub fn check_byte_limit(&self) -> Result<(), Error> {
        if self.byte_limit_exceeded
            || self.byte_limit.is_some_and(|cap| self.live_bytes > cap)
        {
            return Err(Error::LimitExceeded(LimitKind::HeapMemory));
        }
        Ok(())
    }

    /// Checks whether adding `extra_bytes` would exceed [`Self::byte_limit`].
    pub fn would_exceed_byte_limit(&self, extra_bytes: usize) -> bool {
        self.byte_limit
            .is_some_and(|cap| self.live_bytes.saturating_add(extra_bytes) > cap)
    }

    /// Checks whether growing an in-place object by `extra_bytes` would exceed
    /// [`Self::byte_limit`], latching `byte_limit_exceeded` and returning
    /// `Error::LimitExceeded(LimitKind::HeapMemory)` if so.
    pub fn reserve_growth_bytes(&mut self, extra_bytes: usize) -> Result<(), Error> {
        if self.would_exceed_byte_limit(extra_bytes) {
            self.drain_drops_until_under_limit(extra_bytes);
        }
        if self.would_exceed_byte_limit(extra_bytes) {
            self.byte_limit_exceeded = true;
            return Err(Error::LimitExceeded(LimitKind::HeapMemory));
        }
        Ok(())
    }

    /// Returns whether `id` is a live uniquely-owned object eligible for in-place reuse.
    #[inline]
    pub fn is_unique_reusable(&self, id: ObjectId) -> Result<bool, Error> {
        if !self.reuse_enabled {
            return Ok(false);
        }
        Ok(self.object(id)?.references == 1)
    }

    /// Records one in-place reuse event in heap statistics.
    #[inline]
    pub const fn record_reuse(&mut self) {
        self.stats.reuses += 1;
    }

    /// Allocates `data` with a precomputed deterministic byte size and ASCII state.
    pub fn allocate_with_bytes_and_ascii_state(
        &mut self,
        data: Data,
        bytes: usize,
        ascii_state: AsciiState,
    ) -> Value {
        if matches!(
            data,
            Data::Continuation { .. }
                | Data::ForeignHandle { .. }
                | Data::ForeignCycle { .. }
        ) {
            self.live_eager_finalizers += 1;
            if self.pending_drop_items > 0 {
                let _ = self.drain_all_drops();
            }
        }
        self.stats.cells_allocated += usize::from(matches!(data, Data::Cell { .. }));
        self.stats.arenas_allocated += usize::from(matches!(data, Data::Arena { .. }));
        let (index, generation) = if let Some(index) = self.free_list.pop() {
            let slot = &mut self.objects[index];
            slot.object = Some(Object {
                references: 1,
                ref_handles: None,
                owner_module: self.active_module,
                ascii_state,
                bytes,
                data,
            });
            (index, slot.generation)
        } else {
            let index = self.objects.len();
            self.objects.push(Slot {
                generation: 0,
                object: Some(Object {
                    references: 1,
                    ref_handles: None,
                    owner_module: self.active_module,
                    ascii_state,
                    bytes,
                    data,
                }),
            });
            (index, 0)
        };
        let id = ObjectId {
            heap: self.identity,
            index,
            generation,
        };
        self.stats.allocations += 1;
        self.stats.live_objects += 1;
        self.stats.peak_live_objects = self.stats.peak_live_objects.max(self.stats.live_objects);
        self.live_bytes = self.live_bytes.saturating_add(bytes);
        if let Some(cap) = self.byte_limit
            && self.live_bytes > cap
        {
            self.drain_drops_until_under_limit(0);
            if self.live_bytes > cap {
                self.byte_limit_exceeded = true;
            }
        }
        self.peak_live_bytes = self.peak_live_bytes.max(self.live_bytes);
        self.enforce_utf16_cache_limit();
        Value::Object(ObjectToken { id })
    }

    /// Allocates `data` if it fits within [`Self::byte_limit`]; otherwise
    /// cleanly releases all child tokens owned by `data` and returns
    /// `Error::LimitExceeded(LimitKind::HeapMemory)` with zero leaks.
    pub fn try_allocate(&mut self, data: Data) -> Result<Value, Error> {
        self.try_allocate_with_ascii_state(data, AsciiState::Unknown)
    }

    pub fn try_allocate_with_ascii_state(
        &mut self,
        data: Data,
        ascii_state: AsciiState,
    ) -> Result<Value, Error> {
        let bytes = data_byte_size(&data);
        if self.would_exceed_byte_limit(bytes) {
            self.drain_drops_until_under_limit(bytes);
        }
        if self.would_exceed_byte_limit(bytes) {
            self.byte_limit_exceeded = true;
            self.release_unallocated_data(data)?;
            return Err(Error::LimitExceeded(LimitKind::HeapMemory));
        }
        Ok(self.allocate_with_bytes_and_ascii_state(data, bytes, ascii_state))
    }

    fn release_unallocated_data(&mut self, data: Data) -> Result<(), Error> {
        let mut pending = Vec::new();
        match data {
            Data::Cell { contents, .. } => pending.extend(contents),
            Data::Arena { contents, .. } => pending.extend(contents),
            Data::Continuation { .. }
            | Data::ForeignHandle { .. }
            | Data::ForeignCycle { .. }
            | Data::NativeHandle(_)
            | Data::ServiceTag { .. } => {}
            other => release_data_children(other, &mut pending),
        }
        self.drop_values(pending)
    }

    /// Replaces `object.data` in place while keeping `live_bytes` exact.
    pub fn replace_object_data(
        &mut self,
        id: ObjectId,
        new_data: Data,
    ) -> Result<Data, Error> {
        let new_eager = matches!(
            new_data,
            Data::Continuation { .. }
                | Data::ForeignHandle { .. }
                | Data::ForeignCycle { .. }
        );
        let new_bytes = data_byte_size(&new_data);
        let object = self.object_mut(id)?;
        let old_bytes = object.bytes;
        let old_ascii = mem::replace(&mut object.ascii_state, AsciiState::Unknown);
        object.bytes = new_bytes;
        let old = mem::replace(&mut object.data, new_data);
        if matches!(
            old,
            Data::Continuation { .. }
                | Data::ForeignHandle { .. }
                | Data::ForeignCycle { .. }
        ) {
            self.live_eager_finalizers = self.live_eager_finalizers.saturating_sub(1);
        }
        if new_eager {
            self.live_eager_finalizers += 1;
            if self.pending_drop_items > 0 {
                let _ = self.drain_all_drops();
            }
        }
        if old_ascii == AsciiState::NonAscii {
            self.evict_utf16_cache(id.index);
        }
        self.live_bytes = self
            .live_bytes
            .saturating_sub(old_bytes)
            .saturating_add(new_bytes);
        if let Some(cap) = self.byte_limit
            && self.live_bytes > cap
        {
            self.drain_drops_until_under_limit(0);
            if self.live_bytes > cap {
                self.byte_limit_exceeded = true;
            }
        }
        self.peak_live_bytes = self.peak_live_bytes.max(self.live_bytes);
        self.enforce_utf16_cache_limit();
        Ok(old)
    }

    /// Recomputes and updates the tracked byte size of an object mutated in place.
    pub fn refresh_object_bytes(&mut self, id: ObjectId) -> Result<(), Error> {
        let object = self.object_mut(id)?;
        let old_bytes = object.bytes;
        let new_bytes = data_byte_size(&object.data);
        object.bytes = new_bytes;
        self.live_bytes = self
            .live_bytes
            .saturating_sub(old_bytes)
            .saturating_add(new_bytes);
        self.peak_live_bytes = self.peak_live_bytes.max(self.live_bytes);
        if let Some(cap) = self.byte_limit
            && self.live_bytes > cap
        {
            self.byte_limit_exceeded = true;
        }
        self.enforce_utf16_cache_limit();
        Ok(())
    }

    /// Temporarily resets `peak_live_objects` to the current live object count
    /// and returns the previous session peak for [`Self::end_phrase_peak`].
    pub fn begin_phrase_peak(&mut self) -> usize {
        let prev = self.stats.peak_live_objects;
        self.stats.peak_live_objects = self.stats.live_objects;
        prev
    }

    /// Returns the peak live object count observed since
    /// [`Self::begin_phrase_peak`] and restores the overall session peak.
    pub fn end_phrase_peak(&mut self, previous_peak: usize) -> usize {
        let phrase_peak = self.stats.peak_live_objects;
        self.stats.peak_live_objects = previous_peak.max(phrase_peak);
        phrase_peak
    }

    /// Verifies that occupied backing slots match `stats.live_objects`.
    pub fn verify_live_count(&self) -> Result<usize, Error> {
        let actual = self
            .objects
            .iter()
            .filter(|slot| slot.object.is_some())
            .count();
        if actual != self.stats.live_objects {
            return Err(Error::LiveCountMismatch {
                tracked: self.stats.live_objects,
                actual,
            });
        }
        Ok(actual)
    }

    #[inline]
    pub fn admit_ordinary_object(&self, id: ObjectId) -> Result<(), Error> {
        match self.object(id)?.data {
            Data::RecoveryResult { .. } => Err(Error::RecoveryEscape),
            Data::ReuseToken { .. } => Err(Error::ReuseTokenEscape),
            _ => Ok(()),
        }
    }

    #[inline]
    pub fn dup_object(&mut self, id: ObjectId) -> Result<ObjectToken, Error> {
        let object = self.object_mut(id)?;
        if matches!(object.data, Data::ReuseToken { .. }) {
            return Err(Error::ReuseTokenEscape);
        }
        object.references = object
            .references
            .checked_add(1)
            .ok_or(Error::ReferenceOverflow(id))?;
        self.stats.dups += 1;
        Ok(ObjectToken { id })
    }

    #[inline]
    #[expect(
        clippy::needless_pass_by_value,
        reason = "consumes owned ObjectToken by value to enforce Perceus linear ownership"
    )]
    pub fn drop_object(&mut self, id: ObjectToken) -> Result<(), Error> {
        let object = self.object_mut(id.id)?;
        object.references -= 1;
        let dead = object.references == 0;
        self.stats.drops += 1;
        if dead {
            self.free_dead_object(id.id)
        } else {
            Ok(())
        }
    }

    #[cold]
    #[inline(never)]
    fn free_dead_object(&mut self, id: ObjectId) -> Result<(), Error> {
        if self.should_defer_drops() {
            self.free_slot_to_pending(id);
            let remaining = self.drop_budget.unwrap_or(0).saturating_sub(1);
            if remaining > 0 {
                self.drain_drops(remaining)?;
            }
            return Ok(());
        }
        if self.pending_drop_items > 0 {
            self.drain_all_drops()?;
        }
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
        let mut pending = Vec::new();
        self.release_data(id, object.data, &mut pending);
        if pending.is_empty() {
            Ok(())
        } else {
            self.drop_values_in_place(&mut pending)
        }
    }

    /// Merges the counters of a finished [`FlatHeap`] execution into
    /// this heap's. Objects left in that heap stay in `live_objects`, so
    /// [`Heap::finish`] reports the leak.
    pub fn merge_flat_heap(&mut self, flat: &FlatHeap) {
        let ext = flat.stats();
        if let Err(Error::LiveObjects(left)) = flat.finish() {
            self.stats.live_objects += left;
        }
        self.stats.allocations += ext.allocations;
        self.stats.frees += ext.frees;
        self.stats.dups += ext.dups;
        self.stats.drops += ext.drops;
        self.stats.reuses += ext.reuses;
        self.stats.reuse_fallbacks += ext.reuse_fallbacks;
        self.stats.peak_live_objects = self.stats.peak_live_objects.max(ext.peak_live_objects);
        self.stats.cells_allocated += ext.cells_allocated;
        self.stats.cells_freed += ext.cells_freed;
        self.stats.cells_detached_on_teardown += ext.cells_detached_on_teardown;
        self.stats.arenas_allocated += ext.arenas_allocated;
        self.stats.arenas_freed += ext.arenas_freed;
        self.stats.transient_sessions_entered += ext.transient_sessions_entered;
        self.stats.transient_in_place_edits += ext.transient_in_place_edits;
        self.stats.transient_copied_nodes += ext.transient_copied_nodes;
        self.peak_live_bytes = self.peak_live_bytes.max(flat.peak_live_bytes());
        self.storage = self.storage.most(self.storage_now() + flat.storage());
    }
}
