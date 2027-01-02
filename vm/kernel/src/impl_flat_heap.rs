//! Flat [`FlatHeap`], [`FlatVal`], and [`FlatCause`] implementations of
//! [`KernelValue`], [`KernelCause`], and [`KernelHeap`].

use flick_vm_core::flat::cold::FlatStoredReason;
use flick_vm_core::flat::ops_kernel_lazy::FlatLazyStep;
use flick_vm_core::flat::{
    FlatCause, FlatHeap, FlatId, FlatReason, FlatVal, TAG_NONE, TAG_SOME, TAG_TUPLE, TagId,
};
use flick_vm_core::{DefectSpec, Error, ObjectId, Stats};

use crate::buffer_pools;
use crate::evidence::OwnerEvidence;
use crate::kernel_heap::{KernelHeap, KernelReason};
use crate::value::{KernelCause, KernelLazyStep, KernelValue};

impl KernelCause for FlatCause {
    type Id = FlatId;

    fn object_id(&self) -> FlatId {
        FlatCause::object_id(self)
    }

    fn debug_object_id(&self) -> ObjectId {
        let id = FlatCause::object_id(self);
        ObjectId::from_raw(0, id.word_idx as usize, id.gen14 as usize)
    }
}

impl KernelValue for FlatVal {
    type Id = FlatId;

    fn unit() -> Self {
        Self::UNIT
    }
    fn from_bool(b: bool) -> Self {
        Self::from_bool(b)
    }
    fn from_int(n: i32) -> Self {
        Self::from_int(n)
    }
    fn reuse_null() -> Self {
        Self::REUSE_NULL
    }
    fn as_bool(&self) -> Option<bool> {
        (*self).as_bool()
    }
    fn as_int(&self) -> Option<i32> {
        (*self).as_int()
    }
    fn is_unit(&self) -> bool {
        (*self).is_unit()
    }
    fn is_reuse_null(&self) -> bool {
        (*self).is_reuse_null()
    }
    fn as_object_id(&self) -> Option<FlatId> {
        FlatId::from_ptr_val(*self)
    }
    fn needs_heap_drop(&self) -> bool {
        self.is_ptr()
    }
    fn clone_rep(&self) -> Self {
        *self
    }
    fn push_roots(self, roots: &mut Vec<Self>) {
        if self.is_ptr() {
            roots.push(self);
        }
    }
}

impl KernelHeap for FlatHeap {
    type Id = FlatId;
    type Val = FlatVal;
    type Cause = FlatCause;

    #[expect(
        clippy::cast_possible_truncation,
        reason = "FlatHeap identities fit target pointer width"
    )]
    fn k_identity(&self) -> usize {
        self.identity() as usize
    }
    fn k_stats(&self) -> Stats {
        self.stats()
    }
    fn k_byte_limit(&self) -> Option<usize> {
        self.byte_limit()
    }
    fn k_set_byte_limit(&mut self, limit: Option<usize>) {
        self.set_byte_limit(limit);
    }
    fn k_is_byte_limit_exceeded(&self) -> bool {
        self.byte_limit_hit()
    }
    fn k_clear_byte_limit_exceeded(&mut self) {
        self.clear_byte_limit_exceeded();
    }
    fn k_dup(&mut self, val: &FlatVal) -> Result<FlatVal, Error> {
        self.dup(*val)
    }
    fn k_dup_id(&mut self, id: FlatId) -> Result<FlatVal, Error> {
        self.dup_id(id)
    }
    fn k_drop(&mut self, val: FlatVal) -> Result<(), Error> {
        self.drop_val(val)
    }
    fn k_drop_values(&mut self, values: Vec<FlatVal>) -> Result<(), Error> {
        self.drop_values(values)
    }
    fn k_from_float(&mut self, f: f64) -> FlatVal {
        self.from_float(f)
    }
    fn k_as_float(&self, val: &FlatVal) -> Result<f64, Error> {
        if let Some(i) = val.as_int() {
            return Ok(f64::from(i));
        }
        self.as_float(*val)
    }
    fn k_alloc_string(&mut self, text: String) -> FlatVal {
        self.alloc_string(text)
    }
    fn k_construct(&mut self, tag: &str, fields: Vec<FlatVal>) -> Result<FlatVal, Error> {
        Ok(self.construct_tagged(TagId::intern(tag), fields.len(), &fields))
    }
    fn k_construct_tuple(&mut self, fields: Vec<FlatVal>) -> Result<FlatVal, Error> {
        Ok(self.construct_tagged(TAG_TUPLE, fields.len(), &fields))
    }
    fn k_construct_option(&mut self, val: Option<FlatVal>) -> Result<FlatVal, Error> {
        Ok(match val {
            Some(v) => self.construct_tagged(TAG_SOME, 1, &[v]),
            None => self.construct_tagged(TAG_NONE, 0, &[]),
        })
    }
    fn k_extract_opt(&mut self, opt: FlatVal) -> Result<Option<FlatVal>, Error> {
        self.extract_opt(opt)
    }
    fn k_peek_option(&mut self, val: &FlatVal) -> Result<Option<FlatVal>, Error> {
        let Ok((tag, ord, len)) = self.tagged_info(*val) else {
            return Err(Error::ExpectedOption);
        };
        if tag == TAG_SOME && ord == 1 && len == 1 {
            self.project(*val, 0).map(Some)
        } else if tag == TAG_NONE && ord == 0 && len == 0 {
            Ok(None)
        } else {
            Err(Error::ExpectedOption)
        }
    }
    fn k_unpack_result(&mut self, val: &FlatVal) -> Result<Result<FlatVal, FlatVal>, Error> {
        self.unpack_result(*val)
    }
    fn k_project(&mut self, val: &FlatVal, index: usize) -> Result<FlatVal, Error> {
        self.project(*val, index)
    }
    fn k_admit_ordinary(&self, val: &FlatVal) -> Result<(), Error> {
        self.admit_ordinary(*val)
    }
    fn k_list_view(&self, val: &FlatVal) -> Result<(FlatId, usize, usize), Error> {
        self.list_view(*val)
    }
    fn k_alloc_list_slice(
        &mut self,
        backing: FlatId,
        offset: usize,
        len: usize,
    ) -> Result<FlatVal, Error> {
        let owned = self.dup_id(backing)?;
        Ok(self.alloc_list_slice(owned, offset, len))
    }
    fn k_clone_list(&mut self, list: &FlatVal) -> Result<Vec<FlatVal>, Error> {
        self.clone_list_values(*list)
    }
    fn k_record_bool_field(&self, val: &FlatVal, name: &str) -> bool {
        self.record_bool_field(*val, name)
    }
    #[expect(
        clippy::cast_sign_loss,
        reason = "negative values clamped to zero before cast"
    )]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "clamped non-negative duration float saturates to u64"
    )]
    fn k_decode_fiber_float(&self, val: &FlatVal) -> Result<u64, Error> {
        if let Some(i) = val.as_int() {
            return Ok(i.max(0) as u64);
        }
        let f = self.as_float(*val)?;
        Ok(f.max(0.0) as u64)
    }
    fn k_pack_owner(&mut self, execution: usize, index: usize) -> FlatVal {
        self.pack_owner(execution, index)
    }
    fn k_verify_owner(
        &self,
        execution: usize,
        owner_count: usize,
        val: &FlatVal,
    ) -> Result<usize, Error> {
        let (ex, idx) = self.verify_owner(*val)?;
        if ex != execution || idx >= owner_count {
            return Err(Error::ForeignOwner);
        }
        Ok(idx)
    }
    #[expect(
        clippy::cast_possible_truncation,
        reason = "FlatHeap identities fit target pointer width"
    )]
    fn k_decode_owner_evidence(&self, val: &FlatVal) -> Result<Option<OwnerEvidence>, Error> {
        if val.is_unit() {
            return Ok(None);
        }
        let (exec, index) = self.verify_owner(*val)?;
        Ok(Some(OwnerEvidence {
            heap: self.identity() as usize,
            execution: exec,
            index,
        }))
    }
    fn k_owner_evidence_value(&mut self, ev: OwnerEvidence) -> FlatVal {
        self.pack_owner(ev.execution, ev.index)
    }
    fn k_alloc_defect(&mut self, spec: DefectSpec) -> FlatVal {
        let span = spec.span();
        self.alloc_defect(spec, span)
    }
    fn k_cause(
        &mut self,
        reasons: &[KernelReason<'_, FlatVal>],
        fuel: &mut u64,
    ) -> Result<FlatCause, Error> {
        let mapped: Vec<FlatReason<'_>> = reasons
            .iter()
            .map(|r| match r {
                KernelReason::Fail(v) => FlatReason::Fail(**v),
                KernelReason::Die(v) => FlatReason::Die(**v),
                KernelReason::Interrupt { fiber_id } => FlatReason::Interrupt {
                    fiber_id: *fiber_id,
                },
            })
            .collect();
        self.cause(&mapped, fuel)
    }
    fn k_dup_cause(&mut self, cause: &FlatCause) -> Result<FlatCause, Error> {
        self.dup_cause(cause)
    }
    fn k_dup_cause_id(&mut self, id: FlatId) -> Result<FlatCause, Error> {
        self.dup_cause_id(id)
    }
    fn k_drop_cause(&mut self, cause: FlatCause) -> Result<(), Error> {
        self.drop_cause(cause)
    }
    fn k_cause_to_val(&self, cause: FlatCause) -> FlatVal {
        cause.into_val()
    }
    fn k_dup_cause_as_val(&mut self, cause: &FlatCause) -> Result<FlatVal, Error> {
        self.dup_cause(cause).map(FlatCause::into_val)
    }
    fn k_val_to_cause(&self, val: FlatVal) -> Result<FlatCause, Error> {
        self.cause_from_val(val)
    }
    fn k_cause_has_die(&self, cause: &FlatCause) -> Result<bool, Error> {
        Ok(self
            .cause_reasons(cause)?
            .iter()
            .any(|r| matches!(r, FlatStoredReason::Die(_))))
    }
    fn k_cause_has_interrupt(&self, cause: &FlatCause) -> Result<bool, Error> {
        Ok(self
            .cause_reasons(cause)?
            .iter()
            .any(|r| matches!(r, FlatStoredReason::Interrupt { .. })))
    }
    fn k_cause_has_interrupts_only(&self, cause: &FlatCause) -> Result<bool, Error> {
        let rs = self.cause_reasons(cause)?;
        Ok(!rs.is_empty()
            && rs
                .iter()
                .all(|r| matches!(r, FlatStoredReason::Interrupt { .. })))
    }
    fn k_cause_single_fail(&mut self, cause: &FlatCause) -> Result<Option<FlatVal>, Error> {
        let reasons = self.cause_reasons(cause)?;
        if let [FlatStoredReason::Fail(v)] = reasons {
            return self.dup(*v).map(Some);
        }
        Ok(None)
    }
    fn k_cause_first_fail(
        &mut self,
        cause: &FlatCause,
        fuel: &mut u64,
    ) -> Result<Option<FlatVal>, Error> {
        if self.cause_unwinds(cause)? {
            return Ok(None);
        }
        let reasons = self.cause_reasons(cause)?;
        let mut found = None;
        for r in reasons {
            if *fuel == 0 {
                return Err(Error::OutOfFuel);
            }
            *fuel -= 1;
            if let FlatStoredReason::Fail(v) = r {
                found = Some(*v);
                break;
            }
        }
        found.map(|v| self.dup(v)).transpose()
    }
    fn k_cause_error(&self, cause: &FlatCause) -> Result<Error, Error> {
        self.cause_error(cause)
    }
    fn k_elect_failure(
        &mut self,
        cause: &FlatCause,
        fuel: &mut u64,
    ) -> Result<Option<FlatCause>, Error> {
        self.elect_failure(cause, fuel)
    }
    fn k_join_causes(
        &mut self,
        left: &FlatCause,
        right: &FlatCause,
        fuel: &mut u64,
    ) -> Result<FlatCause, Error> {
        self.join_causes(left, right, fuel)
    }
    fn k_concat_causes(
        &mut self,
        left: &FlatCause,
        right: &FlatCause,
        fuel: &mut u64,
    ) -> Result<FlatCause, Error> {
        self.concat_causes(left, right, fuel)
    }
    fn k_fails_to_dies_cause(
        &mut self,
        cause: &FlatCause,
        fuel: &mut u64,
    ) -> Result<FlatCause, Error> {
        self.fails_to_dies_cause(cause, fuel)
    }
    fn k_without_interrupts_cause(
        &mut self,
        cause: &FlatCause,
        fuel: &mut u64,
    ) -> Result<Option<FlatCause>, Error> {
        self.without_interrupts_cause(cause, fuel)
    }
    fn k_strip_fail_and_add_interrupt(
        &mut self,
        prev: Option<&FlatCause>,
        fiber_id: Option<usize>,
        fuel: &mut u64,
    ) -> Result<FlatCause, Error> {
        self.strip_fail_and_add_interrupt(prev, fiber_id, fuel)
    }
    fn k_first_defect_message(&self, cause_id: FlatId) -> Result<Option<String>, Error> {
        self.first_defect_message(cause_id)
    }
    fn k_raised_defect(&self, cause: &FlatCause) -> Result<Option<bool>, Error> {
        self.raised_defect(cause)
    }
    fn k_alloc_arena(&mut self, execution: usize) -> (FlatId, FlatVal, FlatVal) {
        self.arena_make(execution)
    }
    fn k_arena_push(
        &mut self,
        execution: usize,
        arena_val: &FlatVal,
        item: FlatVal,
    ) -> Result<FlatVal, Result<DefectSpec, Error>> {
        self.arena_push(execution, *arena_val, item)
    }
    fn k_arena_get(
        &mut self,
        execution: usize,
        view_val: &FlatVal,
    ) -> Result<FlatVal, Result<DefectSpec, Error>> {
        self.arena_get_slot(execution, *view_val)
    }
    fn k_arena_close(
        &mut self,
        arena_root: &FlatVal,
        detached: &mut Vec<FlatVal>,
    ) -> Result<(), Error> {
        self.arena_close(*arena_root, detached)
    }
    fn k_pool_reclaim(&mut self, slot: &FlatVal, owner: usize) -> Result<(), Error> {
        buffer_pools::reclaim(self, slot, owner)
    }
    fn k_alloc_cell(&mut self, execution: usize, contents: FlatVal) -> (FlatVal, FlatVal) {
        self.cell_allocate(execution, contents)
    }
    fn k_cell_read(&mut self, execution: usize, val: &FlatVal) -> Result<FlatVal, Error> {
        self.cell_read_val(execution, *val)
    }
    fn k_cell_write(
        &mut self,
        execution: usize,
        val: &FlatVal,
        replacement: FlatVal,
    ) -> Result<FlatVal, Error> {
        self.cell_write_val(execution, *val, replacement)
    }
    fn k_cell_same(&self, execution: usize, l: &FlatVal, r: &FlatVal) -> Result<bool, Error> {
        self.cell_same(execution, *l, *r)
    }
    fn k_apply_modify_pair(
        &mut self,
        execution: usize,
        cell_id: FlatId,
        pair_val: FlatVal,
    ) -> Result<FlatVal, Error> {
        self.apply_modify_pair(execution, cell_id, pair_val)
    }
    fn k_detach_cell(
        &mut self,
        root: &FlatVal,
        detached: &mut Vec<FlatVal>,
    ) -> Result<bool, Error> {
        self.detach_cell(*root, detached)
    }
    fn k_detach_var(&mut self, root: &FlatVal, detached: &mut Vec<FlatVal>) -> Result<(), Error> {
        self.detach_var(*root, detached)
    }
    fn k_alloc_lazy(
        &mut self,
        execution: usize,
        local_owner: Option<usize>,
        task: FlatVal,
    ) -> (FlatVal, FlatVal) {
        let (_, v) = self.alloc_lazy(execution, local_owner, task);
        let handle = self.dup(v).expect("dup lazy");
        (handle, v)
    }
    fn k_force_lazy_step(
        &mut self,
        execution: usize,
        handle_val: &FlatVal,
        active_fiber: usize,
        has_reset_frame: bool,
    ) -> Result<(FlatId, usize, KernelLazyStep<FlatVal, FlatCause>), Error> {
        let (id, lex, step) =
            self.force_lazy_step(execution, *handle_val, active_fiber, has_reset_frame)?;
        let kstep = match step {
            FlatLazyStep::Return(v) => KernelLazyStep::Return(v),
            FlatLazyStep::FailCause(c) => KernelLazyStep::FailCause(c),
            FlatLazyStep::Wait => KernelLazyStep::Wait,
            FlatLazyStep::Start(t) => KernelLazyStep::Start(t),
        };
        Ok((id, lex, kstep))
    }
    fn k_complete_lazy_ok(
        &mut self,
        execution: usize,
        lazy_id: FlatId,
        cached: FlatVal,
    ) -> Result<Option<FlatVal>, Error> {
        self.complete_lazy_ok(execution, lazy_id, cached)
    }
    fn k_complete_lazy_cause(
        &mut self,
        execution: usize,
        lazy_id: FlatId,
        cause: FlatCause,
    ) -> Result<Option<FlatVal>, Error> {
        self.complete_lazy_cause(execution, lazy_id, cause)
    }
    fn k_handoff_lazy(
        &mut self,
        execution: usize,
        lazy_id: FlatId,
        next_fiber: usize,
    ) -> Result<Option<(usize, FlatVal)>, Error> {
        self.handoff_lazy(execution, lazy_id, next_fiber)
    }
    fn k_reset_lazy_pending(&mut self, execution: usize, lazy_id: FlatId) -> Result<(), Error> {
        self.reset_lazy_pending(execution, lazy_id)
    }
    fn k_detach_lazy(&mut self, root: &FlatVal, detached: &mut Vec<FlatVal>) -> Result<(), Error> {
        self.detach_lazy(*root, detached)
    }
}
