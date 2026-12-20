//! Reference [`Heap`], [`Value`], and [`CauseToken`] implementations of
//! [`KernelValue`], [`KernelCause`], and [`KernelHeap`].

use std::mem;

use flick_vm_core::debug::raised_defect;
use flick_vm_core::{
    ArenaHandle, CauseToken, CellHandle, Data, DefectSpec, Error, Heap, LazyHandle, LazyState,
    ObjectId, ObjectToken, Reason, Stats, Value,
};
use flick_vm_stdlib::runtime::coop as std_coop;
use flick_vm_stdlib::{FuelCounter, primitives};

use crate::buffer_pools;
use crate::evidence::OwnerEvidence;
use crate::impl_ref_heap_cells::{
    ref_apply_modify_pair, ref_arena_get, ref_arena_push, ref_detach_lazy, ref_force_lazy_step,
};
use crate::kernel_heap::{KernelHeap, KernelReason};
use crate::value::{KernelCause, KernelLazyStep, KernelValue};

impl KernelCause for CauseToken {
    type Id = ObjectId;

    fn object_id(&self) -> ObjectId {
        CauseToken::object_id(self)
    }

    fn debug_object_id(&self) -> ObjectId {
        CauseToken::object_id(self)
    }
}

impl KernelValue for Value {
    type Id = ObjectId;

    fn unit() -> Self {
        Self::Unit
    }
    fn from_bool(b: bool) -> Self {
        Self::Bool(b)
    }
    fn from_int(n: i32) -> Self {
        Self::Int(n)
    }
    fn reuse_null() -> Self {
        Self::ReuseNull
    }
    fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }
    fn as_int(&self) -> Option<i32> {
        match self {
            Self::Int(n) => Some(*n),
            _ => None,
        }
    }
    fn is_unit(&self) -> bool {
        matches!(self, Self::Unit)
    }
    fn is_reuse_null(&self) -> bool {
        matches!(self, Self::ReuseNull)
    }
    fn as_object_id(&self) -> Option<ObjectId> {
        Self::object_id(self)
    }
    fn needs_heap_drop(&self) -> bool {
        !matches!(
            self,
            Self::Unit
                | Self::Bool(_)
                | Self::Int(_)
                | Self::Int8(_)
                | Self::Int16(_)
                | Self::Int64(_)
                | Self::UInt8(_)
                | Self::UInt16(_)
                | Self::UInt32(_)
                | Self::UInt64(_)
                | Self::Float(_)
                | Self::Float32(_)
                | Self::Owner(_)
                | Self::ArenaView(_)
                | Self::ReuseNull
        )
    }
    fn clone_rep(&self) -> Self {
        self.representation()
    }
    fn push_roots(self, roots: &mut Vec<Self>) {
        if self.needs_heap_drop() {
            roots.push(self);
        }
    }
}

impl KernelHeap for Heap {
    type Id = ObjectId;
    type Val = Value;
    type Cause = CauseToken;

    fn k_identity(&self) -> usize {
        self.identity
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
        self.is_byte_limit_exceeded()
    }
    fn k_clear_byte_limit_exceeded(&mut self) {
        self.clear_byte_limit_exceeded();
    }
    fn k_dup(&mut self, val: &Value) -> Result<Value, Error> {
        self.dup(val)
    }
    fn k_dup_id(&mut self, id: ObjectId) -> Result<Value, Error> {
        self.dup(&Value::Object(ObjectToken::from_raw(id)))
    }
    fn k_drop(&mut self, val: Value) -> Result<(), Error> {
        self.drop_value(val)
    }
    fn k_drop_values(&mut self, values: Vec<Value>) -> Result<(), Error> {
        self.drop_values(values)
    }
    fn k_from_float(&mut self, f: f64) -> Value {
        Value::Float(f)
    }
    fn k_as_float(&self, val: &Value) -> Result<f64, Error> {
        match val {
            Value::Float(f) => Ok(*f),
            Value::Int(i) => Ok(f64::from(*i)),
            _ => Err(Error::ExpectedFloat),
        }
    }
    fn k_alloc_string(&mut self, text: String) -> Value {
        self.allocate(Data::String(text))
    }
    fn k_construct(&mut self, tag: &str, fields: Vec<Value>) -> Result<Value, Error> {
        self.construct(tag, fields)
    }
    fn k_construct_tuple(&mut self, fields: Vec<Value>) -> Result<Value, Error> {
        self.construct("$tuple", fields)
    }
    fn k_construct_option(&mut self, val: Option<Value>) -> Result<Value, Error> {
        match val {
            Some(v) => self.construct("Prelude.Option.Some", vec![v]),
            None => self.construct("Prelude.Option.None", Vec::new()),
        }
    }
    fn k_extract_opt(&mut self, opt: Value) -> Result<Option<Value>, Error> {
        std_coop::extract_opt_value(self, opt)
    }
    fn k_peek_option(&mut self, val: &Value) -> Result<Option<Value>, Error> {
        let Value::Object(token) = val else {
            return Err(Error::ExpectedOption);
        };
        let (tag, ordinary_fields, total_fields) = match &self.object(token.id())?.data {
            Data::Tagged {
                tag,
                ordinary_fields,
                fields,
                ..
            } => (tag.as_str(), *ordinary_fields, fields.len()),
            _ => return Err(Error::ExpectedOption),
        };
        match (tag, ordinary_fields, total_fields) {
            ("Prelude.Option.Some", 1, 1) => self.project(val, 0).map(Some),
            ("Prelude.Option.None", 0, 0) => Ok(None),
            _ => Err(Error::ExpectedOption),
        }
    }
    fn k_unpack_result(&mut self, val: &Value) -> Result<Result<Value, Value>, Error> {
        let Value::Object(token) = val else {
            return Err(Error::ExpectedResult);
        };
        let Data::Tagged {
            tag,
            ordinary_fields,
            fields,
            ..
        } = &self.object(token.id())?.data
        else {
            return Err(Error::ExpectedResult);
        };
        if *ordinary_fields != 1
            || fields.len() != 1
            || !matches!(tag.as_str(), "Prelude.Result.Ok" | "Prelude.Result.Err")
        {
            return Err(Error::ExpectedResult);
        }
        let failed = tag == "Prelude.Result.Err";
        let payload = self.project(val, 0)?;
        if failed {
            Ok(Err(payload))
        } else {
            Ok(Ok(payload))
        }
    }
    fn k_project(&mut self, val: &Value, index: usize) -> Result<Value, Error> {
        self.project(val, index)
    }
    fn k_admit_ordinary(&self, val: &Value) -> Result<(), Error> {
        self.admit_ordinary(val)
    }
    fn k_list_view(&self, val: &Value) -> Result<(ObjectId, usize, usize), Error> {
        self.list_view(val)
    }
    fn k_alloc_list_slice(
        &mut self,
        backing: ObjectId,
        offset: usize,
        len: usize,
    ) -> Result<Value, Error> {
        let owned = self.dup(&Value::Object(ObjectToken::from_raw(backing)))?;
        Ok(self.allocate(Data::ListSlice {
            backing: owned,
            offset,
            len,
        }))
    }
    fn k_clone_list(&mut self, list: &Value) -> Result<Vec<Value>, Error> {
        std_coop::clone_list_values(self, list)
    }
    fn k_record_bool_field(&self, val: &Value, name: &str) -> bool {
        std_coop::record_bool_field(self, val, name)
    }
    fn k_decode_fiber_float(&self, val: &Value) -> Result<u64, Error> {
        std_coop::decode_fiber_float(val)
    }
    fn k_pack_owner(&mut self, execution: usize, index: usize) -> Value {
        Value::Owner(flick_vm_core::OwnerHandle::from_raw(
            self.identity,
            execution,
            index,
        ))
    }
    fn k_verify_owner(
        &self,
        execution: usize,
        owner_count: usize,
        val: &Value,
    ) -> Result<usize, Error> {
        let Value::Owner(owner) = val else {
            return Err(Error::ExpectedOwner);
        };
        if owner.heap() != self.identity
            || owner.execution() != execution
            || owner.index() >= owner_count
        {
            return Err(Error::ForeignOwner);
        }
        Ok(owner.index())
    }
    fn k_decode_owner_evidence(&self, val: &Value) -> Result<Option<OwnerEvidence>, Error> {
        match val {
            Value::Unit => Ok(None),
            Value::Owner(owner) => Ok(Some(OwnerEvidence::from_owner(owner))),
            _ => Err(Error::ExpectedOwner),
        }
    }
    fn k_owner_evidence_value(&mut self, ev: OwnerEvidence) -> Value {
        ev.value()
    }
    fn k_alloc_defect(&mut self, spec: DefectSpec) -> Value {
        self.allocate(Data::Defect(spec))
    }
    fn k_cause(
        &mut self,
        reasons: &[KernelReason<'_, Value>],
        fuel: &mut u64,
    ) -> Result<CauseToken, Error> {
        let mapped: Vec<Reason<'_>> = reasons
            .iter()
            .map(|r| match r {
                KernelReason::Fail(v) => Reason::Fail(v),
                KernelReason::Die(v) => Reason::Die(v),
                KernelReason::Interrupt { fiber_id } => Reason::Interrupt {
                    fiber_id: *fiber_id,
                },
            })
            .collect();
        self.cause(&mapped, fuel)
    }
    fn k_dup_cause(&mut self, cause: &CauseToken) -> Result<CauseToken, Error> {
        self.dup_cause(cause)
    }
    fn k_dup_cause_id(&mut self, id: ObjectId) -> Result<CauseToken, Error> {
        self.dup_cause_id(id)
    }
    fn k_drop_cause(&mut self, cause: CauseToken) -> Result<(), Error> {
        self.drop_cause(cause)
    }
    fn k_cause_to_val(&self, cause: CauseToken) -> Value {
        cause.into_value()
    }
    fn k_dup_cause_as_val(&mut self, cause: &CauseToken) -> Result<Value, Error> {
        self.dup_cause(cause).map(CauseToken::into_value)
    }
    fn k_val_to_cause(&self, val: Value) -> Result<CauseToken, Error> {
        CauseToken::from_cause_value(self, val)
    }
    fn k_cause_has_die(&self, cause: &CauseToken) -> Result<bool, Error> {
        Ok(self
            .cause_reasons(cause)?
            .any(|r| matches!(r, Reason::Die(_))))
    }
    fn k_cause_has_interrupt(&self, cause: &CauseToken) -> Result<bool, Error> {
        Ok(self
            .cause_reasons(cause)?
            .any(|r| matches!(r, Reason::Interrupt { .. })))
    }
    fn k_cause_has_interrupts_only(&self, cause: &CauseToken) -> Result<bool, Error> {
        let rs: Vec<_> = self.cause_reasons(cause)?.collect();
        Ok(!rs.is_empty() && rs.iter().all(|r| matches!(r, Reason::Interrupt { .. })))
    }
    fn k_cause_single_fail(&mut self, cause: &CauseToken) -> Result<Option<Value>, Error> {
        let Some(rep) = self.ordinary_failure(cause)?.map(Value::representation) else {
            return Ok(None);
        };
        self.dup(&rep).map(Some)
    }
    fn k_cause_first_fail(
        &mut self,
        cause: &CauseToken,
        fuel: &mut u64,
    ) -> Result<Option<Value>, Error> {
        let Some(rep) = self.first_fail(cause, fuel)? else {
            return Ok(None);
        };
        self.dup(&rep).map(Some)
    }
    fn k_cause_error(&self, cause: &CauseToken) -> Result<Error, Error> {
        self.cause_error(cause)
    }
    fn k_elect_failure(
        &mut self,
        cause: &CauseToken,
        fuel: &mut u64,
    ) -> Result<Option<CauseToken>, Error> {
        self.elect_failure(cause, fuel)
    }
    fn k_join_causes(
        &mut self,
        left: &CauseToken,
        right: &CauseToken,
        fuel: &mut u64,
    ) -> Result<CauseToken, Error> {
        primitives::join_causes(self, left, right, &mut FuelCounter(fuel))
    }
    fn k_concat_causes(
        &mut self,
        left: &CauseToken,
        right: &CauseToken,
        fuel: &mut u64,
    ) -> Result<CauseToken, Error> {
        primitives::concat_causes(self, left, right, &mut FuelCounter(fuel))
    }
    fn k_fails_to_dies_cause(
        &mut self,
        cause: &CauseToken,
        fuel: &mut u64,
    ) -> Result<CauseToken, Error> {
        primitives::fails_to_dies_cause(self, cause, &mut FuelCounter(fuel))
    }
    fn k_without_interrupts_cause(
        &mut self,
        cause: &CauseToken,
        fuel: &mut u64,
    ) -> Result<Option<CauseToken>, Error> {
        primitives::without_interrupts_cause(self, cause, &mut FuelCounter(fuel))
    }
    fn k_strip_fail_and_add_interrupt(
        &mut self,
        prev: Option<&CauseToken>,
        fiber_id: Option<usize>,
        fuel: &mut u64,
    ) -> Result<CauseToken, Error> {
        primitives::strip_fail_and_add_interrupt(self, prev, fiber_id, &mut FuelCounter(fuel))
    }
    fn k_first_defect_message(&self, cause_id: ObjectId) -> Result<Option<String>, Error> {
        primitives::first_defect_message(self, cause_id)
    }
    fn k_raised_defect(&self, cause: &CauseToken) -> Result<Option<bool>, Error> {
        raised_defect(self, cause)
    }
    fn k_alloc_arena(&mut self, execution: usize) -> (ObjectId, Value, Value) {
        let root = self.allocate(Data::Arena {
            execution,
            contents: Vec::new(),
            block: None,
        });
        let id = root.object_id().expect("arena id");
        (id, Value::Arena(ArenaHandle::from_raw(id, execution)), root)
    }
    fn k_arena_push(
        &mut self,
        execution: usize,
        arena_val: &Value,
        item: Value,
    ) -> Result<Value, Result<DefectSpec, Error>> {
        ref_arena_push(self, execution, arena_val, item)
    }
    fn k_arena_get(
        &mut self,
        execution: usize,
        view_val: &Value,
    ) -> Result<Value, Result<DefectSpec, Error>> {
        ref_arena_get(self, execution, view_val)
    }
    fn k_arena_close(
        &mut self,
        arena_root: &Value,
        detached: &mut Vec<Value>,
    ) -> Result<(), Error> {
        let id = arena_root.object_id().ok_or(Error::ExpectedArena)?;
        let Data::Arena {
            contents, block, ..
        } = &mut self.object_mut(id)?.data
        else {
            return Err(Error::ExpectedArena);
        };
        *block = None;
        detached.extend(mem::take(contents));
        Ok(())
    }
    fn k_pool_reclaim(&mut self, slot: &Value, owner: usize) -> Result<(), Error> {
        buffer_pools::reclaim(self, slot, owner)
    }
    fn k_alloc_cell(&mut self, execution: usize, contents: Value) -> (Value, Value) {
        let root = self.allocate(Data::Cell {
            execution,
            contents: Some(contents),
        });
        let id = root.object_id().expect("cell id");
        (Value::Cell(CellHandle::from_raw(id, execution)), root)
    }
    fn k_cell_read(&mut self, execution: usize, val: &Value) -> Result<Value, Error> {
        let Value::Cell(h) = val else {
            return Err(Error::ExpectedCell);
        };
        let rep = self.cell_contents(execution, h)?.representation();
        self.dup(&rep)
    }
    fn k_cell_write(
        &mut self,
        execution: usize,
        val: &Value,
        replacement: Value,
    ) -> Result<Value, Error> {
        let Value::Cell(h) = val else {
            let _ = self.drop_value(replacement);
            return Err(Error::ExpectedCell);
        };
        let h = CellHandle::from_raw(h.id(), h.execution());
        Ok(mem::replace(
            self.cell_contents_mut(execution, &h)?,
            replacement,
        ))
    }
    fn k_cell_same(&self, execution: usize, l: &Value, r: &Value) -> Result<bool, Error> {
        let (Value::Cell(lc), Value::Cell(rc)) = (l, r) else {
            return Err(Error::ExpectedCell);
        };
        self.cell_contents(execution, lc)?;
        self.cell_contents(execution, rc)?;
        Ok(lc == rc)
    }
    fn k_apply_modify_pair(
        &mut self,
        execution: usize,
        cell_id: ObjectId,
        pair_val: Value,
    ) -> Result<Value, Error> {
        ref_apply_modify_pair(
            self,
            execution,
            &CellHandle::from_raw(cell_id, execution),
            pair_val,
        )
    }
    fn k_detach_cell(&mut self, root: &Value, detached: &mut Vec<Value>) -> Result<bool, Error> {
        let Value::Object(tok) = root else {
            return Err(Error::ExpectedCell);
        };
        self.detach_mutable_root(tok.id(), detached)
    }
    fn k_detach_var(&mut self, root: &Value, detached: &mut Vec<Value>) -> Result<(), Error> {
        if let Value::Object(tok) = root {
            let _ = self.detach_mutable_root(tok.id(), detached);
        }
        Ok(())
    }
    fn k_alloc_lazy(
        &mut self,
        execution: usize,
        local_owner: Option<usize>,
        task: Value,
    ) -> (Value, Value) {
        let root = self.allocate(Data::Lazy {
            execution,
            local_owner,
            state: Some(LazyState::Pending(task)),
        });
        let id = root.object_id().expect("lazy id");
        (Value::Lazy(LazyHandle::from_raw(id, execution)), root)
    }
    fn k_force_lazy_step(
        &mut self,
        execution: usize,
        handle_val: &Value,
        active_fiber: usize,
        has_reset_frame: bool,
    ) -> Result<(ObjectId, usize, KernelLazyStep<Value, CauseToken>), Error> {
        ref_force_lazy_step(self, execution, handle_val, active_fiber, has_reset_frame)
    }
    fn k_complete_lazy_ok(
        &mut self,
        execution: usize,
        lazy_id: ObjectId,
        cached: Value,
    ) -> Result<Option<Value>, Error> {
        let slot = self.lazy_state_mut(execution, &LazyHandle::from_raw(lazy_id, execution))?;
        Ok(match slot.replace(LazyState::DoneOk(cached)) {
            Some(
                LazyState::Running { task, .. } | LazyState::RunningLocal { task: Some(task) },
            ) => Some(task),
            _ => None,
        })
    }
    fn k_complete_lazy_cause(
        &mut self,
        execution: usize,
        lazy_id: ObjectId,
        cause: CauseToken,
    ) -> Result<Option<Value>, Error> {
        let slot = self.lazy_state_mut(execution, &LazyHandle::from_raw(lazy_id, execution))?;
        Ok(match slot.replace(LazyState::DoneCause(cause)) {
            Some(
                LazyState::Running { task, .. } | LazyState::RunningLocal { task: Some(task) },
            ) => Some(task),
            _ => None,
        })
    }
    fn k_handoff_lazy(
        &mut self,
        execution: usize,
        lazy_id: ObjectId,
        next_fiber: usize,
    ) -> Result<Option<(usize, Value)>, Error> {
        let slot = self.lazy_state_mut(execution, &LazyHandle::from_raw(lazy_id, execution))?;
        let task_rep = if let Some(LazyState::Running { task, owner }) = slot {
            *owner = next_fiber;
            Some(task.representation())
        } else {
            None
        };
        task_rep
            .map(|rep| Ok((execution, self.dup(&rep)?)))
            .transpose()
    }
    fn k_reset_lazy_pending(&mut self, execution: usize, lazy_id: ObjectId) -> Result<(), Error> {
        let slot = self.lazy_state_mut(execution, &LazyHandle::from_raw(lazy_id, execution))?;
        if let Some(
            LazyState::Running { task, .. } | LazyState::RunningLocal { task: Some(task) },
        ) = slot.take()
        {
            *slot = Some(LazyState::Pending(task));
        }
        Ok(())
    }
    fn k_detach_lazy(&mut self, root: &Value, detached: &mut Vec<Value>) -> Result<(), Error> {
        ref_detach_lazy(self, root, detached)
    }
}
