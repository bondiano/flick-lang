//! Representation traits abstracting values, heaps, registers, and frames
//! across the Reference interpreter and Engine register bytecode machine
//! (including future flat Engine heap representations).

use std::sync::Arc;

use flick_core::ir::memory::CellLayout;
use flick_vm_core::heap::record_update;
use flick_vm_core::{
    ArenaHandle, CauseToken, CellHandle, ClosureParts, Data, DictLabelId, DictionaryValue, Error,
    Heap, IteratorHandle, IteratorState, LazyHandle, LazyState, ObjectId, ObjectToken, Reason,
    RecordShape, Stats, Value, VarHandle,
};

/// Value representation stored in VM registers, handler stacks, scopes, and
/// async records.
///
/// Reference uses [`Value`] directly; Engine uses `RegVal` (compact unboxed
/// scalars + `StaticClosure` handles + boxed `Value` fallback).
pub trait KernelValue: Sized {
    /// Returns the unit value.
    fn unit() -> Self;

    /// Boxes a boolean scalar.
    fn from_bool(b: bool) -> Self;

    /// Boxes a 32-bit signed integer scalar.
    fn from_int(n: i32) -> Self;

    /// Boxes a 64-bit IEEE float scalar.
    fn from_float(f: f64) -> Self;

    /// Returns the reuse-null sentinel token used by `reuse ... null`.
    fn reuse_null() -> Self;

    /// Wraps a cold [`Value`] into this tier's value representation.
    fn from_value(value: Value) -> Self;

    /// Extracts a cold [`Value`] representation if this value does not require
    /// closure materialization.
    fn try_as_value_rep(&self) -> Option<Value>;

    /// Inspects whether this value is a boolean scalar.
    fn as_bool(&self) -> Option<bool>;

    /// Inspects whether this value is an `i32` scalar.
    fn as_int(&self) -> Option<i32>;

    /// Returns the heap [`ObjectId`] if this value references a counted heap
    /// object.
    fn as_object_id(&self) -> Option<ObjectId>;

    /// Returns `true` if dropping this representation must release a counted
    /// heap reference.
    fn needs_heap_drop(&self) -> bool;

    /// Duplicates the value representation without altering heap refcounts.
    #[must_use]
    fn clone_rep(&self) -> Self;

    /// Pushes any owned heap [`Value`] roots into `roots` for teardown/GC.
    fn push_roots(self, roots: &mut Vec<Value>);
}

impl KernelValue for Value {
    #[inline]
    fn unit() -> Self {
        Self::Unit
    }

    #[inline]
    fn from_bool(b: bool) -> Self {
        Self::Bool(b)
    }

    #[inline]
    fn from_int(n: i32) -> Self {
        Self::Int(n)
    }

    #[inline]
    fn from_float(f: f64) -> Self {
        Self::Float(f)
    }

    #[inline]
    fn reuse_null() -> Self {
        Self::ReuseNull
    }

    #[inline]
    fn from_value(value: Value) -> Self {
        value
    }

    #[inline]
    fn try_as_value_rep(&self) -> Option<Value> {
        Some(self.representation())
    }

    #[inline]
    fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }

    #[inline]
    fn as_int(&self) -> Option<i32> {
        match self {
            Self::Int(n) => Some(*n),
            _ => None,
        }
    }

    #[inline]
    fn as_object_id(&self) -> Option<ObjectId> {
        self.object_id()
    }

    #[inline]
    fn needs_heap_drop(&self) -> bool {
        matches!(self, Self::Object(_))
    }

    #[inline]
    fn clone_rep(&self) -> Self {
        self.representation()
    }

    #[inline]
    fn push_roots(self, roots: &mut Vec<Value>) {
        if self.is_aggregate() || matches!(self, Self::Object(_)) {
            roots.push(self);
        }
    }
}

/// Heap operations abstracting object ownership, construction, projection,
/// cells, owners, arenas, lazy thunks, iterators, and byte limits.
///
/// Implemented directly for [`Heap`] today and structured so future flat
/// Engine heap designs can implement it without rewriting semantic logic.
pub trait KernelHeap {
    /// Increments the reference count of `val` if it is a heap object and
    /// returns an owned handle/value.
    fn k_dup(&mut self, val: &Value) -> Result<Value, Error>;

    /// Increments the reference count of an [`ObjectId`].
    fn k_dup_object(&mut self, id: ObjectId) -> Result<ObjectToken, Error>;

    /// Decrements the reference count of `val` if it is a heap object.
    fn k_drop(&mut self, val: Value) -> Result<(), Error>;

    /// Drops every value in `values`.
    fn k_drop_values(&mut self, values: Vec<Value>) -> Result<(), Error>;

    /// Decrements the reference count of an [`ObjectToken`].
    fn k_drop_object(&mut self, token: ObjectToken) -> Result<(), Error>;

    /// Inspects immutable [`Data`] stored at `id`.
    fn k_data(&self, id: ObjectId) -> Result<&Data, Error>;

    /// Allocates an arbitrary [`Data`] node.
    fn k_allocate(&mut self, data: Data) -> Value;

    /// Allocates a constructor object without extra dictionaries.
    fn k_construct(&mut self, con: &str, fields: Vec<Value>) -> Result<Value, Error>;

    /// Allocates a constructor object with attached dictionary values.
    fn k_construct_with_dicts(
        &mut self,
        con: &str,
        fields: Vec<Value>,
        dicts: Vec<Value>,
    ) -> Result<Value, Error>;

    /// Reuses `candidate` for a tagged constructor if unique and compatible.
    fn k_reuse(
        &mut self,
        candidate: Value,
        tag: &str,
        fields: Vec<Value>,
        dicts: Vec<Value>,
        layout: Option<CellLayout>,
    ) -> Result<Value, Error>;

    /// Projects constructor field `index` from `val`, duplicating its value.
    fn k_project(&mut self, val: &Value, index: usize) -> Result<Value, Error>;

    /// Borrows constructor field `index` from `val`.
    fn k_field<'a>(&'a self, val: &'a Value, index: usize) -> Result<&'a Value, Error>;

    /// Borrows a named field from record `val`.
    fn k_named_field<'a>(&'a self, val: &'a Value, name: &str) -> Result<&'a Value, Error>;

    /// Projects a named field (or `_tag`) from `val`, returning an owned value.
    fn k_project_named(&mut self, val: &Value, name: &str) -> Result<Value, Error>;

    /// Allocates a record object from field `(name, value)` pairs.
    fn k_record_construct(&mut self, fields: Vec<(String, Value)>) -> Result<Value, Error>;

    /// Updates a record object (base followed by replacement fields matching `labels`).
    fn k_record_update_labels(
        &mut self,
        operands: &mut Vec<Value>,
        labels: &[String],
        fuel: &mut u64,
    ) -> Result<Value, Error>;

    /// Allocates a record with a pre-interned [`RecordShape`].
    fn k_alloc_shaped_record(
        &mut self,
        shape: Arc<RecordShape>,
        values: Vec<Value>,
    ) -> Result<Value, Error>;

    /// Inspects closure metadata of `val` if it is a closure.
    fn k_closure(&self, val: &Value) -> Option<ClosureParts>;

    /// Allocates a closure object on the heap.
    fn k_alloc_closure(&mut self, data: Data) -> Value {
        self.k_allocate(data)
    }

    /// Allocates a dictionary value object.
    fn k_dict(&mut self, entries: Vec<(DictLabelId, DictionaryValue)>) -> Value;

    /// Reads cell contents inside `execution`.
    fn k_cell_contents(&self, execution: usize, cell: &CellHandle) -> Result<&Value, Error>;

    /// Mutably accesses cell contents inside `execution`.
    fn k_cell_contents_mut(
        &mut self,
        execution: usize,
        cell: &CellHandle,
    ) -> Result<&mut Value, Error>;

    /// Reads arena contents inside `execution`.
    fn k_arena_contents(&self, execution: usize, arena: &ArenaHandle) -> Result<&[Value], Error>;

    /// Mutably accesses arena contents inside `execution`.
    fn k_arena_contents_mut(
        &mut self,
        execution: usize,
        arena: &ArenaHandle,
    ) -> Result<&mut Vec<Value>, Error>;

    /// Reads variable slot contents inside `execution`.
    fn k_var_contents(&self, execution: usize, var: &VarHandle) -> Result<&Value, Error>;

    /// Mutably accesses variable slot contents inside `execution`.
    fn k_var_contents_mut(
        &mut self,
        execution: usize,
        var: &VarHandle,
    ) -> Result<&mut Value, Error>;

    /// Mutably accesses an active lazy thunk slot.
    fn k_lazy_slot_mut(
        &mut self,
        execution: usize,
        lazy: &LazyHandle,
    ) -> Result<(&mut Option<LazyState>, Option<usize>), Error>;

    /// Detaches owned contents of a mutable root (`Cell` or `LocalArray`) before
    /// execution teardown, returning whether a counted `Ref` payload was detached.
    fn k_detach_mutable_root(
        &mut self,
        id: ObjectId,
        detached: &mut Vec<Value>,
    ) -> Result<bool, Error>;

    /// Mutably accesses an iterator state.
    fn k_iter_state_mut(
        &mut self,
        execution: usize,
        iter: &IteratorHandle,
    ) -> Result<&mut IteratorState, Error>;

    /// Returns `(backing_id, offset, len)` for a list `val`.
    fn k_list_view(&self, val: &Value) -> Result<(ObjectId, usize, usize), Error>;

    /// Allocates a [`CauseToken`] from borrowed reasons.
    fn k_cause(&mut self, reasons: &[Reason<'_>], fuel: &mut u64) -> Result<CauseToken, Error>;

    /// Duplicates a [`CauseToken`].
    fn k_dup_cause(&mut self, cause: &CauseToken) -> Result<CauseToken, Error>;

    /// Drops a [`CauseToken`].
    fn k_drop_cause(&mut self, cause: CauseToken) -> Result<(), Error>;

    /// Elects a winning defect when a cause mixes failures and defects.
    fn k_elect_failure(
        &mut self,
        cause: &CauseToken,
        fuel: &mut u64,
    ) -> Result<Option<CauseToken>, Error>;

    /// Returns the ordinary single failure payload if `cause` is a single fail.
    fn k_ordinary_failure(&self, cause: &CauseToken) -> Result<Option<&Value>, Error>;

    /// Returns current heap byte limit, if configured.
    fn k_byte_limit(&self) -> Option<usize>;

    /// Sets the heap byte limit.
    fn k_set_byte_limit(&mut self, limit: Option<usize>);

    /// Returns whether the heap byte limit was exceeded.
    fn k_byte_limit_exceeded(&self) -> bool;

    /// Clears any latched byte-limit-exceeded flag.
    fn k_clear_byte_limit_exceeded(&mut self);

    /// Returns current heap allocation statistics.
    fn k_stats(&self) -> Stats;
}

impl KernelHeap for Heap {
    fn k_dup(&mut self, val: &Value) -> Result<Value, Error> {
        self.dup(val)
    }

    fn k_dup_object(&mut self, id: ObjectId) -> Result<ObjectToken, Error> {
        self.dup_object(id)
    }

    fn k_drop(&mut self, val: Value) -> Result<(), Error> {
        self.drop_value(val)
    }

    fn k_drop_values(&mut self, values: Vec<Value>) -> Result<(), Error> {
        self.drop_values(values)
    }

    fn k_drop_object(&mut self, token: ObjectToken) -> Result<(), Error> {
        self.drop_object(token)
    }

    fn k_data(&self, id: ObjectId) -> Result<&Data, Error> {
        self.object(id).map(|obj| &obj.data)
    }

    fn k_allocate(&mut self, data: Data) -> Value {
        self.allocate(data)
    }

    fn k_construct(&mut self, con: &str, fields: Vec<Value>) -> Result<Value, Error> {
        self.construct(con, fields)
    }

    fn k_construct_with_dicts(
        &mut self,
        con: &str,
        fields: Vec<Value>,
        dicts: Vec<Value>,
    ) -> Result<Value, Error> {
        self.construct_with_dicts(con, fields, dicts)
    }

    fn k_reuse(
        &mut self,
        candidate: Value,
        tag: &str,
        fields: Vec<Value>,
        dicts: Vec<Value>,
        layout: Option<CellLayout>,
    ) -> Result<Value, Error> {
        self.reuse_with_dicts_and_layout(candidate, tag, fields, dicts, layout)
    }

    fn k_project(&mut self, val: &Value, index: usize) -> Result<Value, Error> {
        self.project(val, index)
    }

    fn k_field<'a>(&'a self, val: &'a Value, index: usize) -> Result<&'a Value, Error> {
        self.field(val, index)
    }

    fn k_named_field<'a>(&'a self, val: &'a Value, name: &str) -> Result<&'a Value, Error> {
        self.named_field(val, name)
    }

    fn k_project_named(&mut self, val: &Value, name: &str) -> Result<Value, Error> {
        self.project_named(val, name)
    }

    fn k_record_construct(&mut self, fields: Vec<(String, Value)>) -> Result<Value, Error> {
        self.record(fields)
    }

    fn k_record_update_labels(
        &mut self,
        operands: &mut Vec<Value>,
        labels: &[String],
        fuel: &mut u64,
    ) -> Result<Value, Error> {
        record_update::update_labels(self, operands, labels, fuel)
    }

    fn k_alloc_shaped_record(
        &mut self,
        shape: Arc<RecordShape>,
        values: Vec<Value>,
    ) -> Result<Value, Error> {
        self.allocate_shaped_record(shape, values)
    }

    fn k_closure(&self, val: &Value) -> Option<ClosureParts> {
        self.closure_parts(val)
    }

    fn k_dict(&mut self, entries: Vec<(DictLabelId, DictionaryValue)>) -> Value {
        self.allocate(Data::Dictionary(entries))
    }

    fn k_cell_contents(&self, execution: usize, cell: &CellHandle) -> Result<&Value, Error> {
        self.cell_contents(execution, cell)
    }

    fn k_cell_contents_mut(
        &mut self,
        execution: usize,
        cell: &CellHandle,
    ) -> Result<&mut Value, Error> {
        self.cell_contents_mut(execution, cell)
    }

    fn k_arena_contents(&self, execution: usize, arena: &ArenaHandle) -> Result<&[Value], Error> {
        self.arena_contents(execution, arena).map(Vec::as_slice)
    }

    fn k_arena_contents_mut(
        &mut self,
        execution: usize,
        arena: &ArenaHandle,
    ) -> Result<&mut Vec<Value>, Error> {
        self.arena_contents_mut(execution, arena)
    }

    fn k_var_contents(&self, execution: usize, var: &VarHandle) -> Result<&Value, Error> {
        self.var_contents(execution, var)
    }

    fn k_var_contents_mut(
        &mut self,
        execution: usize,
        var: &VarHandle,
    ) -> Result<&mut Value, Error> {
        self.var_contents_mut(execution, var)
    }

    fn k_lazy_slot_mut(
        &mut self,
        execution: usize,
        lazy: &LazyHandle,
    ) -> Result<(&mut Option<LazyState>, Option<usize>), Error> {
        self.lazy_slot_mut(execution, lazy)
    }

    fn k_detach_mutable_root(
        &mut self,
        id: ObjectId,
        detached: &mut Vec<Value>,
    ) -> Result<bool, Error> {
        self.detach_mutable_root(id, detached)
    }

    fn k_iter_state_mut(
        &mut self,
        execution: usize,
        iter: &IteratorHandle,
    ) -> Result<&mut IteratorState, Error> {
        self.iterator_state_mut(execution, iter)
    }

    fn k_list_view(&self, val: &Value) -> Result<(ObjectId, usize, usize), Error> {
        self.list_view(val)
    }

    fn k_cause(&mut self, reasons: &[Reason<'_>], fuel: &mut u64) -> Result<CauseToken, Error> {
        self.cause(reasons, fuel)
    }

    fn k_dup_cause(&mut self, cause: &CauseToken) -> Result<CauseToken, Error> {
        self.dup_cause(cause)
    }

    fn k_drop_cause(&mut self, cause: CauseToken) -> Result<(), Error> {
        self.drop_cause(cause)
    }

    fn k_elect_failure(
        &mut self,
        cause: &CauseToken,
        fuel: &mut u64,
    ) -> Result<Option<CauseToken>, Error> {
        self.elect_failure(cause, fuel)
    }

    fn k_ordinary_failure(&self, cause: &CauseToken) -> Result<Option<&Value>, Error> {
        self.ordinary_failure(cause)
    }

    fn k_byte_limit(&self) -> Option<usize> {
        self.byte_limit()
    }

    fn k_set_byte_limit(&mut self, limit: Option<usize>) {
        self.set_byte_limit(limit);
    }

    fn k_byte_limit_exceeded(&self) -> bool {
        self.is_byte_limit_exceeded()
    }

    fn k_clear_byte_limit_exceeded(&mut self) {
        self.clear_byte_limit_exceeded();
    }

    fn k_stats(&self) -> Stats {
        self.stats()
    }
}

/// Abstract register/slot bank for moving values without exposing Reference
/// `Locals` vs Engine `Vec<RegVal>`.
pub trait KernelRegs<V: KernelValue> {
    /// Reads register/slot `slot` without transferring ownership.
    fn get_reg(&self, slot: usize) -> Option<&V>;

    /// Writes `value` into `slot`.
    fn set_reg(&mut self, slot: usize, value: V);

    /// Takes ownership of `slot`, replacing it with unit/empty.
    fn take_reg(&mut self, slot: usize) -> V;
}

/// Abstract call frame stack and unwinding hooks.
pub trait KernelFrames {
    /// Current call-stack depth.
    fn depth(&self) -> usize;

    /// Returns whether the call stack is empty.
    fn is_empty(&self) -> bool {
        self.depth() == 0
    }
}
