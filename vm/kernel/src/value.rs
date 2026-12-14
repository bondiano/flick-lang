//! Engine-independent value, cause, register, and frame traits for the
//! shared Flick VM semantic kernel.

use std::fmt;

use flick_core::ir::memory::CodeId;
use flick_vm_core::{Error, ObjectId};

/// Linear cause handle tracked by `KernelHeap` and VM hosts.
pub trait KernelCause: Sized + fmt::Debug {
    type Id: Copy + Eq + Ord + fmt::Debug;

    /// Returns the heap object identifier of this cause.
    fn object_id(&self) -> Self::Id;

    /// Returns a debugger-compatible [`ObjectId`].
    fn debug_object_id(&self) -> ObjectId;
}

/// Abstract VM register/operand value shared across Reference (`Value`) and
/// Engine (`FlatVal`).
pub trait KernelValue: Sized + fmt::Debug {
    type Id: Copy + Eq + Ord + fmt::Debug;

    /// Returns the unit value.
    fn unit() -> Self;

    /// Boxes a boolean scalar.
    fn from_bool(b: bool) -> Self;

    /// Boxes a 32-bit signed integer scalar.
    fn from_int(n: i32) -> Self;

    /// Returns the reuse-null sentinel token used by `reuse ... null`.
    fn reuse_null() -> Self;

    /// Extracts a boolean if this value is a boolean immediate.
    fn as_bool(&self) -> Option<bool>;

    /// Extracts a 32-bit signed integer if this value is an `Int` immediate.
    fn as_int(&self) -> Option<i32>;

    /// Returns `true` if this value is unit.
    fn is_unit(&self) -> bool;

    /// Returns `true` if this value is the `reuse_null` sentinel.
    fn is_reuse_null(&self) -> bool;

    /// Returns the heap object identifier if this value references a counted heap
    /// object.
    fn as_object_id(&self) -> Option<Self::Id>;

    /// Returns `true` if dropping this value may require decrementing a heap RC.
    fn needs_heap_drop(&self) -> bool;

    /// Clones a non-owning representation/copy (reference count is NOT incremented).
    #[must_use]
    fn clone_rep(&self) -> Self;

    /// Appends any owned heap value roots held by `self` into `roots`.
    fn push_roots(self, roots: &mut Vec<Self>);
}

#[derive(Debug)]
pub enum KernelLanguageExit<V, C> {
    Success(V),
    Failure(C),
}

#[derive(Debug)]
pub enum KernelOutcome<V, C> {
    Returned(V),
    Raised(V),
    Failed(C),
    Fault(Error),
}

#[derive(Clone, Debug)]
pub enum KernelExitData<V> {
    Success(V),
    Failure(V),
}

#[derive(Clone, Debug)]
pub enum KernelSeqKind<V> {
    ListBacking(V),
    Generator { code: CodeId, limit: Option<usize> },
}

#[derive(Clone, Debug)]
pub enum KernelSeqNext<V> {
    Element(V),
    Exhausted,
    DriveGenerator(usize),
}

#[derive(Clone, Debug)]
pub enum KernelLazyStep<V, C> {
    Return(V),
    FailCause(C),
    Wait,
    Start(V),
}

#[derive(Debug)]
pub enum KernelContextOutcome<V> {
    Value(V),
    Defect(flick_vm_core::DefectSpec),
}

/// Abstract register file holding `V` slots for shared kernel operations.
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
