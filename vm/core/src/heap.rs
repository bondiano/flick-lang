//! A counted heap for the explicit ownership IR, independent of Rust `Rc`.
//!
//! This executes `dup`/`drop`/`reuse` exactly as written. A successful return
//! transfers an owned token to the caller; [`Heap::finish`] only checks for
//! leaks and never sweeps them.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::iter;
use std::mem;
use std::str;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::{error, fmt};

use flick_core::ir::Lit;
use flick_core::ir::memory::{self, CellLayout, Local, ValueRep};
use regex_automata::meta::Regex;

use crate::arena_block::ArenaBlock;
use crate::causes::{self, CauseToken, DefectSpec};
use crate::cli_data::{CliMultiplicity, CliSpec};
use crate::dict_labels::DictLabelId;
use crate::flat::FlatHeap;
use crate::native_handle::NativeHandle;
use crate::record_shapes::{RecordShapeConfig, ShapeTransitions};
use crate::ref_collection::RefSchedule;
use crate::sandbox::{Capability, LimitKind};
use crate::shared_bytes::SharedBytes;
use crate::storage_bytes::{Count, Reserved, StorageBytes};

mod local_array;
pub mod patterns;
mod record_fields;
#[cfg(all(test, feature = "record-shapes"))]
mod record_fields_tests;
pub mod record_update;
mod ref_collection;
mod shape_pool;
pub mod transient_session;

pub use record_fields::{RecordFields, RecordShape};
pub use transient_session::{TransientSessionData, TrieChild, TrieSessNode};

/// A closure's code and its captures, as representations
/// ([`Heap::closure_parts`]).
pub type ClosureParts = (memory::CodeId, Vec<Value>);

/// Checks internal metadata before any semantic prefix slicing or suffix
/// arithmetic. Destruction deliberately walks ALL physical fields instead.
pub fn tagged_boundary(tag: &str, ordinary: usize, physical: usize) -> Result<(), Error> {
    if ordinary > physical {
        return Err(Error::InvalidTaggedBoundary { ordinary, physical });
    }
    if ordinary != physical && matches!(tag, "$tuple" | "$list" | "$match") {
        return Err(Error::ReservedConstructorEvidence(tag.into()));
    }
    Ok(())
}

/// Checks whether a tagged constructor name equals `"{module}.{ty}.{name}"` without allocating.
#[must_use]
pub fn tag_eq_con_parts(tag: &str, module: &str, ty: &str, name: &str) -> bool {
    tag.strip_prefix(module)
        .and_then(|s| s.strip_prefix('.'))
        .and_then(|s| s.strip_prefix(ty))
        .and_then(|s| s.strip_prefix('.'))
        == Some(name)
}

/// Charges actual interpreter work before performing it. Cleanup never
/// needs fuel, and exhaustion does not consume more than remains.
pub fn charge_fuel_u64(fuel: &mut u64, amount: usize) -> Result<(), Error> {
    let amount = u64::try_from(amount).map_err(|_| Error::OutOfFuel)?;
    *fuel = fuel.checked_sub(amount).ok_or(Error::OutOfFuel)?;
    Ok(())
}

/// An allocation's identity includes its heap and generation. Recycled backing
/// slots increment their generation, so a stale or foreign handle can never
/// silently name a later allocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ObjectId {
    heap: usize,
    index: usize,
    generation: usize,
}

impl ObjectId {
    #[doc(hidden)]
    #[must_use]
    pub const fn for_tests(index: usize) -> Self {
        Self {
            heap: 0,
            index,
            generation: 0,
        }
    }

    #[doc(hidden)]
    #[must_use]
    pub const fn from_raw(heap: usize, index: usize, generation: usize) -> Self {
        Self {
            heap,
            index,
            generation,
        }
    }
}

/// An owned reference issued only by the counted heap. The private payload
/// prevents reconstructing ownership from a diagnostic [`ObjectId`]. This
/// type intentionally implements neither `Clone` nor `Copy`.
///
/// ```compile_fail,E0451
/// use flick_vm_core::{Heap, ObjectToken};
/// let mut heap = Heap::new();
/// let value = heap.construct("Value", vec![]).unwrap();
/// let id = value.object_id().unwrap();
/// let _ = ObjectToken { id };
/// ```
///
/// ```compile_fail,E0277
/// use flick_vm_core::{Heap, Value};
/// let mut heap = Heap::new();
/// let Value::Object(token) = heap.construct("Value", vec![]).unwrap() else { unreachable!() };
/// let _ = Clone::clone(&token);
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct ObjectToken {
    pub(crate) id: ObjectId,
}

impl ObjectToken {
    /// Returns the diagnostic [`ObjectId`] of this token without duplicating ownership.
    #[must_use]
    pub const fn id(&self) -> ObjectId {
        self.id
    }

    #[doc(hidden)]
    #[must_use]
    pub const fn from_raw(id: ObjectId) -> Self {
        Self { id }
    }
}

/// A non-owning capability for a cell owned by one execution's root arena.
/// Copying this capability never owns the contents or extends arena life.
/// Its payload remains private so access always goes through the checked
/// execution machinery, and releasing a closed handle never reads storage.
#[derive(Clone, Debug)]
pub struct CellHandle {
    pub(crate) id: ObjectId,
    pub(crate) execution: usize,
    // Only the witness is shared. It has no pointer back to the heap.
    witness: Option<Arc<()>>,
}

impl PartialEq for CellHandle {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id && self.execution == other.execution
    }
}

impl Eq for CellHandle {}

impl CellHandle {
    #[must_use]
    pub const fn id(&self) -> ObjectId {
        self.id
    }

    #[must_use]
    pub const fn execution(&self) -> usize {
        self.execution
    }

    #[doc(hidden)]
    #[must_use]
    pub const fn from_raw(id: ObjectId, execution: usize) -> Self {
        Self {
            id,
            execution,
            witness: None,
        }
    }
}

/// Nonowning lexical owner identity; validated against one running machine.
#[derive(Debug, PartialEq, Eq)]
pub struct OwnerHandle {
    pub(crate) heap: usize,
    pub(crate) execution: usize,
    pub(crate) index: usize,
}

impl OwnerHandle {
    #[must_use]
    pub const fn heap(&self) -> usize {
        self.heap
    }

    #[must_use]
    pub const fn execution(&self) -> usize {
        self.execution
    }

    #[must_use]
    pub const fn index(&self) -> usize {
        self.index
    }

    #[doc(hidden)]
    #[must_use]
    pub const fn from_raw(heap: usize, execution: usize, index: usize) -> Self {
        Self {
            heap,
            execution,
            index,
        }
    }
}

/// Nonowning arena identity. Retention does not keep its storage alive.
#[derive(Debug, PartialEq, Eq)]
pub struct ArenaHandle {
    pub(crate) id: ObjectId,
    pub(crate) execution: usize,
}

impl ArenaHandle {
    #[must_use]
    pub const fn id(&self) -> ObjectId {
        self.id
    }

    #[must_use]
    pub const fn execution(&self) -> usize {
        self.execution
    }

    #[doc(hidden)]
    #[must_use]
    pub const fn from_raw(id: ObjectId, execution: usize) -> Self {
        Self { id, execution }
    }
}

/// Nonowning index into an arena. Dropping a stale view reads no storage.
#[derive(Debug, PartialEq, Eq)]
pub struct ArenaView {
    pub(crate) arena: ArenaHandle,
    pub(crate) index: usize,
}

impl ArenaView {
    #[must_use]
    pub const fn arena(&self) -> &ArenaHandle {
        &self.arena
    }

    #[must_use]
    pub const fn index(&self) -> usize {
        self.index
    }

    #[doc(hidden)]
    #[must_use]
    pub const fn from_raw(arena: ArenaHandle, index: usize) -> Self {
        Self { arena, index }
    }
}

/// Nonowning handle to a frame-owned mutable local variable (`let mut`).
#[derive(Debug, PartialEq, Eq)]
pub struct VarHandle {
    pub(crate) id: ObjectId,
    pub(crate) execution: usize,
}

impl VarHandle {
    #[must_use]
    pub const fn id(&self) -> ObjectId {
        self.id
    }

    #[must_use]
    pub const fn execution(&self) -> usize {
        self.execution
    }

    #[doc(hidden)]
    #[must_use]
    pub const fn from_raw(id: ObjectId, execution: usize) -> Self {
        Self { id, execution }
    }
}

/// Nonowning handle to a root-owned single-flight `Lazy` cell.
#[derive(Debug, PartialEq, Eq)]
pub struct LazyHandle {
    pub(crate) id: ObjectId,
    pub(crate) execution: usize,
}

impl LazyHandle {
    #[must_use]
    pub const fn id(&self) -> ObjectId {
        self.id
    }

    #[must_use]
    pub const fn execution(&self) -> usize {
        self.execution
    }

    #[doc(hidden)]
    #[must_use]
    pub const fn from_raw(id: ObjectId, execution: usize) -> Self {
        Self { id, execution }
    }
}

/// Nonowning handle to a frame-owned `Seq`/list iteration cursor.
#[derive(Debug, PartialEq, Eq)]
pub struct IteratorHandle {
    pub(crate) id: ObjectId,
    pub(crate) execution: usize,
}

impl IteratorHandle {
    #[must_use]
    pub const fn id(&self) -> ObjectId {
        self.id
    }

    #[must_use]
    pub const fn execution(&self) -> usize {
        self.execution
    }

    #[doc(hidden)]
    #[must_use]
    pub const fn from_raw(id: ObjectId, execution: usize) -> Self {
        Self { id, execution }
    }
}

/// An owned memory-IR token. Inspecting an [`ObjectId`] does not duplicate
/// ownership: a second owned handle must be obtained with [`Heap::dup`].
///
/// A diagnostic identity cannot be turned into an owned token. In
/// particular, moving a child into its parent leaves no public route to
/// forge a second child token for a reuse operation:
///
/// ```compile_fail,E0308
/// use flick_vm_core::{Heap, Value};
/// let mut heap = Heap::new();
/// let child = heap.construct("Child", vec![]).unwrap();
/// let child_id = child.object_id().unwrap();
/// let parent = heap.construct("Old", vec![child]).unwrap();
/// let forged = Value::Object(child_id);
/// let _ = heap.reuse(parent, "New", vec![forged]);
/// ```
#[derive(Debug, PartialEq)]
pub enum Value {
    Unit,
    Bool(bool),
    Int(i32),
    Int8(i8),
    Int16(i16),
    Int64(i64),
    UInt8(u8),
    UInt16(u16),
    UInt32(u32),
    UInt64(u64),
    Float(f64),
    Float32(f32),
    Object(ObjectToken),
    Cell(CellHandle),
    Owner(OwnerHandle),
    Arena(ArenaHandle),
    ArenaView(ArenaView),
    Var(VarHandle),
    Lazy(LazyHandle),
    Iterator(IteratorHandle),
    /// Unboxed aggregate value: no heap cell, no `ObjectId`, no refcount header.
    /// Owns its ordinary fields and optional dictionary evidence suffix inline.
    Aggregate {
        tag: String,
        ordinary_fields: usize,
        fields: Vec<Value>,
    },
    /// Immediate sentinel produced by `DropReuse` when the operand was shared
    /// or non-reusable; consumes zero heap storage and causes `Reuse*` to allocate.
    ReuseNull,
}

impl Value {
    pub fn is_aggregate(&self) -> bool {
        matches!(self, Self::Aggregate { .. })
    }

    pub fn object_id(&self) -> Option<ObjectId> {
        match self {
            Self::Object(token) => Some(token.id),
            _ => None,
        }
    }

    /// Diagnostic identity of cell storage, not an owned object reference.
    pub fn cell_id(&self) -> Option<ObjectId> {
        match self {
            Self::Cell(cell) => Some(cell.id),
            _ => None,
        }
    }

    /// Copies representation, not ownership. Used only immediately before
    /// incrementing the reference count, or for immediate values.
    #[must_use]
    pub fn representation(&self) -> Value {
        match self {
            Self::Unit => Self::Unit,
            Self::Bool(value) => Self::Bool(*value),
            Self::Int(value) => Self::Int(*value),
            Self::Int8(value) => Self::Int8(*value),
            Self::Int16(value) => Self::Int16(*value),
            Self::Int64(value) => Self::Int64(*value),
            Self::UInt8(value) => Self::UInt8(*value),
            Self::UInt16(value) => Self::UInt16(*value),
            Self::UInt32(value) => Self::UInt32(*value),
            Self::UInt64(value) => Self::UInt64(*value),
            Self::Float(value) => Self::Float(*value),
            Self::Float32(value) => Self::Float32(*value),
            Self::Object(token) => Self::Object(ObjectToken { id: token.id }),
            Self::Owner(owner) => Self::Owner(OwnerHandle {
                heap: owner.heap,
                execution: owner.execution,
                index: owner.index,
            }),
            Self::Arena(arena) => Self::Arena(ArenaHandle {
                id: arena.id,
                execution: arena.execution,
            }),
            Self::ArenaView(view) => Self::ArenaView(ArenaView {
                arena: ArenaHandle {
                    id: view.arena.id,
                    execution: view.arena.execution,
                },
                index: view.index,
            }),
            Self::Cell(cell) => Self::Cell(cell.clone()),
            Self::Var(var) => Self::Var(VarHandle {
                id: var.id,
                execution: var.execution,
            }),
            Self::Lazy(lazy) => Self::Lazy(LazyHandle {
                id: lazy.id,
                execution: lazy.execution,
            }),
            Self::Iterator(iterator) => Self::Iterator(IteratorHandle {
                id: iterator.id,
                execution: iterator.execution,
            }),
            Self::Aggregate {
                tag,
                ordinary_fields,
                fields,
            } => Self::Aggregate {
                tag: tag.clone(),
                ordinary_fields: *ordinary_fields,
                fields: fields.iter().map(Self::representation).collect(),
            },
            Self::ReuseNull => Self::ReuseNull,
        }
    }
}

/// Heap-object operations only; immediate token copies/releases do not
/// increment `dups`/`drops`. Moving a token does not change its count.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    pub allocations: usize,
    pub frees: usize,
    pub dups: usize,
    pub drops: usize,
    pub reuses: usize,
    /// Number of reuse/update sites that fell back to fresh allocation
    /// (shared object, incompatible layout, `ReuseNull`, or reuse disabled).
    pub reuse_fallbacks: usize,
    pub live_objects: usize,
    /// Host table entries still held after the last plugin run's scope
    /// teardown. Absent for executions that did not sample the table.
    #[cfg(feature = "vm-plugins")]
    pub native_handles: Option<usize>,
    pub peak_live_objects: usize,
    pub cells_allocated: usize,
    pub cells_freed: usize,
    /// Number of root-arena `Ref` cells still holding a counted heap object
    /// when root-arena teardown detached their slots.
    pub cells_detached_on_teardown: usize,
    pub arenas_allocated: usize,
    pub arenas_freed: usize,
    /// Number of bounded edit-token transient collection sessions entered.
    pub transient_sessions_entered: usize,
    /// Number of in-place collection node/entry edits performed inside transient sessions.
    pub transient_in_place_edits: usize,
    /// Number of collection nodes path-copied on first write inside transient sessions.
    pub transient_copied_nodes: usize,
}

include!("heap/errors.rs");
include!("heap/queue_state.rs");
include!("heap/representation.rs");
include!("heap/heap_limits.rs");
include!("heap/allocation.rs");
include!("heap/strings.rs");
include!("heap/aggregates.rs");
include!("heap/ownership.rs");
include!("heap/deferred_drop.rs");
include!("heap/arena_blocks.rs");
include!("heap/reuse.rs");
include!("heap/list_append.rs");
include!("heap/image_support.rs");
include!("heap/heap_tests.rs");
