//! Versioned runtime ABI boundary adapter between VM [`FlatHeap`] values and
//! external native/wasm32/C-library boundary descriptors (#2531).
//!
//! Strictly safe (`#![forbid(unsafe_code)]`) and `wasm32`-clean. Mirrors the
//! C99 `flick_native_boundary.h` layout tables byte-for-byte for both 32-bit
//! (`wasm32` ILP32) and 64-bit (`x86_64`/`aarch64` LP64) profiles, validates
//! ABI version, layout, capabilities, and scope generations before touching any
//! object, and rolls back partial aggregate imports atomically on error.

use std::collections::BTreeMap;
use std::error::Error as StdError;
use std::fmt;

use flick_core::ir::memory::CodeId;

use crate::heap::{Error as HeapError, StringRef};

use super::heap::{FlatHeap, FlatId};
use super::interners::TagId;
use super::layout::{
    OBJ_BOXED_F64, OBJ_CLOSURE, OBJ_I64, OBJ_STRING, OBJ_TAGGED, OBJ_U64, OBJ_UTF16,
};
use super::val::FlatVal;

/// Current boundary ABI version matching `FLICK_BOUNDARY_ABI_VERSION` in C99.
pub const BOUNDARY_ABI_VERSION: u32 = 1;

/// Capability flags matching `FLICK_CAP_*` in `flick_native_boundary.h`.
pub const CAP_SCALAR: u32 = 1 << 0;
pub const CAP_RC: u32 = 1 << 1;
pub const CAP_UTF16: u32 = 1 << 2;
pub const CAP_CPS: u32 = 1 << 3;
pub const CAP_SCOPES: u32 = 1 << 4;
pub const CAP_EFFECTS: u32 = 1 << 5;
pub const CAP_POSIX_HOST: u32 = 1 << 6;

/// Target ABI layout profile negotiated across the runtime boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u32)]
pub enum BoundaryProfile {
    Wasm32Ilp32 = 1,
    Native64Lp64 = 2,
}

/// Exact struct sizes and alignments matching `flick_boundary_layout_t`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BoundaryLayout {
    pub profile: BoundaryProfile,
    pub pointer_bits: u32,
    pub header_bytes: u32,
    pub header_align: u32,
    pub val_bytes: u32,
    pub val_align: u32,
    pub adt_fields_offset: u32,
    pub closure_env_offset: u32,
    pub utf16_units_offset: u32,
    pub cps_frame_bytes: u32,
    pub cps_frame_align: u32,
}

impl BoundaryLayout {
    /// 32-bit ILP32 layout verified against `clang --target=wasm32-unknown-unknown`.
    #[must_use]
    pub const fn profile_32() -> Self {
        Self {
            profile: BoundaryProfile::Wasm32Ilp32,
            pointer_bits: 32,
            header_bytes: 20,
            header_align: 4,
            val_bytes: 16,
            val_align: 8,
            adt_fields_offset: 32,
            closure_env_offset: 32,
            utf16_units_offset: 28,
            cps_frame_bytes: 88,
            cps_frame_align: 8,
        }
    }

    /// 64-bit LP64 layout verified against System V AMD64 / `AArch64` C99.
    #[must_use]
    pub const fn profile_64() -> Self {
        Self {
            profile: BoundaryProfile::Native64Lp64,
            pointer_bits: 64,
            header_bytes: 24,
            header_align: 8,
            val_bytes: 16,
            val_align: 8,
            adt_fields_offset: 32,
            closure_env_offset: 40,
            utf16_units_offset: 32,
            cps_frame_bytes: 104,
            cps_frame_align: 8,
        }
    }
}

/// Versioned boundary descriptor exchanged before any cross-boundary call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RuntimeBoundaryDescriptor {
    pub abi_version: u32,
    pub capabilities: u32,
    pub layout: BoundaryLayout,
}

impl RuntimeBoundaryDescriptor {
    /// Creates a descriptor for the 32-bit `wasm32` profile.
    #[must_use]
    pub const fn for_wasm32(capabilities: u32) -> Self {
        Self {
            abi_version: BOUNDARY_ABI_VERSION,
            capabilities: capabilities | CAP_SCALAR,
            layout: BoundaryLayout::profile_32(),
        }
    }

    /// Creates a descriptor for the 64-bit LP64 native profile.
    #[must_use]
    pub const fn for_native64(capabilities: u32) -> Self {
        Self {
            abi_version: BOUNDARY_ABI_VERSION,
            capabilities: capabilities | CAP_SCALAR,
            layout: BoundaryLayout::profile_64(),
        }
    }

    /// Rejects ABI version, layout profile, or capability mismatches before
    /// any object dereference or call occurs.
    ///
    /// # Errors
    /// Returns [`BoundaryError`] describing the exact contract mismatch.
    pub const fn validate_against(
        &self,
        expected_layout: BoundaryLayout,
        required_caps: u32,
    ) -> Result<(), BoundaryError> {
        if self.abi_version != BOUNDARY_ABI_VERSION {
            return Err(BoundaryError::AbiVersionMismatch {
                expected: BOUNDARY_ABI_VERSION,
                found: self.abi_version,
            });
        }
        if !layouts_equal(self.layout, expected_layout) {
            return Err(BoundaryError::LayoutMismatch {
                expected_bits: expected_layout.pointer_bits,
                found_bits: self.layout.pointer_bits,
            });
        }
        let missing = required_caps & !self.capabilities;
        if missing != 0 {
            return Err(BoundaryError::MissingCapabilities { missing });
        }
        Ok(())
    }
}

const fn layouts_equal(a: BoundaryLayout, b: BoundaryLayout) -> bool {
    (a.profile as u32) == (b.profile as u32)
        && a.pointer_bits == b.pointer_bits
        && a.header_bytes == b.header_bytes
        && a.header_align == b.header_align
        && a.val_bytes == b.val_bytes
        && a.val_align == b.val_align
        && a.adt_fields_offset == b.adt_fields_offset
        && a.closure_env_offset == b.closure_env_offset
        && a.utf16_units_offset == b.utf16_units_offset
        && a.cps_frame_bytes == b.cps_frame_bytes
        && a.cps_frame_align == b.cps_frame_align
}

/// Scope generation registry guarding borrowed handles and retained callbacks.
#[derive(Clone, Debug, Default)]
pub struct BoundaryScopeRegistry {
    next_scope_id: u64,
    next_gen: u64,
    live_scopes: BTreeMap<u64, u64>,
}

impl BoundaryScopeRegistry {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            next_scope_id: 1,
            next_gen: 1,
            live_scopes: BTreeMap::new(),
        }
    }

    /// Opens a live scope and returns `(scope_id, generation)`.
    pub fn open_scope(&mut self) -> (u64, u64) {
        let id = self.next_scope_id;
        self.next_scope_id += 1;
        let generation = self.next_gen;
        self.next_gen += 1;
        self.live_scopes.insert(id, generation);
        (id, generation)
    }

    /// Closes a scope, immediately expiring all borrowed handles and callbacks
    /// bound to its generation.
    pub fn close_scope(&mut self, scope_id: u64) {
        self.live_scopes.remove(&scope_id);
    }

    /// Returns whether `(scope_id, generation)` is still open and current.
    #[must_use]
    pub fn is_live(&self, scope_id: u64, generation: u64) -> bool {
        generation != 0 && self.live_scopes.get(&scope_id) == Some(&generation)
    }
}

/// Alias-preserving portable boundary value exchanged between VM and AOT code.
#[derive(Clone, Debug, PartialEq)]
pub enum BoundaryValue {
    Unit,
    Bool(bool),
    I32(i32),
    I64(i64),
    U64(u64),
    F32(f32),
    F64(f64),
    Utf16(Vec<u16>),
    Adt {
        tag: String,
        fields: Vec<Self>,
    },
    Closure {
        execution: usize,
        code: CodeId,
        captures: Vec<Self>,
    },
    /// Reference to an already-encoded heap node (preserves DAG aliasing).
    Alias(u32),
    /// Borrowed or callback handle tied to an owning scope generation.
    ScopedHandle {
        scope_id: u64,
        generation: u64,
        payload: Box<Self>,
    },
}

/// Alias table paired with a root [`BoundaryValue`] for bidirectional transfer.
#[derive(Clone, Debug, PartialEq)]
pub struct BoundaryGraph {
    pub shared: Vec<BoundaryValue>,
    pub root: BoundaryValue,
}

/// Four-outcome call contract matching `flick_call_outcome_t`.
#[derive(Clone, Debug, PartialEq)]
pub enum BoundaryOutcome {
    Return(BoundaryGraph),
    Suspend {
        effect_id: u64,
        op_id: u32,
        arg: BoundaryGraph,
        frame_slots: Vec<BoundaryGraph>,
    },
    Error {
        code: i32,
        message: String,
    },
    Interrupted {
        by_fiber: u64,
    },
}

/// Explicit pre-dereference and transfer failures across the runtime boundary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BoundaryError {
    AbiVersionMismatch { expected: u32, found: u32 },
    LayoutMismatch { expected_bits: u32, found_bits: u32 },
    MissingCapabilities { missing: u32 },
    ExpiredHandle { scope_id: u64, generation: u64 },
    InvalidAlias { index: u32 },
    UnsupportedRepresentation { kind: u8 },
    Heap(String),
}

impl fmt::Display for BoundaryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AbiVersionMismatch { expected, found } => {
                write!(
                    f,
                    "boundary ABI version mismatch: expected {expected}, found {found}"
                )
            }
            Self::LayoutMismatch {
                expected_bits,
                found_bits,
            } => write!(
                f,
                "boundary layout mismatch: expected {expected_bits}-bit profile, found {found_bits}-bit"
            ),
            Self::MissingCapabilities { missing } => {
                write!(f, "boundary missing required capability mask {missing:#x}")
            }
            Self::ExpiredHandle {
                scope_id,
                generation,
            } => write!(
                f,
                "expired boundary handle for scope {scope_id} generation {generation}"
            ),
            Self::InvalidAlias { index } => write!(f, "invalid boundary alias index {index}"),
            Self::UnsupportedRepresentation { kind } => {
                write!(f, "unsupported FlatHeap object kind {kind} at boundary")
            }
            Self::Heap(msg) => write!(f, "boundary heap error: {msg}"),
        }
    }
}

impl StdError for BoundaryError {}

impl From<HeapError> for BoundaryError {
    fn from(err: HeapError) -> Self {
        Self::Heap(err.to_string())
    }
}

/// Exports a [`FlatVal`] from [`FlatHeap`] across a validated boundary,
/// preserving shared DAG aliases and rejecting incompatible ABI/layout descriptors
/// before dereferencing heap data.
///
/// # Errors
/// Returns [`BoundaryError`] on ABI/layout/capability mismatch or unsupported heap kind.
pub fn export_to_boundary(
    heap: &FlatHeap,
    val: FlatVal,
    peer: &RuntimeBoundaryDescriptor,
    expected_layout: BoundaryLayout,
    required_caps: u32,
) -> Result<BoundaryGraph, BoundaryError> {
    peer.validate_against(expected_layout, required_caps)?;
    let mut seen: BTreeMap<FlatId, u32> = BTreeMap::new();
    let mut shared: Vec<BoundaryValue> = Vec::new();
    let root = export_node(heap, val, &mut seen, &mut shared)?;
    Ok(BoundaryGraph { shared, root })
}

fn export_node(
    heap: &FlatHeap,
    val: FlatVal,
    seen: &mut BTreeMap<FlatId, u32>,
    shared: &mut Vec<BoundaryValue>,
) -> Result<BoundaryValue, BoundaryError> {
    if val.is_unit() {
        return Ok(BoundaryValue::Unit);
    }
    if let Some(b) = val.as_bool() {
        return Ok(BoundaryValue::Bool(b));
    }
    if let Some(n) = val.as_int() {
        return Ok(BoundaryValue::I32(n));
    }
    if let Some(x) = val.as_float32() {
        return Ok(BoundaryValue::F32(x));
    }
    if let Some(x) = val.as_unboxed_float() {
        return Ok(BoundaryValue::F64(x));
    }
    if let Some(raw_tag) = val.as_nominal_tag_id() {
        let tag = TagId::from_raw(raw_tag).as_str().to_owned();
        return Ok(BoundaryValue::Adt {
            tag,
            fields: Vec::new(),
        });
    }

    let Some(id) = FlatId::from_ptr_val(val) else {
        return Err(BoundaryError::UnsupportedRepresentation { kind: 0 });
    };
    if let Some(&alias_idx) = seen.get(&id) {
        return Ok(BoundaryValue::Alias(alias_idx));
    }

    let (kind, _, _, _, _, _, _) = heap.header_info(val)?;
    let encoded = match kind {
        OBJ_I64 => BoundaryValue::I64(heap.as_int64(val)?),
        OBJ_U64 => BoundaryValue::U64(heap.as_uint64(val)?),
        OBJ_BOXED_F64 => BoundaryValue::F64(heap.as_float(val)?),
        OBJ_STRING | OBJ_UTF16 => {
            let units = match heap.string_ref(val)? {
                StringRef::Utf8(s, _) => s.encode_utf16().collect(),
                StringRef::Utf16(u) => u.to_vec(),
            };
            BoundaryValue::Utf16(units)
        }
        OBJ_TAGGED => {
            let (tag, _, arity) = heap.tagged_info(val)?;
            let mut fields = Vec::with_capacity(arity);
            for i in 0..arity {
                let ptr = id.word_idx;
                let child = heap.slot(ptr, i);
                fields.push(export_node(heap, child, seen, shared)?);
            }
            BoundaryValue::Adt {
                tag: tag.as_str().to_owned(),
                fields,
            }
        }
        OBJ_CLOSURE => {
            let (execution, code, _) = heap
                .closure_info(val)
                .ok_or(BoundaryError::UnsupportedRepresentation { kind })?;
            let raw_caps = heap
                .closure_captures(val)
                .ok_or(BoundaryError::UnsupportedRepresentation { kind })?;
            let mut captures = Vec::with_capacity(raw_caps.len());
            for cap in raw_caps {
                captures.push(export_node(heap, cap, seen, shared)?);
            }
            BoundaryValue::Closure {
                execution,
                code,
                captures,
            }
        }
        other => return Err(BoundaryError::UnsupportedRepresentation { kind: other }),
    };

    if matches!(kind, OBJ_STRING | OBJ_UTF16 | OBJ_TAGGED | OBJ_CLOSURE) {
        let idx = u32::try_from(shared.len()).unwrap_or(u32::MAX);
        shared.push(encoded);
        seen.insert(id, idx);
        Ok(BoundaryValue::Alias(idx))
    } else {
        Ok(encoded)
    }
}

/// Imports a [`BoundaryGraph`] into [`FlatHeap`] with transactional rollback:
/// if any nested field or scoped handle fails validation, every value already
/// allocated during the import is released in reverse order so zero heap slots
/// leak.
///
/// # Errors
/// Returns [`BoundaryError`] on ABI/layout mismatch, expired handle, or invalid alias.
pub fn import_from_boundary(
    heap: &mut FlatHeap,
    graph: &BoundaryGraph,
    scopes: &BoundaryScopeRegistry,
    peer: &RuntimeBoundaryDescriptor,
    expected_layout: BoundaryLayout,
    required_caps: u32,
) -> Result<FlatVal, BoundaryError> {
    peer.validate_against(expected_layout, required_caps)?;
    let mut materialized: Vec<FlatVal> = Vec::with_capacity(graph.shared.len());
    for node in &graph.shared {
        match import_node(heap, node, scopes, &materialized) {
            Ok(val) => materialized.push(val),
            Err(err) => {
                rollback_values(heap, materialized);
                return Err(err);
            }
        }
    }
    let root_res = import_node(heap, &graph.root, scopes, &materialized);
    // Drop our table's owning references after root has dup'd any referenced aliases.
    rollback_values(heap, materialized);
    root_res
}

fn import_node(
    heap: &mut FlatHeap,
    node: &BoundaryValue,
    scopes: &BoundaryScopeRegistry,
    materialized: &[FlatVal],
) -> Result<FlatVal, BoundaryError> {
    match node {
        BoundaryValue::Unit => Ok(FlatVal::UNIT),
        BoundaryValue::Bool(b) => Ok(FlatVal::from_bool(*b)),
        BoundaryValue::I32(n) => Ok(FlatVal::from_int(*n)),
        BoundaryValue::I64(n) => Ok(heap.from_int64(*n)),
        BoundaryValue::U64(n) => Ok(heap.from_uint64(*n)),
        BoundaryValue::F32(x) => Ok(FlatVal::from_float32(*x)),
        BoundaryValue::F64(x) => Ok(heap.from_float(*x)),
        BoundaryValue::Utf16(units) => Ok(heap.alloc_utf16(units.clone())),
        BoundaryValue::Alias(idx) => {
            let Some(&existing) = materialized.get(*idx as usize) else {
                return Err(BoundaryError::InvalidAlias { index: *idx });
            };
            Ok(heap.dup(existing)?)
        }
        BoundaryValue::ScopedHandle {
            scope_id,
            generation,
            payload,
        } => {
            if !scopes.is_live(*scope_id, *generation) {
                return Err(BoundaryError::ExpiredHandle {
                    scope_id: *scope_id,
                    generation: *generation,
                });
            }
            import_node(heap, payload, scopes, materialized)
        }
        BoundaryValue::Adt { tag, fields } => {
            let mut imported = Vec::with_capacity(fields.len());
            for field in fields {
                match import_node(heap, field, scopes, materialized) {
                    Ok(v) => imported.push(v),
                    Err(err) => {
                        rollback_values(heap, imported);
                        return Err(err);
                    }
                }
            }
            Ok(heap.construct_tagged(TagId::intern(tag), imported.len(), &imported))
        }
        BoundaryValue::Closure {
            execution,
            code,
            captures,
        } => {
            let mut imported = Vec::with_capacity(captures.len());
            for cap in captures {
                match import_node(heap, cap, scopes, materialized) {
                    Ok(v) => imported.push(v),
                    Err(err) => {
                        rollback_values(heap, imported);
                        return Err(err);
                    }
                }
            }
            Ok(heap.alloc_closure(*execution, *code, &imported))
        }
    }
}

fn rollback_values(heap: &mut FlatHeap, mut values: Vec<FlatVal>) {
    while let Some(v) = values.pop() {
        let _ = heap.drop_val(v);
    }
}
