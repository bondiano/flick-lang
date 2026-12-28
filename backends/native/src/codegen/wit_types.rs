//! Shared WIT Canonical ABI shape descriptors paired with native `wasm32` LLVM types.

use std::rc::Rc;

use flick_ir::TypeRef;
use wit_parser::Type;

use super::types::LlvmType;

/// Paired WIT Canonical ABI layout and native `wasm32` LLVM representation.
#[derive(Debug)]
pub struct WitShape {
    /// Canonical ABI byte size on `wasm32`.
    pub size: u32,
    /// Canonical ABI alignment on `wasm32`.
    pub align: u32,
    /// Native LLVM value representation in `backends/native`.
    pub llvm_ty: LlvmType,
    /// Underlying Flick IR type (with aliases expanded where needed).
    pub flick_ty: TypeRef,
    pub kind: WitKind,
}

#[derive(Debug)]
pub enum WitKind {
    Scalar(Type),
    Unit,
    String,
    Bytes,
    List {
        elem: Rc<WitShape>,
        /// Storage element LLVM type inside `flick_array_t`.
        storage_ty: LlvmType,
        /// Element byte size inside `flick_array_t`.
        elem_size: u32,
        /// `0` = inline scalar/agg, `1` = boxed `flick_header_t*`.
        elem_kind: u32,
    },
    /// Closed record or tuple: `members` are in WIT declaration order while
    /// `flick_index` maps each member to its canonical `cmp_utf16` / tuple slot.
    Product {
        members: Vec<WitMember>,
        /// LLVM types of all Flick slots in Flick slot order (`0..n`).
        flick_slot_tys: Vec<LlvmType>,
    },
    /// WIT `flags` paired with a Flick closed record of `Bool` fields.
    Flags {
        /// Flick slot index (`0..n`) for each bit `0..bits.len()` in WIT flag order.
        bit_to_flick_slot: Vec<usize>,
        /// Total Flick boolean field count.
        flick_slot_count: usize,
    },
    /// WIT `enum`, `variant`, `option`, or `result`.
    Variant {
        /// Canonical discriminant width in bytes (`1`, `2`, or `4`).
        width: u32,
        /// Cases in WIT discriminant order (`0..cases.len()`).
        cases: Vec<WitCase>,
    },
    Identity(Rc<WitShape>),
}

#[derive(Debug)]
pub struct WitMember {
    /// Byte offset inside the enclosing canonical WIT value.
    pub canonical_offset: u32,
    /// Slot index in the Flick record/tuple/constructor.
    pub flick_index: usize,
    pub shape: Rc<WitShape>,
}

#[derive(Debug)]
pub struct WitCase {
    /// Flick constructor tag (`0..n` in Flick `decl.constructors` order).
    pub flick_tag: u32,
    /// Canonical payload offset & shape if the WIT case carries data.
    pub payload: Option<WitMember>,
    /// True when the Flick constructor takes a `Unit` field (`Result.Ok ()` / `Err ()`)
    /// while the WIT case has no payload.
    pub unit_field: bool,
    /// Concrete LLVM field types of this Flick constructor (for boxed ADT layout).
    pub flick_field_tys: Vec<LlvmType>,
}

/// Paired WIT function signature and Flick shapes.
#[derive(Debug)]
pub struct WitCallShape {
    pub params: Vec<Rc<WitShape>>,
    pub result: Option<Rc<WitShape>>,
}

impl WitCallShape {
    /// Computes canonical indirect parameter record offsets, total size, and alignment.
    pub fn param_record_layout(&self) -> Result<(Vec<u32>, u32, u32), String> {
        let mut offsets = Vec::with_capacity(self.params.len());
        let mut end = 0u32;
        let mut align = 1u32;
        for param in &self.params {
            align = align.max(param.align);
            let at = end
                .checked_next_multiple_of(param.align)
                .ok_or("WIT parameters exceed wasm32 address space")?;
            offsets.push(at);
            end = at
                .checked_add(param.size)
                .ok_or("WIT parameters exceed wasm32 address space")?;
        }
        let total = end
            .checked_next_multiple_of(align)
            .ok_or("WIT parameters exceed wasm32 address space")?;
        Ok((offsets, total, align))
    }
}
