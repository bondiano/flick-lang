//! Lending a plain-data C struct's own bytes to C for `pointer <param>`.

use flick_core::ir::AdapterArg;
use flick_core::ir::memory::{CField, CType, ForeignCallSpec};
use flick_vm_core::flat::FlatHeap;
use flick_vm_core::flat::FlatVal;
use flick_vm_core::flat::c_struct::{CLayout, CSlot};
use flick_vm_stdlib::ffi_abi::layout::struct_layout;

/// The address of `val`'s C bytes when C may borrow them as parameter `idx`
/// of `spec`: a `pointer <param>` (C only reads it; `pointer mut` keeps its
/// copy) whose value is stored in exactly that parameter's C layout. The
/// bytes are little endian, so a big-endian host keeps the copy.
pub(super) fn lendable(
    heap: &FlatHeap,
    spec: &ForeignCallSpec,
    param: &CType,
    idx: usize,
    val: FlatVal,
) -> Option<usize> {
    let CType::Struct { fields, .. } = param else {
        return None;
    };
    let read_only = spec.adapter.words_named("pointer").any(|word| {
        matches!(word.args.as_slice(), [AdapterArg::Int(raw)] if usize::try_from(*raw).ok() == Some(idx))
    });
    let data = heap.c_struct_within(val)?;
    (cfg!(target_endian = "little") && read_only && same_layout(&data.layout, fields))
        .then_some(data.bytes.as_ptr() as usize)
}

/// Whether `layout` is the C layout of a struct with `fields`. Fields are
/// matched by offset, since a record form keeps them in label order.
fn same_layout(layout: &CLayout, fields: &[CType]) -> bool {
    let abi = struct_layout(fields);
    abi.size == layout.size
        && fields.len() == layout.fields.len()
        && fields.iter().zip(&abi.field_offsets).all(|(ty, &offset)| {
            layout
                .fields
                .iter()
                .any(|slot| slot.offset == offset && same_field(slot, ty))
        })
}

fn same_field(slot: &CSlot, ty: &CType) -> bool {
    match (slot.ty, ty) {
        (CField::Struct(_), CType::Struct { fields, .. }) => slot
            .nested
            .as_deref()
            .is_some_and(|nested| same_layout(nested, fields)),
        (CField::Bool, CType::Bool)
        | (CField::Int8, CType::Int8)
        | (CField::Int16, CType::Int16)
        | (CField::Int32, CType::Int32)
        | (CField::Int64, CType::Int64)
        | (CField::UInt8, CType::UInt8)
        | (CField::UInt16, CType::UInt16)
        | (CField::UInt32, CType::UInt32)
        | (CField::UInt64, CType::UInt64)
        | (CField::Float32, CType::Float32)
        | (CField::Float64, CType::Float64) => true,
        _ => false,
    }
}
