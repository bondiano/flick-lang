//! Natural C ABI size, alignment, and `struct` field offset calculation.
//!
//! Computes field offsets in written declaration order with natural C alignment
//! and trailing padding, matching `libffi::middle::Type::structure`.

use std::mem::{align_of, size_of};

use flick_core::ir::memory::CType;

/// Byte size and natural C alignment of a [`CType`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TypeLayout {
    pub size: usize,
    pub align: usize,
}

/// Natural C `struct` layout with per-field byte offsets in declaration order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructLayout {
    pub size: usize,
    pub align: usize,
    pub field_offsets: Vec<usize>,
}

#[must_use]
const fn align_up(offset: usize, align: usize) -> usize {
    let mask = align - 1;
    (offset + mask) & !mask
}

/// Computes the natural C size and alignment for `ty`.
#[must_use]
pub fn type_layout(ty: &CType) -> TypeLayout {
    match ty {
        CType::Void => TypeLayout { size: 0, align: 1 },
        CType::Bool | CType::Int8 | CType::UInt8 => TypeLayout { size: 1, align: 1 },
        CType::Int16 | CType::UInt16 => TypeLayout {
            size: size_of::<u16>(),
            align: align_of::<u16>(),
        },
        CType::Int32 | CType::UInt32 => TypeLayout {
            size: size_of::<u32>(),
            align: align_of::<u32>(),
        },
        CType::Int64 | CType::UInt64 => TypeLayout {
            size: size_of::<u64>(),
            align: align_of::<u64>(),
        },
        CType::Float32 => TypeLayout {
            size: size_of::<f32>(),
            align: align_of::<f32>(),
        },
        CType::Float64 => TypeLayout {
            size: size_of::<f64>(),
            align: align_of::<f64>(),
        },
        CType::CString
        | CType::Bytes
        | CType::Pointer { .. }
        | CType::OpaqueHandle { .. }
        | CType::Nullable(_)
        | CType::FuncRef { .. } => TypeLayout {
            size: size_of::<usize>(),
            align: align_of::<usize>(),
        },
        CType::Struct { fields, .. } => {
            let s = struct_layout(fields);
            TypeLayout {
                size: s.size,
                align: s.align,
            }
        }
    }
}

/// Computes natural C `struct` field offsets, alignment, and padded total size.
#[must_use]
pub fn struct_layout(fields: &[CType]) -> StructLayout {
    let mut offset = 0usize;
    let mut max_align = 1usize;
    let mut field_offsets = Vec::with_capacity(fields.len());
    for field in fields {
        let layout = type_layout(field);
        let align = layout.align.max(1);
        max_align = max_align.max(align);
        offset = align_up(offset, align);
        field_offsets.push(offset);
        offset = offset.saturating_add(layout.size);
    }
    let size = align_up(offset, max_align);
    StructLayout {
        size,
        align: max_align,
        field_offsets,
    }
}

#[cfg(test)]
mod tests {
    use std::mem::{align_of, offset_of, size_of};

    use flick_core::ir::memory::CType;

    use super::struct_layout;

    #[repr(C)]
    struct PaddedSample {
        tag_byte: i8,
        big: i64,
        half: f32,
        precise: f64,
        tail_flag: bool,
    }

    #[test]
    fn struct_layout_matches_repr_c_offsets_and_tail_padding() {
        let computed = struct_layout(&[
            CType::Int8,
            CType::Int64,
            CType::Float32,
            CType::Float64,
            CType::Bool,
        ]);
        assert_eq!(computed.size, size_of::<PaddedSample>());
        assert_eq!(computed.align, align_of::<PaddedSample>());
        assert_eq!(
            computed.field_offsets,
            vec![
                offset_of!(PaddedSample, tag_byte),
                offset_of!(PaddedSample, big),
                offset_of!(PaddedSample, half),
                offset_of!(PaddedSample, precise),
                offset_of!(PaddedSample, tail_flag),
            ]
        );
    }
}
