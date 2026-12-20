//! Value representations and the program's table of C struct layouts.

use serde::{Deserialize, Serialize};

/// Target-independent representation of a memory-IR value.
///
/// `Cell` is a heap-allocated reference-counted cell (or immediate scalar).
/// `Aggregate` is a flat by-value aggregate whose ownership is the multiset
/// of its boxed fields (`0` for immediate aggregates) and which has no heap
/// cell identity of its own, so it can never be a `DropReuse` or `Reuse*`
/// candidate. `CStruct(i)` is a plain-data `@c "struct"` heap cell whose
/// fields a target may store as the C bytes of
/// [`Program::c_structs`](super::Program) entry `i`. It is never a
/// `DropReuse` or `Reuse*` candidate, since those would write Flick values
/// into the C bytes.
#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize,
)]
pub enum ValueRep {
    #[default]
    Cell,
    Aggregate,
    CStruct(u32),
}

impl ValueRep {
    pub fn is_cell(&self) -> bool {
        matches!(self, Self::Cell)
    }

    pub fn is_aggregate(&self) -> bool {
        matches!(self, Self::Aggregate)
    }

    /// The C struct layout index of a `CStruct` value.
    pub fn c_struct(&self) -> Option<u32> {
        match self {
            Self::CStruct(index) => Some(*index),
            Self::Cell | Self::Aggregate => None,
        }
    }
}

/// Target-independent heap-cell layout compatibility descriptor.
///
/// Distinguishes typed heap cells that share the same logical field count
/// while having incompatible storage layouts (for example, different inline vs.
/// boxed field shapes or alignment requirements) without committing to a
/// specific target ABI.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct CellLayout {
    pub capacity: usize,
    pub align: u32,
    pub ownership: String,
}

/// The C layout of one plain-data `@c "struct"`: natural alignment, fields at
/// increasing offsets in declaration order, and trailing padding.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CStructLayout {
    pub form: CStructForm,
    pub size: u32,
    pub align: u32,
    /// In the value's field order: positional for `Tagged`, canonical label
    /// order for the record forms.
    pub fields: Vec<CStructField>,
}

/// How a C struct appears as a Flick value, which is what reading a nested
/// struct out of its parent builds.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CStructForm {
    /// A positional constructor: the C struct is the tagged object.
    Tagged { tag: String },
    /// A record inside constructor `tag`: the C struct is the record object.
    TaggedRecord { tag: String, labels: Vec<String> },
    /// A record with no constructor around it (`unboxed type`), named by
    /// its type (`Module.Type`).
    Record { name: String, labels: Vec<String> },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CStructField {
    pub offset: u32,
    pub ty: CField,
}

/// A plain-data C field. `Struct(i)` is struct `i` stored inline.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CField {
    Bool,
    Int8,
    Int16,
    Int32,
    Int64,
    UInt8,
    UInt16,
    UInt32,
    UInt64,
    Float32,
    Float64,
    Struct(u32),
}

impl CField {
    /// Size and alignment of a scalar field, equal on every supported host.
    pub fn scalar_size(self) -> Option<u32> {
        match self {
            Self::Bool | Self::Int8 | Self::UInt8 => Some(1),
            Self::Int16 | Self::UInt16 => Some(2),
            Self::Int32 | Self::UInt32 | Self::Float32 => Some(4),
            Self::Int64 | Self::UInt64 | Self::Float64 => Some(8),
            Self::Struct(_) => None,
        }
    }
}

impl CStructLayout {
    /// Lays out `fields`, given in declaration order as `(value_index, ty)`,
    /// with natural C alignment; `layouts` holds the structs they nest.
    /// `None` if a nested struct is not in `layouts`.
    pub fn natural(
        form: CStructForm,
        fields: &[(usize, CField)],
        layouts: &[CStructLayout],
    ) -> Option<Self> {
        let mut placed = vec![None; fields.len()];
        let (mut offset, mut align) = (0u32, 1u32);
        for &(index, ty) in fields {
            let (size, field_align) = match ty {
                CField::Struct(nested) => {
                    let nested = layouts.get(usize::try_from(nested).ok()?)?;
                    (nested.size, nested.align)
                }
                scalar => (scalar.scalar_size()?, scalar.scalar_size()?),
            };
            offset = offset.next_multiple_of(field_align);
            *placed.get_mut(index)? = Some(CStructField { offset, ty });
            offset += size;
            align = align.max(field_align);
        }
        Some(Self {
            form,
            size: offset.next_multiple_of(align),
            align,
            fields: placed.into_iter().collect::<Option<_>>()?,
        })
    }
}
