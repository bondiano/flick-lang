//! 8-byte NaN-boxed [`FlatVal`] value representation matching `Val64`.

use std::fmt;
use std::mem;

use super::layout::{
    GEN14_MASK, PAYLOAD32_MASK, SMALL_FLOAT32, SMALL_INT8, SMALL_INT16, SMALL_UINT8, SMALL_UINT16,
    SMALL_UINT32, SUBTAG_SHIFT, TAG_ARENA_VIEW, TAG_BOOL, TAG_INITIALIZING, TAG_INT, TAG_MASK,
    TAG_NOMINAL, TAG_OWNER, TAG_PTR, TAG_REUSE_NULL, TAG_SMALL_NUM, TAG_STATIC_CLOSURE, TAG_UNINIT,
    TAG_UNIT, is_f64_bits, is_tagged_bits, make_tagged_bits, payload_of_bits, payload32_of_bits,
    subtag_of_bits, tag_of_bits,
};

/// 8-byte NaN-boxed Engine value.
///
/// Any `f64` whose top 14 bits are not all 1 (`(bits & TAG_MASK) != TAG_MASK`)
/// is stored directly unboxed; NaNs matching `TAG_MASK` are boxed in 16-byte
/// `OBJ_BOXED_F64` cells on [`super::FlatHeap`].
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct FlatVal(u64);

const _: () = assert!(mem::size_of::<FlatVal>() <= 8);
const _: () = assert!(mem::size_of::<FlatVal>() <= 16);

impl FlatVal {
    pub const UNIT: Self = Self(make_tagged_bits(TAG_UNIT, 0));
    pub const REUSE_NULL: Self = Self(make_tagged_bits(TAG_REUSE_NULL, 0));
    pub const INITIALIZING: Self = Self(make_tagged_bits(TAG_INITIALIZING, 0));
    pub const UNINIT: Self = Self(make_tagged_bits(TAG_UNINIT, 0));

    #[inline]
    #[must_use]
    pub const fn from_raw(bits: u64) -> Self {
        Self(bits)
    }

    #[inline]
    #[must_use]
    pub const fn raw(self) -> u64 {
        self.0
    }

    #[inline]
    #[must_use]
    pub const fn unit() -> Self {
        Self::UNIT
    }

    #[inline]
    #[must_use]
    pub const fn from_bool(b: bool) -> Self {
        Self(make_tagged_bits(TAG_BOOL, b as u64))
    }

    #[inline]
    #[must_use]
    pub const fn from_int(n: i32) -> Self {
        Self(make_tagged_bits(TAG_INT, n.cast_unsigned() as u64))
    }

    #[inline]
    #[must_use]
    pub const fn from_int8(n: i8) -> Self {
        Self(make_tagged_bits(
            TAG_SMALL_NUM,
            (SMALL_INT8 << SUBTAG_SHIFT) | (n.cast_unsigned() as u64),
        ))
    }

    #[inline]
    #[must_use]
    pub const fn from_int16(n: i16) -> Self {
        Self(make_tagged_bits(
            TAG_SMALL_NUM,
            (SMALL_INT16 << SUBTAG_SHIFT) | (n.cast_unsigned() as u64),
        ))
    }

    #[inline]
    #[must_use]
    pub const fn from_uint8(n: u8) -> Self {
        Self(make_tagged_bits(
            TAG_SMALL_NUM,
            (SMALL_UINT8 << SUBTAG_SHIFT) | (n as u64),
        ))
    }

    #[inline]
    #[must_use]
    pub const fn from_uint16(n: u16) -> Self {
        Self(make_tagged_bits(
            TAG_SMALL_NUM,
            (SMALL_UINT16 << SUBTAG_SHIFT) | (n as u64),
        ))
    }

    #[inline]
    #[must_use]
    pub const fn from_uint32(n: u32) -> Self {
        Self(make_tagged_bits(
            TAG_SMALL_NUM,
            (SMALL_UINT32 << SUBTAG_SHIFT) | (n as u64),
        ))
    }

    #[inline]
    #[must_use]
    pub const fn from_float32(f: f32) -> Self {
        Self(make_tagged_bits(
            TAG_SMALL_NUM,
            (SMALL_FLOAT32 << SUBTAG_SHIFT) | (f.to_bits() as u64),
        ))
    }

    /// Returns `Some(val)` when `f` fits unboxed without colliding with NaN tags.
    #[inline]
    #[must_use]
    pub const fn try_from_float(f: f64) -> Option<Self> {
        let bits = f.to_bits();
        if (bits & TAG_MASK) == TAG_MASK {
            None
        } else {
            Some(Self(bits))
        }
    }

    #[inline]
    #[must_use]
    pub const fn reuse_null() -> Self {
        Self::REUSE_NULL
    }

    #[inline]
    #[must_use]
    pub const fn static_closure(code_idx: u32, table_idx: u32) -> Self {
        Self(make_tagged_bits(
            TAG_STATIC_CLOSURE,
            ((table_idx as u64 & GEN14_MASK) << SUBTAG_SHIFT) | (code_idx as u64),
        ))
    }

    #[inline]
    #[must_use]
    pub const fn nominal(tag_id: u32) -> Self {
        Self(make_tagged_bits(TAG_NOMINAL, tag_id as u64))
    }

    #[inline]
    #[must_use]
    pub const fn as_nominal_tag_id(self) -> Option<u32> {
        if is_tagged_bits(self.0) && tag_of_bits(self.0) == TAG_NOMINAL {
            Some(payload32_of_bits(self.0))
        } else {
            None
        }
    }

    #[inline]
    #[must_use]
    pub const fn ptr(word_idx: u32, debug_gen14: u16) -> Self {
        let gen_bits = ((debug_gen14 as u64) & GEN14_MASK) << SUBTAG_SHIFT;
        Self(make_tagged_bits(TAG_PTR, gen_bits | (word_idx as u64)))
    }

    #[inline]
    #[must_use]
    pub const fn owner_ctx(ctx13: u16, index: u32) -> Self {
        let payload = (((ctx13 as u64) & 0x1FFF) << SUBTAG_SHIFT) | (index as u64);
        Self(make_tagged_bits(TAG_OWNER, payload))
    }

    #[inline]
    #[must_use]
    pub const fn owner_overflow(slot: u32) -> Self {
        let payload = (1u64 << 45) | (slot as u64);
        Self(make_tagged_bits(TAG_OWNER, payload))
    }

    #[inline]
    #[must_use]
    pub const fn arena_view_idx(view_idx: u32) -> Self {
        Self(make_tagged_bits(TAG_ARENA_VIEW, view_idx as u64))
    }

    #[inline]
    #[must_use]
    pub const fn is_unboxed_float(self) -> bool {
        is_f64_bits(self.0)
    }

    #[inline]
    #[must_use]
    pub const fn as_unboxed_float(self) -> Option<f64> {
        if is_f64_bits(self.0) {
            Some(f64::from_bits(self.0))
        } else {
            None
        }
    }

    #[inline]
    #[must_use]
    pub const fn is_ptr(self) -> bool {
        is_tagged_bits(self.0) && tag_of_bits(self.0) == TAG_PTR
    }

    #[inline]
    #[must_use]
    pub const fn ptr_word_idx(self) -> Option<u32> {
        if self.is_ptr() {
            Some((self.0 & PAYLOAD32_MASK) as u32)
        } else {
            None
        }
    }

    #[inline]
    #[must_use]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "subtag_of_bits returns a 14-bit generation tag"
    )]
    pub const fn ptr_debug_gen14(self) -> u16 {
        subtag_of_bits(self.0) as u16
    }

    #[inline]
    #[must_use]
    pub const fn is_unit(self) -> bool {
        is_tagged_bits(self.0) && tag_of_bits(self.0) == TAG_UNIT
    }

    #[inline]
    #[must_use]
    pub const fn is_reuse_null(self) -> bool {
        is_tagged_bits(self.0) && tag_of_bits(self.0) == TAG_REUSE_NULL
    }

    #[inline]
    #[must_use]
    pub const fn as_bool(self) -> Option<bool> {
        if is_tagged_bits(self.0) && tag_of_bits(self.0) == TAG_BOOL {
            Some((self.0 & 1) != 0)
        } else {
            None
        }
    }

    #[inline]
    #[must_use]
    #[expect(
        clippy::cast_possible_wrap,
        reason = "exact 32-bit two's-complement bitcast from packed i32 payload"
    )]
    pub const fn as_int(self) -> Option<i32> {
        if is_tagged_bits(self.0) && tag_of_bits(self.0) == TAG_INT {
            Some(payload32_of_bits(self.0) as i32)
        } else {
            None
        }
    }

    #[inline]
    #[must_use]
    pub const fn small_num_kind(self) -> Option<(u64, u32)> {
        if is_tagged_bits(self.0) && tag_of_bits(self.0) == TAG_SMALL_NUM {
            Some((subtag_of_bits(self.0) as u64, payload32_of_bits(self.0)))
        } else {
            None
        }
    }

    #[inline]
    #[must_use]
    pub const fn as_int8(self) -> Option<i8> {
        match self.small_num_kind() {
            Some((SMALL_INT8, bits)) => Some((bits & 0xFF) as i8),
            _ => None,
        }
    }

    #[inline]
    #[must_use]
    pub const fn as_int16(self) -> Option<i16> {
        match self.small_num_kind() {
            Some((SMALL_INT16, bits)) => Some((bits & 0xFFFF) as i16),
            _ => None,
        }
    }

    #[inline]
    #[must_use]
    pub const fn as_uint8(self) -> Option<u8> {
        match self.small_num_kind() {
            Some((SMALL_UINT8, bits)) => Some((bits & 0xFF) as u8),
            _ => None,
        }
    }

    #[inline]
    #[must_use]
    pub const fn as_uint16(self) -> Option<u16> {
        match self.small_num_kind() {
            Some((SMALL_UINT16, bits)) => Some((bits & 0xFFFF) as u16),
            _ => None,
        }
    }

    #[inline]
    #[must_use]
    pub const fn as_uint32(self) -> Option<u32> {
        match self.small_num_kind() {
            Some((SMALL_UINT32, bits)) => Some(bits),
            _ => None,
        }
    }

    #[inline]
    #[must_use]
    pub const fn as_float32(self) -> Option<f32> {
        match self.small_num_kind() {
            Some((SMALL_FLOAT32, bits)) => Some(f32::from_bits(bits)),
            _ => None,
        }
    }

    #[inline]
    #[must_use]
    pub const fn as_static_closure(self) -> Option<(u32, u32)> {
        if is_tagged_bits(self.0) && tag_of_bits(self.0) == TAG_STATIC_CLOSURE {
            Some((payload32_of_bits(self.0), subtag_of_bits(self.0)))
        } else {
            None
        }
    }

    #[inline]
    #[must_use]
    pub const fn is_owner(self) -> bool {
        is_tagged_bits(self.0) && tag_of_bits(self.0) == TAG_OWNER
    }

    #[inline]
    #[must_use]
    pub const fn owner_ctx_parts(self) -> Option<(u16, u32)> {
        if self.is_owner() && (self.0 & (1u64 << 45)) == 0 {
            let p = payload_of_bits(self.0);
            Some((((p >> SUBTAG_SHIFT) & 0x1FFF) as u16, payload32_of_bits(p)))
        } else {
            None
        }
    }

    #[inline]
    #[must_use]
    pub const fn owner_overflow_slot(self) -> Option<u32> {
        if self.is_owner() && (self.0 & (1u64 << 45)) != 0 {
            Some(payload32_of_bits(self.0))
        } else {
            None
        }
    }

    #[inline]
    #[must_use]
    pub const fn as_arena_view_idx(self) -> Option<u32> {
        if is_tagged_bits(self.0) && tag_of_bits(self.0) == TAG_ARENA_VIEW {
            Some(payload32_of_bits(self.0))
        } else {
            None
        }
    }

    #[inline]
    #[must_use]
    pub const fn is_uninit(self) -> bool {
        is_tagged_bits(self.0) && tag_of_bits(self.0) == TAG_UNINIT
    }

    #[inline]
    #[must_use]
    pub const fn is_occupied(self) -> bool {
        !self.is_uninit()
    }
}

impl fmt::Debug for FlatVal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(x) = self.as_unboxed_float() {
            write!(f, "FlatVal::Float({x})")
        } else if self.is_unit() {
            f.write_str("FlatVal::Unit")
        } else if let Some(b) = self.as_bool() {
            write!(f, "FlatVal::Bool({b})")
        } else if let Some(n) = self.as_int() {
            write!(f, "FlatVal::Int({n})")
        } else if let Some(ptr) = self.ptr_word_idx() {
            write!(f, "FlatVal::Ptr({ptr}@{})", self.ptr_debug_gen14())
        } else if let Some((c, _)) = self.as_static_closure() {
            write!(f, "FlatVal::StaticClosure({c})")
        } else if self.is_reuse_null() {
            f.write_str("FlatVal::ReuseNull")
        } else {
            write!(f, "FlatVal(0x{:016x})", self.0)
        }
    }
}
