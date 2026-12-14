//! Shared NaN-boxed 64-bit value representation and compact object header bit
//! layout shared between Engine `FlatVal`/`FlatHeap` and native Wasm regions.

pub const TAG_MASK: u64 = 0xFFFC_0000_0000_0000;
pub const TAG_SHIFT: u32 = 46;
pub const PAYLOAD_MASK: u64 = 0x0000_3FFF_FFFF_FFFF;
pub const PAYLOAD32_MASK: u64 = 0x0000_0000_FFFF_FFFF;
pub const SUBTAG_SHIFT: u32 = 32;
pub const GEN14_MASK: u64 = 0x3FFF;
pub const UNKNOWN_TABLE_IDX: u32 = 0x3FFF;

pub const TAG_UNIT: u64 = 0;
pub const TAG_BOOL: u64 = 1;
pub const TAG_INT: u64 = 2;
pub const TAG_PTR: u64 = 3;
pub const TAG_STATIC_CLOSURE: u64 = 4;
pub const TAG_EXTERNAL_CELL: u64 = 5;
pub const TAG_REUSE_NULL: u64 = 6;
pub const TAG_SMALL_NUM: u64 = 7;
pub const TAG_NOMINAL: u64 = 8;
pub const TAG_OWNER: u64 = 9;
pub const TAG_ARENA_VIEW: u64 = 10;
pub const TAG_INITIALIZING: u64 = 14;
pub const TAG_UNINIT: u64 = 15;

pub const SMALL_INT8: u64 = 0;
pub const SMALL_INT16: u64 = 1;
pub const SMALL_UINT8: u64 = 2;
pub const SMALL_UINT16: u64 = 3;
pub const SMALL_UINT32: u64 = 4;
pub const SMALL_FLOAT32: u64 = 5;

pub const OBJ_FREE: u8 = 0;
pub const OBJ_STRING: u8 = 1;
pub const OBJ_UTF16: u8 = 2;
pub const OBJ_TAGGED: u8 = 3;
pub const OBJ_RECORD: u8 = 4;
pub const OBJ_CLOSURE: u8 = 5;
pub const OBJ_DICT: u8 = 6;
pub const OBJ_VAR_CELL: u8 = 7;
pub const OBJ_BOXED_AGG: u8 = 8;
pub const OBJ_LIST_SLICE: u8 = 9;
pub const OBJ_I64: u8 = 10;
pub const OBJ_U64: u8 = 11;
pub const OBJ_BOXED_F64: u8 = 12;
pub const OBJ_LIST_ITER: u8 = 13;
pub const OBJ_AGGREGATE: u8 = 14;
pub const OBJ_REUSE_TOKEN: u8 = 15;
pub const OBJ_CELL: u8 = 16;
pub const OBJ_ARENA: u8 = 17;
pub const OBJ_LAZY: u8 = 18;
pub const OBJ_LOCAL_ARRAY: u8 = 19;
pub const OBJ_CAUSE: u8 = 20;
pub const OBJ_RECOVERY: u8 = 21;
pub const OBJ_SERVICE_TAG: u8 = 22;
pub const OBJ_CONTEXT: u8 = 23;
pub const OBJ_LAYER: u8 = 24;
pub const OBJ_EXIT: u8 = 25;
pub const OBJ_SEQ: u8 = 26;
pub const OBJ_BYTES: u8 = 27;
pub const OBJ_BIGINT: u8 = 28;
pub const OBJ_COLD: u8 = 29;

pub const OBJ_FLAG_AGGREGATE: u8 = 0x01;
pub const OBJ_FLAG_STRING_ASCII: u8 = 0x02;
pub const OBJ_FLAG_ORDINARY_TAG: u8 = 0x04;
pub const OBJ_FLAG_COLD_PAYLOAD: u8 = 0x08;
pub const OBJ_FLAG_REUSE_ELIGIBLE: u8 = 0x10;
pub const OBJ_FLAG_HAS_LAYOUT: u8 = 0x20;
pub const OBJ_FLAG_REORDERED_RECORD: u8 = 0x40;

pub const HEADER_WORDS: usize = 2;
pub const SCALAR64_WORDS: usize = 2;
pub const VAR_CELL_WORDS: usize = 3;
pub const LIST_SLICE_WORDS: usize = 4;

#[inline]
#[must_use]
pub const fn is_tagged_bits(bits: u64) -> bool {
    (bits & TAG_MASK) == TAG_MASK
}

#[inline]
#[must_use]
pub const fn is_f64_bits(bits: u64) -> bool {
    (bits & TAG_MASK) != TAG_MASK
}

#[inline]
#[must_use]
pub const fn tag_of_bits(bits: u64) -> u64 {
    (bits >> TAG_SHIFT) & 0xF
}

#[inline]
#[must_use]
pub const fn payload_of_bits(bits: u64) -> u64 {
    bits & PAYLOAD_MASK
}

#[inline]
#[must_use]
pub const fn payload32_of_bits(bits: u64) -> u32 {
    (bits & PAYLOAD32_MASK) as u32
}

#[inline]
#[must_use]
pub const fn subtag_of_bits(bits: u64) -> u32 {
    ((bits >> SUBTAG_SHIFT) & GEN14_MASK) as u32
}

#[inline]
#[must_use]
pub const fn make_tagged_bits(tag: u64, payload: u64) -> u64 {
    TAG_MASK | ((tag & 0xF) << TAG_SHIFT) | (payload & PAYLOAD_MASK)
}

#[inline]
#[must_use]
pub const fn pack_word0(kind: u8, flags: u8, slot_count: u16, refcount: u32) -> u64 {
    (kind as u64) | ((flags as u64) << 8) | ((slot_count as u64) << 16) | ((refcount as u64) << 32)
}

#[inline]
#[must_use]
pub const fn word0_kind(w0: u64) -> u8 {
    (w0 & 0xFF) as u8
}

#[inline]
#[must_use]
pub const fn word0_flags(w0: u64) -> u8 {
    ((w0 >> 8) & 0xFF) as u8
}

#[inline]
#[must_use]
pub const fn word0_slot_count(w0: u64) -> u16 {
    ((w0 >> 16) & 0xFFFF) as u16
}

#[inline]
#[must_use]
pub const fn word0_refcount(w0: u64) -> u32 {
    (w0 >> 32) as u32
}

#[inline]
#[must_use]
pub const fn word0_with_refcount(w0: u64, rc: u32) -> u64 {
    (w0 & 0x0000_0000_FFFF_FFFF) | ((rc as u64) << 32)
}

#[inline]
#[must_use]
pub const fn word0_with_flags(w0: u64, flags: u8) -> u64 {
    (w0 & !0xFF00) | ((flags as u64) << 8)
}

#[inline]
#[must_use]
pub const fn pack_word1(aux_id: u32, cap_words: u16, meta: u16) -> u64 {
    (aux_id as u64) | ((cap_words as u64) << 32) | ((meta as u64) << 48)
}

#[inline]
#[must_use]
pub const fn word1_aux_id(w1: u64) -> u32 {
    (w1 & 0xFFFF_FFFF) as u32
}

#[inline]
#[must_use]
pub const fn word1_cap_words(w1: u64) -> u16 {
    ((w1 >> 32) & 0xFFFF) as u16
}

#[inline]
#[must_use]
pub const fn word1_meta(w1: u64) -> u16 {
    ((w1 >> 48) & 0xFFFF) as u16
}
