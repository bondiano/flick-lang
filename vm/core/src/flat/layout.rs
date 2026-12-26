//! Compact object header bit layout shared between the Engine's `FlatHeap` and
//! native Wasm regions; the NaN-boxed value encoding is `flick_scalar::value`,
//! re-exported here.

pub use flick_scalar::value::{
    GEN14_MASK, PAYLOAD_MASK, PAYLOAD32_MASK, SMALL_FLOAT32, SMALL_INT8, SMALL_INT16, SMALL_UINT8,
    SMALL_UINT16, SMALL_UINT32, SUBTAG_SHIFT, TAG_ARENA_VIEW, TAG_BOOL, TAG_EXTERNAL_CELL,
    TAG_INITIALIZING, TAG_INT, TAG_MASK, TAG_NOMINAL, TAG_OWNER, TAG_PTR, TAG_REUSE_NULL,
    TAG_SHIFT, TAG_SMALL_NUM, TAG_STATIC_CLOSURE, TAG_UNINIT, TAG_UNIT, UNKNOWN_TABLE_IDX,
    is_f64_bits, is_tagged, is_tagged_bits, make_tagged_bits, nominal_inner_tag, nominal_tag_id,
    payload_of_bits, payload32_of_bits, subtag_of_bits, tag_of_bits, val_bool, val_external_cell,
    val_initializing, val_int, val_nominal, val_payload32, val_ptr, val_reuse_null, val_small_num,
    val_static_closure, val_tag, val_uninit, val_unit,
};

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
/// The cell of a variable or a `Ref`: a slot, then the two words below.
pub const CELL_WORDS: usize = 5;
/// The word of a cell with the address of the cell native code wrote before it,
/// or 0 outside a call and before the first write.
pub const CELL_NEXT: usize = 3;
/// The word of a cell with what it held before the first of those writes.
pub const CELL_BEFORE: usize = 4;
/// The iterator of a list: a cell with the index of the next item, then the two
/// words below.
pub const ITER_WORDS: usize = 7;
/// The word of an iterator with the object that has the items.
pub const ITER_ITEMS: usize = 5;
/// The word of an iterator with the index after the last item.
pub const ITER_END: usize = 6;
pub const LIST_SLICE_WORDS: usize = 4;

/// `slots` as a header counts them; `None` when no block has room for that many.
#[expect(clippy::cast_possible_truncation, reason = "checked before")]
#[inline]
#[must_use]
pub const fn inline_slots(slots: usize) -> Option<u16> {
    if slots <= u16::MAX as usize - HEADER_WORDS {
        Some(slots as u16)
    } else {
        None
    }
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
