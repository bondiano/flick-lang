//! Object kinds, flags and word offsets shared between the Engine's `FlatHeap`
//! and native Wasm regions. The header words are `flick_scalar::header` and the
//! NaN-boxed value encoding is `flick_scalar::value`, both re-exported here.

pub use flick_scalar::header::{
    EXACT_WORDS, HEADER_WORDS, PLAIN_CAP, block_class, block_size, cap_code, inline_slots,
    pack_word0, pack_word1, with_aux, word0_flags, word0_kind, word0_refcount, word0_slot_count,
    word0_with_flags, word0_with_refcount, word1_aux_id, word1_cap_words, word1_meta,
};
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
/// A list. Its length has the place of the tag, and its first word counts no
/// slots.
pub const OBJ_LIST: u8 = 30;
/// A list whose items are side by side. Its length has the place of the tag, as
/// in [`OBJ_LIST`], and its first word counts the words of an item. The two
/// words after the header are the header of an item as an object of its own;
/// they read as numbers, so all words after the header count as slots.
pub const OBJ_FLAT_LIST: u8 = 31;

pub const OBJ_FLAG_AGGREGATE: u8 = 0x01;
pub const OBJ_FLAG_STRING_ASCII: u8 = 0x02;
pub const OBJ_FLAG_ORDINARY_TAG: u8 = 0x04;
pub const OBJ_FLAG_COLD_PAYLOAD: u8 = 0x08;
pub const OBJ_FLAG_REUSE_ELIGIBLE: u8 = 0x10;
pub const OBJ_FLAG_HAS_LAYOUT: u8 = 0x20;
pub const OBJ_FLAG_REORDERED_RECORD: u8 = 0x40;
/// Object lives inside a bounded Engine scratch arena slab (`#2564`).
/// RC dup/drop/reuse skip refcount traffic in O(1); mixed RC children are
/// released deterministically when the owning scope resets or closes.
pub const OBJ_FLAG_SCRATCH_ARENA: u8 = 0x80;

pub const SCALAR64_WORDS: usize = 2;
/// The cell of a variable or a `Ref`: a slot, then the two words below.
pub const CELL_WORDS: usize = 5;
/// The word of a cell with the address of the cell native code wrote before it,
/// or 0 outside a call and before the first write.
pub const CELL_NEXT: usize = 3;
/// The word of a cell with what it held before the first of those writes.
pub const CELL_BEFORE: usize = 4;
/// The iterator of a list: a cell with the index of the next item, then the three
/// words below.
pub const ITER_WORDS: usize = 8;
/// The word of an iterator with the object that has the items.
pub const ITER_ITEMS: usize = 5;
/// The word of an iterator with the index after the last item.
pub const ITER_END: usize = 6;
/// The word of an iterator over a flat list with the object of an earlier item,
/// for the next one, or the unit value.
pub const ITER_SPARE: usize = 7;
pub const LIST_SLICE_WORDS: usize = 4;
/// The words between the header of a flat list and its first item.
pub const ITEM_HEADER_WORDS: usize = HEADER_WORDS;
/// The items of a flat list have no more fields than this.
pub const MAX_ITEM_FIELDS: u16 = 8;

/// The count of slots of the object with these two words.
#[inline]
#[must_use]
pub const fn object_slots(w0: u64, w1: u64) -> usize {
    match word0_kind(w0) {
        OBJ_LIST => word1_aux_id(w1) as usize,
        OBJ_FLAT_LIST => {
            ITEM_HEADER_WORDS + word1_aux_id(w1) as usize * word0_slot_count(w0) as usize
        }
        _ => word0_slot_count(w0) as usize,
    }
}

/// Whether the object with this first word is a list that has its items itself.
#[inline]
#[must_use]
pub const fn is_list(w0: u64) -> bool {
    matches!(word0_kind(w0), OBJ_LIST | OBJ_FLAT_LIST)
}

/// The word of the first item, counted from the start of the list with this
/// first word, and the words of an item.
#[inline]
#[must_use]
pub const fn item_words(w0: u64) -> (usize, usize) {
    if word0_kind(w0) == OBJ_FLAT_LIST {
        (
            HEADER_WORDS + ITEM_HEADER_WORDS,
            word0_slot_count(w0) as usize,
        )
    } else {
        (HEADER_WORDS, 1)
    }
}
