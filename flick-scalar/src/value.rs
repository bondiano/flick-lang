//! The NaN-boxed 64-bit value (`Val64`) shared by the Engine's flat heap and
//! its native regions.
//!
//! A word whose top 14 bits are all 1 is a tagged value: bits 46..50 hold its
//! tag and bits 0..46 its payload. Every other word is an unboxed `f64`. A
//! nominal value packs the tag of its one-word payload (bits 42..46), its
//! interned tag id (bits 32..42) and the payload's low 32 bits.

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
pub const fn val_unit() -> u64 {
    TAG_MASK | (TAG_UNIT << TAG_SHIFT)
}

#[inline]
#[must_use]
pub const fn val_initializing() -> u64 {
    TAG_MASK | (TAG_INITIALIZING << TAG_SHIFT)
}

#[inline]
#[must_use]
pub const fn val_uninit() -> u64 {
    TAG_MASK | (TAG_UNINIT << TAG_SHIFT)
}

#[inline]
#[must_use]
pub const fn val_reuse_null() -> u64 {
    TAG_MASK | (TAG_REUSE_NULL << TAG_SHIFT)
}

#[inline]
#[must_use]
// a branch rather than `b as u64`: Anneal's symbolic runs cannot cast a `bool`
#[allow(clippy::bool_to_int_with_if, reason = "verified with Anneal")]
pub const fn val_bool(b: bool) -> u64 {
    TAG_MASK | (TAG_BOOL << TAG_SHIFT) | if b { 1 } else { 0 }
}

#[inline]
#[must_use]
// `as` rather than `cast_unsigned`: Anneal admits casts but not that call
#[allow(
    clippy::cast_sign_loss,
    reason = "the payload holds the Int's two's complement bits"
)]
pub const fn val_int(v: i32) -> u64 {
    TAG_MASK | (TAG_INT << TAG_SHIFT) | ((v as u32) as u64)
}

#[inline]
#[must_use]
pub const fn val_ptr(offset: u32) -> u64 {
    TAG_MASK | (TAG_PTR << TAG_SHIFT) | (offset as u64)
}

#[inline]
#[must_use]
pub const fn val_external_cell(idx: u32) -> u64 {
    TAG_MASK | (TAG_EXTERNAL_CELL << TAG_SHIFT) | (idx as u64)
}

#[inline]
#[must_use]
pub const fn val_static_closure(code: u32, table_idx: u32) -> u64 {
    let tid = (table_idx as u64) & 0x3FFF;
    TAG_MASK | (TAG_STATIC_CLOSURE << TAG_SHIFT) | (tid << 32) | (code as u64)
}

#[inline]
#[must_use]
pub const fn val_small_num(subtag: u32, bits32: u32) -> u64 {
    TAG_MASK | (TAG_SMALL_NUM << TAG_SHIFT) | ((subtag as u64) << 32) | (bits32 as u64)
}

#[inline]
#[must_use]
pub const fn val_nominal(inner_tag: u64, tag_id: u32, payload32: u32) -> u64 {
    TAG_MASK
        | (TAG_NOMINAL << TAG_SHIFT)
        | ((inner_tag & 0xF) << 42)
        | (((tag_id as u64) & 0x3FF) << 32)
        | (payload32 as u64)
}

#[inline]
#[must_use]
pub const fn is_tagged(v: u64) -> bool {
    (v & TAG_MASK) == TAG_MASK
}

#[inline]
#[must_use]
pub const fn val_tag(v: u64) -> u64 {
    (v >> TAG_SHIFT) & 0xF
}

#[inline]
#[must_use]
pub const fn val_payload32(v: u64) -> u32 {
    (v & PAYLOAD32_MASK) as u32
}

#[inline]
#[must_use]
pub const fn nominal_inner_tag(v: u64) -> u64 {
    (v >> 42) & 0xF
}

#[inline]
#[must_use]
pub const fn nominal_tag_id(v: u64) -> u32 {
    ((v >> 32) & 0x3FF) as u32
}

#[cfg(test)]
mod tests {
    use super::{
        TAG_BOOL, TAG_INT, TAG_NOMINAL, is_f64_bits, is_tagged, make_tagged_bits,
        nominal_inner_tag, nominal_tag_id, payload_of_bits, payload32_of_bits, tag_of_bits,
        val_bool, val_int, val_nominal, val_payload32, val_tag,
    };

    #[test]
    fn values_round_trip_through_their_words() {
        let w = val_int(-5);
        assert!(is_tagged(w) && !is_f64_bits(w));
        assert_eq!(val_tag(w), TAG_INT);
        assert_eq!(val_payload32(w).cast_signed(), -5);
        assert_eq!(
            w,
            make_tagged_bits(TAG_INT, u64::from((-5i32).cast_unsigned()))
        );
        assert_eq!(tag_of_bits(val_bool(true)), TAG_BOOL);
        assert_eq!(payload_of_bits(val_bool(true)), 1);
        let n = val_nominal(TAG_INT, 1023, 7);
        assert_eq!(val_tag(n), TAG_NOMINAL);
        assert_eq!(
            (
                nominal_inner_tag(n),
                nominal_tag_id(n),
                payload32_of_bits(n)
            ),
            (TAG_INT, 1023, 7)
        );
        assert!(is_f64_bits(1.5f64.to_bits()));
    }
}
