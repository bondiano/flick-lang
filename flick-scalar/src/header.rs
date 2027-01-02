//! The two header words of an object in the Engine's flat heap and the sizes of
//! its blocks.
//!
//! The first word has the kind (bits 0..8), the flags (8..16), the count of
//! slots (16..32) and the reference count (32..64). The second has the tag,
//! length or offset (0..32), the size of the block (32..48) and a number that
//! depends on the kind (48..64).

/// The words of a header.
pub const HEADER_WORDS: usize = 2;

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

/// Up to this many words each number is a size of blocks. The larger sizes are
/// the powers of two and the numbers halfway between them.
pub const EXACT_WORDS: usize = 16;
/// Up to this many words the header of a block has its size. For a larger block
/// it has this number plus [`block_class`], which fits the same 16 bits.
pub const PLAIN_CAP: usize = 0x8000;

/// The position of `words`, a size of blocks, among all the sizes.
#[must_use]
pub const fn block_class(words: usize) -> usize {
    if words <= EXACT_WORDS {
        return words - HEADER_WORDS;
    }
    let log = (usize::BITS - 1 - words.leading_zeros()) as usize;
    2 * log + ((words >> (log - 1)) & 1) + 6
}

/// The smallest size of blocks that has `needed` words.
#[inline]
#[must_use]
pub const fn block_size(needed: usize) -> usize {
    if needed <= EXACT_WORDS {
        return if needed < HEADER_WORDS {
            HEADER_WORDS
        } else {
            needed
        };
    }
    #[expect(
        clippy::manual_bit_width,
        reason = "Aeneas has no model of `bit_width`"
    )]
    let power = 1 << (usize::BITS - (needed - 1).leading_zeros());
    let halfway = power / 4 * 3;
    if needed <= halfway { halfway } else { power }
}

/// `cap_words` as a header has it.
#[expect(
    clippy::cast_possible_truncation,
    reason = "there are fewer classes than numbers above PLAIN_CAP"
)]
#[inline]
#[must_use]
pub const fn cap_code(cap_words: usize) -> u16 {
    if cap_words <= PLAIN_CAP {
        cap_words as u16
    } else {
        (PLAIN_CAP + block_class(cap_words)) as u16
    }
}

/// Packs the second word of a header; `cap_words` is the size of the block.
#[inline]
#[must_use]
pub const fn pack_word1(aux_id: u32, cap_words: usize, meta: u16) -> u64 {
    (aux_id as u64) | ((cap_code(cap_words) as u64) << 32) | ((meta as u64) << 48)
}

#[inline]
#[must_use]
pub const fn word1_aux_id(w1: u64) -> u32 {
    (w1 & 0xFFFF_FFFF) as u32
}

/// `w1` with another tag, length or offset.
#[inline]
#[must_use]
pub const fn with_aux(w1: u64, aux_id: u32) -> u64 {
    (w1 & !0xFFFF_FFFF) | aux_id as u64
}

#[inline]
#[must_use]
pub const fn word1_cap_words(w1: u64) -> usize {
    let code = ((w1 >> 32) & 0xFFFF) as usize;
    if code <= PLAIN_CAP {
        return code;
    }
    let class = code - PLAIN_CAP;
    (2 + (class & 1)) << ((class - 6) / 2 - 1)
}

#[inline]
#[must_use]
pub const fn word1_meta(w1: u64) -> u16 {
    ((w1 >> 48) & 0xFFFF) as u16
}
