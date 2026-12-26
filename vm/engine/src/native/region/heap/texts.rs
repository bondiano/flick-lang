//! The texts of strings, which the host keeps and native code asks for.

use std::cmp::Ordering;

use flick_core::ir::memory::StringIntrinsic;
use flick_core::opt::js_number;
use flick_vm_core::flat::native_strings::NewText;
use flick_vm_core::flat::{FlatHeap, FlatVal, OBJ_BIGINT, OBJ_I64, OBJ_U64, TagId};
use flick_vm_core::heap::Data;

use super::bigs;
use crate::flat_string::part;

/// What the import `text` does with its two operands, texts by their indices
/// unless told otherwise. One that makes a text answers its index four times plus
/// its `TextKind`, or -1 when there is no room.
pub(super) mod op {
    /// Makes the literal with this number.
    pub(in super::super) const LITERAL: i32 = 0;
    /// Makes the first text followed by the second.
    pub(in super::super) const JOIN: i32 = 1;
    /// Appends the second text to the first.
    pub(in super::super) const EXTEND: i32 = 2;
    /// Makes the text of a scalar. The second operand is the kind of a 64-bit
    /// integer, whose number comes first, or zero.
    pub(in super::super) const SHOW: i32 = 3;
    /// Counts the UTF-16 units.
    pub(in super::super) const LENGTH: i32 = 4;
    /// Compares the texts: -1, 0 or 1.
    pub(in super::super) const ORDER: i32 = 5;
    /// Compares the text with the literal with this number: 1 or 0.
    pub(in super::super) const IS_LITERAL: i32 = 6;
    pub(in super::super) const FREE: i32 = 7;
    /// Makes the text of a number, which keeps the sign of zero.
    pub(in super::super) const NUMBER: i32 = 8;
    /// Tells whether the first text starts the second: 1 or 0.
    pub(in super::super) const STARTS: i32 = 9;
    /// Tells whether the first text is in the second: 1 or 0.
    pub(in super::super) const IS_IN: i32 = 10;
    /// Makes the name of the constructor with this tag.
    pub(in super::super) const NAME: i32 = 11;
    /// Tells the UTF-16 unit at the first number. For this one and the next three
    /// see [`super::NEW_TEXT`]. A second number other than zero makes a negative
    /// one count from the end. The answer is [`super::NOTHING`] when the text ends
    /// before that.
    pub(in super::super) const UNIT: i32 = 12;
    /// Tells the code point that starts there.
    pub(in super::super) const POINT: i32 = 13;
    /// Makes the text of the UTF-16 unit there.
    pub(in super::super) const CHAR: i32 = 14;
    /// Makes what one of [`super::PARTS`] takes for the two numbers. This is the
    /// first of them.
    pub(in super::super) const PART: i32 = 15;
    /// Makes the `BigInt` with the digits of the literal with this number.
    pub(in super::super) const BIG: i32 = 19;
    /// Makes the `BigInt` of an integer. The operands are those of [`SHOW`].
    pub(in super::super) const BIG_OF: i32 = 20;
    /// Makes the text of a `BigInt`, by the index of its digits.
    pub(in super::super) const BIG_SHOW: i32 = 21;
    pub(in super::super) const BIG_NEGATE: i32 = 22;
    /// Like [`IS_LITERAL`] for the digits of a `BigInt`.
    pub(in super::super) const IS_BIG: i32 = 23;
    /// The first of the operators on two of `BigInt`.
    pub(in super::super) const BIG_ARITH: i32 = 24;
}

/// A bit next to the index of a text: its string is one of the running call. The
/// other operand is then two numbers, the first in the lower half.
pub(super) const NEW_TEXT: i64 = 1 << 32;
/// What there is after the end of a text.
pub(super) const NOTHING: i32 = -2;
pub(super) const PARTS: [StringIntrinsic; 4] = [
    StringIntrinsic::TakeLeft,
    StringIntrinsic::TakeRight,
    StringIntrinsic::Slice,
    StringIntrinsic::Substring,
];

/// Runs the import `text`.
pub(super) fn run(heap: &mut FlatHeap, literals: &[String], op: i32, a: i64, b: i64) -> i32 {
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "native code passes indices"
    )]
    let (first, second) = (a as u32, b as u32);
    match op {
        op::JOIN | op::ORDER | op::STARTS | op::IS_IN => heap.count_native_reads(&[first, second]),
        op::LENGTH | op::IS_BIG => heap.count_native_reads(&[first]),
        _ => {}
    }
    let result = match op {
        op::LITERAL => made(heap.new_text(literals[first as usize].clone())),
        op::JOIN => made(heap.join_texts(first, second)),
        op::EXTEND => made(heap.extend_text(first, second)),
        op::SHOW => {
            let text = if b == i64::from(OBJ_BIGINT) {
                bigs::digits_of(heap, a, b).map(|digits| digits + "n")
            } else {
                wide_text(a, b).or_else(|| shown(FlatVal::from_raw(a.cast_unsigned())))
            };
            text.and_then(|text| made(heap.new_text(text)))
        }
        op::NAME => made(heap.new_text(TagId::from_raw(first).as_str().to_owned())),
        op::NUMBER => {
            number(FlatVal::from_raw(a.cast_unsigned())).and_then(|text| made(heap.new_text(text)))
        }
        op::LENGTH => heap.text_len(first).and_then(|units| units.try_into().ok()),
        op::ORDER => order(heap, first, second).map(|order| order as i32),
        op::IS_LITERAL => (heap.text(first)).map(|text| (text == literals[second as usize]).into()),
        op::STARTS => tell(heap, first, second, |part, text| text.starts_with(part)),
        op::IS_IN => tell(heap, first, second, |part, text| text.contains(part)),
        op::BIG => made(heap.new_digits(literals[first as usize].clone())),
        op::BIG_OF => bigs::digits_of(heap, a, b).and_then(|digits| made(heap.new_digits(digits))),
        op::IS_BIG => bigs::is_literal(heap, first, &literals[second as usize]).map(i32::from),
        op::BIG_SHOW.. => made(bigs::run(heap, op, first, second)),
        op::FREE => {
            heap.free_text(first);
            Some(0)
        }
        _ => read(heap, op, a, b),
    };
    result.unwrap_or(-1)
}

fn made(text: Option<NewText>) -> Option<i32> {
    let (idx, kind) = text?;
    (i32::try_from(idx).ok()?.checked_mul(4)).map(|idx| idx | kind as i32)
}

/// Runs the operations on the UTF-16 units of `text`.
fn read(heap: &mut FlatHeap, op: i32, text: i64, numbers: i64) -> Option<i32> {
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "the halves of an operand"
    )]
    let (idx, first, second) = (text as u32, numbers as i32, (numbers >> 32) as i32);
    let units = heap.text_units(idx, text & NEW_TEXT != 0)?;
    if op >= op::PART {
        let op = PARTS[usize::try_from(op - op::PART).ok()?];
        let part = part(op, [first, second], units.len());
        return match units.slice_to_data(part.start, part.end).0 {
            Data::String(text) => made(heap.new_text(text)),
            Data::Utf16(units) => made(heap.new_units(units)),
            _ => None,
        };
    }
    let mut at = i64::from(first);
    if second != 0 && at < 0 {
        at += i64::try_from(units.len()).ok()?;
    }
    let Some(at) = usize::try_from(at).ok().filter(|&at| at < units.len()) else {
        return Some(NOTHING);
    };
    match op {
        op::UNIT => units.get(at).map(i32::from),
        op::POINT => units.code_point_at(at),
        _ => {
            let unit = units.get(at)?;
            made(heap.new_units(vec![unit]))
        }
    }
}

fn tell(heap: &FlatHeap, a: u32, b: u32, is_so: fn(&str, &str) -> bool) -> Option<i32> {
    Some(is_so(heap.text(a)?, heap.text(b)?).into())
}

/// The text of the 64-bit integer with this `number`, if `kind` is one of those.
pub(super) fn wide_text(number: i64, kind: i64) -> Option<String> {
    match u8::try_from(kind) {
        Ok(OBJ_I64) => Some(number.to_string()),
        Ok(OBJ_U64) => Some(number.cast_unsigned().to_string()),
        _ => None,
    }
}

fn order(heap: &FlatHeap, first: u32, second: u32) -> Option<Ordering> {
    if let Some(order) = bigs::order(heap, first, second) {
        return Some(order);
    }
    if let (Some(a), Some(b)) = (heap.text(first), heap.text(second)) {
        return Some(if a == b {
            Ordering::Equal
        } else {
            a.encode_utf16().cmp(b.encode_utf16())
        });
    }
    Some(heap.units(first)?.cmp(&heap.units(second)?))
}

fn number(value: FlatVal) -> Option<String> {
    match value.as_unboxed_float() {
        Some(zero) if zero == 0.0 && zero.is_sign_negative() => Some("-0".into()),
        Some(value) => Some(js_number(value)),
        None => value.as_int().map(|value| value.to_string()),
    }
}

fn shown(value: FlatVal) -> Option<String> {
    if let Some(value) = value.as_int() {
        return Some(value.to_string());
    }
    if let Some(value) = value.as_bool() {
        return Some(value.to_string());
    }
    value.as_unboxed_float().map(js_number)
}
