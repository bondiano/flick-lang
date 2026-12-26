//! The texts of strings, which the host keeps and native code asks for.

use std::cmp::Ordering;

use flick_core::opt::js_number;
use flick_vm_core::flat::native_strings::NewText;
use flick_vm_core::flat::{FlatHeap, FlatVal, OBJ_I64, OBJ_U64};

/// What the import `text` does with its two operands, texts by their indices
/// unless told otherwise. One that makes a text answers twice its index, plus
/// one when it is ASCII, or -1 when there is no room.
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
}

/// Runs the import `text`.
pub(super) fn run(heap: &mut FlatHeap, literals: &[String], op: i32, a: i64, b: i64) -> i32 {
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "native code passes indices"
    )]
    let (first, second) = (a as u32, b as u32);
    let result = match op {
        op::LITERAL => made(heap.new_text(literals[first as usize].clone())),
        op::JOIN => join(heap, first, second),
        op::EXTEND => made(heap.extend_text(first, second)),
        op::SHOW => {
            let text = match u8::try_from(b) {
                Ok(OBJ_I64) => Some(a.to_string()),
                Ok(OBJ_U64) => Some(a.cast_unsigned().to_string()),
                _ => shown(FlatVal::from_raw(a.cast_unsigned())),
            };
            text.and_then(|text| made(heap.new_text(text)))
        }
        op::NUMBER => {
            number(FlatVal::from_raw(a.cast_unsigned())).and_then(|text| made(heap.new_text(text)))
        }
        op::LENGTH => (heap.text(first)).map(|text| {
            let units = if text.is_ascii() {
                text.len()
            } else {
                text.encode_utf16().count()
            };
            i32::try_from(units).unwrap_or(i32::MAX)
        }),
        op::ORDER => order(heap, first, second).map(|order| order as i32),
        op::IS_LITERAL => (heap.text(first)).map(|text| (text == literals[second as usize]).into()),
        op::STARTS => tell(heap, first, second, |part, text| text.starts_with(part)),
        op::IS_IN => tell(heap, first, second, |part, text| text.contains(part)),
        op::FREE => {
            heap.free_text(first);
            Some(0)
        }
        _ => None,
    };
    result.unwrap_or(-1)
}

fn made(text: Option<NewText>) -> Option<i32> {
    let (idx, is_ascii) = text?;
    i32::try_from(idx)
        .ok()?
        .checked_mul(2)
        .map(|idx| idx | i32::from(is_ascii))
}

fn join(heap: &mut FlatHeap, first: u32, second: u32) -> Option<i32> {
    let text = [heap.text(first)?, heap.text(second)?].concat();
    made(heap.new_text(text))
}

fn tell(heap: &FlatHeap, a: u32, b: u32, is_so: fn(&str, &str) -> bool) -> Option<i32> {
    Some(is_so(heap.text(a)?, heap.text(b)?).into())
}

fn order(heap: &FlatHeap, first: u32, second: u32) -> Option<Ordering> {
    let (a, b) = (heap.text(first)?, heap.text(second)?);
    Some(if a == b {
        Ordering::Equal
    } else {
        a.encode_utf16().cmp(b.encode_utf16())
    })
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
