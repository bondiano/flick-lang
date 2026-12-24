//! The order of primitive values that live in objects, read where they are.

use std::cmp::Ordering;

use crate::bigint_norm::bigint_order;
use crate::heap::StringRef;

use super::cold::ColdObject;
use super::heap::FlatHeap;
use super::val::FlatVal;

impl FlatHeap {
    /// How two strings, `Int64`, `UInt64` or `BigInt` compare; `None` for other
    /// values and for a `BigInt` that is not written in plain decimal digits.
    #[must_use]
    pub fn object_order(&self, left: FlatVal, right: FlatVal) -> Option<Ordering> {
        if let (Ok(a), Ok(b)) = (self.string_ref(left), self.string_ref(right)) {
            return Some(match (a, b) {
                (StringRef::Utf8(a, _), StringRef::Utf8(b, _)) if a == b => Ordering::Equal,
                (StringRef::Utf8(a, _), StringRef::Utf8(b, _)) => {
                    a.encode_utf16().cmp(b.encode_utf16())
                }
                (StringRef::Utf8(a, _), StringRef::Utf16(b)) => {
                    a.encode_utf16().cmp(b.iter().copied())
                }
                (StringRef::Utf16(a), StringRef::Utf8(b, _)) => {
                    a.iter().copied().cmp(b.encode_utf16())
                }
                (StringRef::Utf16(a), StringRef::Utf16(b)) => a.cmp(b),
            });
        }
        if let (Ok(a), Ok(b)) = (self.as_int64(left), self.as_int64(right)) {
            return Some(a.cmp(&b));
        }
        if let (Ok(a), Ok(b)) = (self.as_uint64(left), self.as_uint64(right)) {
            return Some(a.cmp(&b));
        }
        Some(bigint_order(
            self.decimal_bigint(left)?,
            self.decimal_bigint(right)?,
        ))
    }

    fn decimal_bigint(&self, val: FlatVal) -> Option<&str> {
        let ptr = self.check_ptr(val).ok()?;
        let idx = Self::cold_idx_of_header(self.word0(ptr), self.word1(ptr))?;
        let ColdObject::BigInt(text) = self.cold_get(idx)? else {
            return None;
        };
        let digits = text.strip_prefix('-').unwrap_or(text);
        let plain = digits.bytes().all(|digit| digit.is_ascii_digit())
            && (text == "0" || !digits.is_empty() && !digits.starts_with('0'));
        plain.then_some(text)
    }
}
