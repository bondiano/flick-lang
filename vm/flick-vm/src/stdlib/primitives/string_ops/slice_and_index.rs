//! O(1) string indexing (`at`, `char_at`, `char_code_at`, `code_point_at`) and
//! bounded-copy slicing/trimming/padding/repeating operations.

use std::str;

use flick_core::ir::memory::StringIntrinsic;

use super::{expect_int, is_js_space_u16, js_trim, option_int};
use crate::reference::{AsciiState, Data, Error, Heap, LimitKind, StringRef, StringUnits, Value};
use crate::stdlib::hooks::{Fuel, charge};
use crate::stdlib::primitives::bigint_conversion::js_space;

pub(super) fn char_at(
    heap: &mut Heap,
    first: &Value,
    second: &Value,
    allow_negative: bool,
) -> Result<Value, Error> {
    let unit = {
        let units = heap.string_units(second)?;
        let index = expect_int(first)?;
        let len = i64::try_from(units.len()).unwrap_or(i64::MAX);
        let resolved = if allow_negative && index < 0 {
            len + i64::from(index)
        } else {
            i64::from(index)
        };
        if resolved >= 0
            && let Ok(idx) = usize::try_from(resolved)
        {
            units.get(idx)
        } else {
            None
        }
    };
    match unit {
        Some(u) => {
            let text = heap.try_alloc_utf16_unit(u)?;
            heap.construct("Prelude.Option.Some", vec![text])
        }
        None => heap.construct("Prelude.Option.None", vec![]),
    }
}

pub(super) fn char_code_at(heap: &mut Heap, first: &Value, second: &Value) -> Result<Value, Error> {
    let found = {
        let units = heap.string_units(second)?;
        let index = expect_int(first)?;
        usize::try_from(index)
            .ok()
            .and_then(|idx| units.get(idx))
            .map(i32::from)
    };
    option_int(heap, found)
}

pub(super) fn code_point_at(
    heap: &mut Heap,
    first: &Value,
    second: &Value,
) -> Result<Value, Error> {
    let found = {
        let units = heap.string_units(second)?;
        let index = expect_int(first)?;
        usize::try_from(index)
            .ok()
            .and_then(|idx| units.code_point_at(idx))
    };
    option_int(heap, found)
}

pub(super) fn take_left(
    heap: &mut Heap,
    first: &Value,
    second: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (data, state) = {
        let units = heap.string_units(second)?;
        let count = usize::try_from(expect_int(first)?.max(0))
            .unwrap_or(0)
            .min(units.len());
        charge(fuel, count)?;
        units.slice_to_data(0, count)
    };
    heap.try_allocate_with_ascii_state(data, state)
}

pub(super) fn take_right(
    heap: &mut Heap,
    first: &Value,
    second: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (data, state) = {
        let units = heap.string_units(second)?;
        let len = units.len();
        let count = usize::try_from(expect_int(first)?.max(0))
            .unwrap_or(0)
            .min(len);
        charge(fuel, count)?;
        units.slice_to_data(len - count, len)
    };
    heap.try_allocate_with_ascii_state(data, state)
}

pub(super) fn slice(
    heap: &mut Heap,
    start: &Value,
    end: &Value,
    subject: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (data, state) = {
        let units = heap.string_units(subject)?;
        let len = units.len();
        let s = clamp_slice_idx(expect_int(start)?, len);
        let e = clamp_slice_idx(expect_int(end)?, len);
        let slice_len = e.saturating_sub(s);
        charge(fuel, slice_len)?;
        units.slice_to_data(s, e)
    };
    heap.try_allocate_with_ascii_state(data, state)
}

pub(super) fn substring(
    heap: &mut Heap,
    start: &Value,
    end: &Value,
    subject: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (data, state) = {
        let units = heap.string_units(subject)?;
        let len = units.len();
        let s = usize::try_from(expect_int(start)?.max(0))
            .unwrap_or(0)
            .min(len);
        let e = usize::try_from(expect_int(end)?.max(0))
            .unwrap_or(0)
            .min(len);
        let (lo, hi) = if s <= e { (s, e) } else { (e, s) };
        charge(fuel, hi - lo)?;
        units.slice_to_data(lo, hi)
    };
    heap.try_allocate_with_ascii_state(data, state)
}

pub(super) fn trim(
    heap: &mut Heap,
    op: StringIntrinsic,
    arg: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let (data, state) = match heap.string_ref(arg)? {
        StringRef::Utf8(s, ascii_state) => {
            charge(fuel, s.len())?;
            let trimmed = match op {
                StringIntrinsic::Trim => js_trim(s),
                StringIntrinsic::TrimStart => s.trim_start_matches(js_space),
                StringIntrinsic::TrimEnd => s.trim_end_matches(js_space),
                _ => unreachable!("non-trim string op"),
            };
            let out_state = if ascii_state == AsciiState::Ascii || trimmed.is_empty() {
                AsciiState::Ascii
            } else {
                AsciiState::Unknown
            };
            (Data::String(trimmed.to_owned()), out_state)
        }
        StringRef::Utf16(units) => {
            charge(fuel, units.len())?;
            let start = if op == StringIntrinsic::TrimEnd {
                0
            } else {
                units
                    .iter()
                    .position(|&u| !is_js_space_u16(u))
                    .unwrap_or(units.len())
            };
            let end = if op == StringIntrinsic::TrimStart {
                units.len()
            } else {
                units[start..]
                    .iter()
                    .rposition(|&u| !is_js_space_u16(u))
                    .map_or(start, |idx| start + idx + 1)
            };
            StringUnits::Utf16(units).slice_to_data(start, end)
        }
    };
    heap.try_allocate_with_ascii_state(data, state)
}

pub(super) fn repeat(
    heap: &mut Heap,
    first: &Value,
    second: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let count = usize::try_from(expect_int(first)?.max(0)).unwrap_or(0);
    let (data, state) = match heap.string_ref(second)? {
        StringRef::Utf8(s, ascii_state) => {
            charge(fuel, count.saturating_mul(s.len().max(1)))?;
            if count == 0 || s.is_empty() {
                return heap.try_alloc_string(String::new(), AsciiState::Ascii);
            }
            let total_bytes = s.len().saturating_mul(count);
            if heap.would_exceed_byte_limit(total_bytes) {
                return Err(Error::LimitExceeded(LimitKind::HeapMemory));
            }
            (Data::String(s.repeat(count)), ascii_state)
        }
        StringRef::Utf16(units) => {
            charge(fuel, count.saturating_mul(units.len().max(1)))?;
            if count == 0 || units.is_empty() {
                return heap.try_alloc_string(String::new(), AsciiState::Ascii);
            }
            let total_units = units.len().saturating_mul(count);
            if heap.would_exceed_byte_limit(total_units.saturating_mul(2)) {
                return Err(Error::LimitExceeded(LimitKind::HeapMemory));
            }
            let mut out = Vec::with_capacity(total_units);
            for _ in 0..count {
                out.extend_from_slice(units);
            }
            StringUnits::Utf16(&out).slice_to_data(0, out.len())
        }
    };
    heap.try_allocate_with_ascii_state(data, state)
}

pub(super) fn pad(
    heap: &mut Heap,
    target: &Value,
    fill: &Value,
    subject: &Value,
    pad_start: bool,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let target_len = usize::try_from(expect_int(target)?.max(0)).unwrap_or(0);
    let (data, state) = {
        let (fill_u, subj_u) = heap.string_units_pair(fill, subject)?;
        let subj_len = subj_u.len();
        if target_len <= subj_len || fill_u.is_empty() {
            charge(fuel, subj_len)?;
            subj_u.slice_to_data(0, subj_len)
        } else {
            let needed = target_len - subj_len;
            charge(fuel, subj_len.saturating_add(needed))?;
            if let (StringUnits::Ascii(fill_b), StringUnits::Ascii(subj_b)) = (fill_u, subj_u) {
                let mut out = Vec::with_capacity(target_len);
                if !pad_start {
                    out.extend_from_slice(subj_b);
                }
                let mut rem = needed;
                while rem > 0 {
                    let take = rem.min(fill_b.len());
                    out.extend_from_slice(&fill_b[..take]);
                    rem -= take;
                }
                if pad_start {
                    out.extend_from_slice(subj_b);
                }
                let s = str::from_utf8(&out).expect("ASCII bytes are valid UTF-8");
                (Data::String(s.to_owned()), AsciiState::Ascii)
            } else {
                let mut out = Vec::with_capacity(target_len);
                if !pad_start {
                    push_units(&mut out, subj_u);
                }
                let mut rem = needed;
                while rem > 0 {
                    let take = rem.min(fill_u.len());
                    push_units_prefix(&mut out, fill_u, take);
                    rem -= take;
                }
                if pad_start {
                    push_units(&mut out, subj_u);
                }
                StringUnits::Utf16(&out).slice_to_data(0, out.len())
            }
        }
    };
    heap.try_allocate_with_ascii_state(data, state)
}

fn push_units(out: &mut Vec<u16>, src: StringUnits<'_>) {
    match src {
        StringUnits::Ascii(bytes) => out.extend(bytes.iter().copied().map(u16::from)),
        StringUnits::Utf16(units) => out.extend_from_slice(units),
    }
}

fn push_units_prefix(out: &mut Vec<u16>, src: StringUnits<'_>, count: usize) {
    match src {
        StringUnits::Ascii(bytes) => out.extend(bytes[..count].iter().copied().map(u16::from)),
        StringUnits::Utf16(units) => out.extend_from_slice(&units[..count]),
    }
}

fn clamp_slice_idx(raw: i32, len: usize) -> usize {
    let len_i64 = i64::try_from(len).unwrap_or(i64::MAX);
    let idx = if raw < 0 {
        (len_i64 + i64::from(raw)).max(0)
    } else {
        i64::from(raw).min(len_i64)
    };
    usize::try_from(idx).unwrap_or(len)
}
