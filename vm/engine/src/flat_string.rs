//! Native `FlatHeap` fast paths for O(1) string length/indexing/predicates
//! and linear UTF-8/UTF-16 slicing, lines, and split without cold-heap clones.

use flick_core::ir::memory::{Intrinsic, StringIntrinsic};
use flick_vm_core::flat::{FlatHeap, FlatVal};
use flick_vm_core::{AsciiState, Data, Error, StringRef, StringUnits};

use super::flat_hamt_hash::{alloc_list, alloc_option_none, alloc_option_some, flat_charge};
use super::opcode::StringReadKind;

pub(super) fn eval_string_predicate_flat(
    heap: &FlatHeap,
    kind: Intrinsic,
    needle: FlatVal,
    subject: FlatVal,
) -> Result<bool, Error> {
    let matched = match (kind, heap.string_ref(needle)?, heap.string_ref(subject)?) {
        (Intrinsic::StringStartsWith, StringRef::Utf8(n, _), StringRef::Utf8(s, _)) => {
            s.starts_with(n)
        }
        (Intrinsic::StringStartsWith, StringRef::Utf16(n), StringRef::Utf16(s)) => s.starts_with(n),
        (Intrinsic::StringStartsWith, StringRef::Utf16(n), StringRef::Utf8(s, _)) => {
            let mut it = s.encode_utf16();
            n.iter().all(|&u| it.next() == Some(u))
        }
        (Intrinsic::StringStartsWith, StringRef::Utf8(n, _), StringRef::Utf16(s)) => {
            let mut it = s.iter().copied();
            n.encode_utf16().all(|u| it.next() == Some(u))
        }
        (Intrinsic::StringIncludes, StringRef::Utf8(n, _), StringRef::Utf8(s, _)) => s.contains(n),
        (Intrinsic::StringIncludes, StringRef::Utf16(n), StringRef::Utf16(s)) => {
            utf16_contains(s, n)
        }
        (Intrinsic::StringIncludes, StringRef::Utf8(n, _), StringRef::Utf16(s)) => {
            if n.is_empty() {
                true
            } else if n.is_ascii() {
                utf16_contains_ascii(s, n.as_bytes())
            } else {
                let nu: Vec<u16> = n.encode_utf16().collect();
                utf16_contains(s, &nu)
            }
        }
        (Intrinsic::StringIncludes, StringRef::Utf16(n), StringRef::Utf8(s, state)) => {
            if n.is_empty() {
                true
            } else if state == AsciiState::Ascii || (state == AsciiState::Unknown && s.is_ascii()) {
                ascii_contains_utf16(s.as_bytes(), n)
            } else if let Some(cached) = heap.cached_utf16(subject) {
                utf16_contains(cached, n)
            } else {
                let su: Vec<u16> = s.encode_utf16().collect();
                utf16_contains(&su, n)
            }
        }
        _ => {
            return Err(Error::UnsupportedPrimitive(
                "not a string predicate".to_owned(),
            ));
        }
    };
    Ok(matched)
}

pub(super) fn try_eval_string_flat(
    heap: &mut FlatHeap,
    kind: Intrinsic,
    args: &[FlatVal],
    fuel: &mut u64,
) -> Option<Result<FlatVal, Error>> {
    match kind {
        Intrinsic::StringLength => Some(eval_string_length(heap, args[0], fuel)),
        Intrinsic::String(op) => try_eval_string_op(heap, op, args, fuel),
        _ => None,
    }
}

fn eval_string_length(heap: &mut FlatHeap, arg: FlatVal, fuel: &mut u64) -> Result<FlatVal, Error> {
    flat_charge(fuel, 1)?;
    let len = heap.string_units(arg)?.len();
    Ok(FlatVal::from_int(i32::try_from(len).unwrap_or(i32::MAX)))
}

fn try_eval_string_op(
    heap: &mut FlatHeap,
    op: StringIntrinsic,
    args: &[FlatVal],
    fuel: &mut u64,
) -> Option<Result<FlatVal, Error>> {
    match op {
        StringIntrinsic::At
        | StringIntrinsic::CharAt
        | StringIntrinsic::CharCodeAt
        | StringIntrinsic::CodePointAt
        | StringIntrinsic::TakeLeft
        | StringIntrinsic::TakeRight
        | StringIntrinsic::Slice
        | StringIntrinsic::Substring
        | StringIntrinsic::EndsWith
        | StringIntrinsic::Lines
        | StringIntrinsic::LinesWithSeparators
        | StringIntrinsic::Split => {}
        _ => return None,
    }
    if let Err(err) = flat_charge(fuel, 1) {
        return Some(Err(err));
    }
    Some(match op {
        StringIntrinsic::At => eval_char_at(heap, args[0], args[1], true),
        StringIntrinsic::CharAt => eval_char_at(heap, args[0], args[1], false),
        StringIntrinsic::CharCodeAt => eval_char_code_at(heap, args[0], args[1]),
        StringIntrinsic::CodePointAt => eval_code_point_at(heap, args[0], args[1]),
        StringIntrinsic::TakeLeft => eval_take(heap, args[0], args[1], true, fuel),
        StringIntrinsic::TakeRight => eval_take(heap, args[0], args[1], false, fuel),
        StringIntrinsic::Slice => eval_slice(heap, args[0], args[1], args[2], true, fuel),
        StringIntrinsic::Substring => eval_slice(heap, args[0], args[1], args[2], false, fuel),
        StringIntrinsic::EndsWith => eval_ends_with(heap, args[0], args[1], fuel),
        StringIntrinsic::Lines => eval_lines(heap, args[0], false, fuel),
        StringIntrinsic::LinesWithSeparators => eval_lines(heap, args[0], true, fuel),
        StringIntrinsic::Split => eval_split(heap, args[0], args[1], fuel),
        _ => unreachable!("checked above"),
    })
}

fn option_int_flat(heap: &mut FlatHeap, value: Option<i32>) -> Result<FlatVal, Error> {
    match value {
        Some(n) => alloc_option_some(heap, FlatVal::from_int(n)),
        None => alloc_option_none(heap),
    }
}

fn eval_char_at(
    heap: &mut FlatHeap,
    first: FlatVal,
    second: FlatVal,
    allow_negative: bool,
) -> Result<FlatVal, Error> {
    let index = first.as_int().ok_or(Error::ExpectedInt)?;
    let unit = {
        let units = heap.string_units(second)?;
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
            let text = heap.alloc_utf16_unit(u)?;
            alloc_option_some(heap, text)
        }
        None => alloc_option_none(heap),
    }
}

/// Resolves a bounds-checked string read (`char_code_at`, `code_point_at`,
/// `char_at`, `at`) on `FlatHeap` without allocating any `Option` or one-unit
/// `String` (the caller materializes a one-unit string only when `dst` is live).
pub(super) fn string_read_raw(
    heap: &mut FlatHeap,
    kind: StringReadKind,
    need_value: bool,
    first: FlatVal,
    second: FlatVal,
) -> Result<Option<i32>, Error> {
    let index = first.as_int().ok_or(Error::ExpectedInt)?;
    let units = heap.string_units(second)?;
    let idx = match kind {
        StringReadKind::At => {
            let len = i64::try_from(units.len()).unwrap_or(i64::MAX);
            let resolved = if index < 0 {
                len + i64::from(index)
            } else {
                i64::from(index)
            };
            if resolved < 0 {
                return Ok(None);
            }
            let Ok(i) = usize::try_from(resolved) else {
                return Ok(None);
            };
            i
        }
        StringReadKind::CharCodeAt | StringReadKind::CodePointAt | StringReadKind::CharAt => {
            let Ok(i) = usize::try_from(index) else {
                return Ok(None);
            };
            i
        }
    };
    if idx >= units.len() {
        return Ok(None);
    }
    if !need_value {
        return Ok(Some(0));
    }
    Ok(match kind {
        StringReadKind::CharCodeAt | StringReadKind::CharAt | StringReadKind::At => {
            units.get(idx).map(i32::from)
        }
        StringReadKind::CodePointAt => units.code_point_at(idx),
    })
}

fn eval_char_code_at(
    heap: &mut FlatHeap,
    first: FlatVal,
    second: FlatVal,
) -> Result<FlatVal, Error> {
    let found = string_read_raw(heap, StringReadKind::CharCodeAt, true, first, second)?;
    option_int_flat(heap, found)
}

fn eval_code_point_at(
    heap: &mut FlatHeap,
    first: FlatVal,
    second: FlatVal,
) -> Result<FlatVal, Error> {
    let index = first.as_int().ok_or(Error::ExpectedInt)?;
    let found = {
        let units = heap.string_units(second)?;
        usize::try_from(index)
            .ok()
            .and_then(|idx| units.code_point_at(idx))
    };
    option_int_flat(heap, found)
}

fn eval_take(
    heap: &mut FlatHeap,
    first: FlatVal,
    second: FlatVal,
    from_left: bool,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let raw = first.as_int().ok_or(Error::ExpectedInt)?;
    let (data, state) = {
        let units = heap.string_units(second)?;
        let len = units.len();
        let count = usize::try_from(raw.max(0)).unwrap_or(0).min(len);
        flat_charge(fuel, count)?;
        if from_left {
            units.slice_to_data(0, count)
        } else {
            units.slice_to_data(len - count, len)
        }
    };
    heap.alloc_string_slice_data(data, state)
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

fn eval_slice(
    heap: &mut FlatHeap,
    start_val: FlatVal,
    end_val: FlatVal,
    subject: FlatVal,
    allow_negative: bool,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let start_i = start_val.as_int().ok_or(Error::ExpectedInt)?;
    let end_i = end_val.as_int().ok_or(Error::ExpectedInt)?;
    let (data, state) = {
        let units = heap.string_units(subject)?;
        let len = units.len();
        if allow_negative {
            let s = clamp_slice_idx(start_i, len);
            let e = clamp_slice_idx(end_i, len);
            flat_charge(fuel, e.saturating_sub(s))?;
            units.slice_to_data(s, e)
        } else {
            let s = usize::try_from(start_i.max(0)).unwrap_or(0).min(len);
            let e = usize::try_from(end_i.max(0)).unwrap_or(0).min(len);
            let (lo, hi) = if s <= e { (s, e) } else { (e, s) };
            flat_charge(fuel, hi - lo)?;
            units.slice_to_data(lo, hi)
        }
    };
    heap.alloc_string_slice_data(data, state)
}

fn eval_ends_with(
    heap: &FlatHeap,
    suffix: FlatVal,
    subject: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let matched = match (heap.string_ref(suffix)?, heap.string_ref(subject)?) {
        (StringRef::Utf8(suf, _), StringRef::Utf8(s, _)) => {
            flat_charge(fuel, suf.len())?;
            s.ends_with(suf)
        }
        (StringRef::Utf16(suf), StringRef::Utf16(s)) => {
            flat_charge(fuel, suf.len())?;
            s.ends_with(suf)
        }
        (StringRef::Utf16(suf), StringRef::Utf8(s, _)) => {
            flat_charge(fuel, suf.len())?;
            str_ends_with_utf16(s, suf)
        }
        (StringRef::Utf8(suf, _), StringRef::Utf16(s)) => {
            flat_charge(fuel, suf.len())?;
            utf16_ends_with_str(s, suf)
        }
    };
    Ok(FlatVal::from_bool(matched))
}

fn alloc_string_list_utf8(
    heap: &mut FlatHeap,
    parts: Vec<String>,
    known_ascii: bool,
) -> Result<FlatVal, Error> {
    let state = if known_ascii {
        AsciiState::Ascii
    } else {
        AsciiState::Unknown
    };
    let mut vals = Vec::with_capacity(parts.len());
    for part in parts {
        let v = heap.alloc_string_with_ascii(part, state);
        if let Err(err) = heap.check_byte_limit() {
            let _ = heap.drop_val(v);
            heap.drop_values(vals)?;
            return Err(err);
        }
        vals.push(v);
    }
    alloc_list(heap, &vals)
}

fn eval_lines(
    heap: &mut FlatHeap,
    arg: FlatVal,
    keep: bool,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    let (parts, known_ascii) = match heap.string_ref(arg)? {
        StringRef::Utf8(s, state) => {
            flat_charge(fuel, s.len())?;
            (lines_of_str(s, keep), state == AsciiState::Ascii)
        }
        StringRef::Utf16(units) => {
            flat_charge(fuel, units.len())?;
            let pairs = lines_of_utf16(units, keep);
            let mut vals = Vec::with_capacity(pairs.len());
            for (data, state) in pairs {
                match heap.alloc_string_slice_data(data, state) {
                    Ok(v) => vals.push(v),
                    Err(err) => {
                        heap.drop_values(vals)?;
                        return Err(err);
                    }
                }
            }
            return alloc_list(heap, &vals);
        }
    };
    alloc_string_list_utf8(heap, parts, known_ascii)
}

fn eval_split(
    heap: &mut FlatHeap,
    sep: FlatVal,
    subject: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    enum SplitFast {
        Strings(Vec<String>, bool),
        Units(Vec<u16>),
        Fallback,
    }
    let fast = match (heap.string_ref(sep)?, heap.string_ref(subject)?) {
        (StringRef::Utf8(sep_s, _), StringRef::Utf8(subj_s, subj_state)) => {
            flat_charge(fuel, subj_s.len().saturating_add(sep_s.len()))?;
            if !sep_s.is_empty() {
                let parts: Vec<String> = subj_s.split(sep_s).map(str::to_owned).collect();
                SplitFast::Strings(parts, subj_state == AsciiState::Ascii)
            } else if subj_s.is_empty() {
                SplitFast::Strings(vec![String::new()], true)
            } else if subj_state == AsciiState::Ascii || subj_s.is_ascii() {
                let parts: Vec<String> = subj_s
                    .bytes()
                    .map(|b| String::from(char::from(b)))
                    .collect();
                SplitFast::Strings(parts, true)
            } else {
                SplitFast::Units(subj_s.encode_utf16().collect())
            }
        }
        _ => SplitFast::Fallback,
    };
    match fast {
        SplitFast::Strings(parts, known_ascii) => alloc_string_list_utf8(heap, parts, known_ascii),
        SplitFast::Units(units) => {
            let mut vals = Vec::with_capacity(units.len());
            for u in units {
                match heap.alloc_utf16_unit(u) {
                    Ok(v) => vals.push(v),
                    Err(err) => {
                        heap.drop_values(vals)?;
                        return Err(err);
                    }
                }
            }
            alloc_list(heap, &vals)
        }
        SplitFast::Fallback => {
            let (sep_len, subj_len) = {
                let su = heap.string_units(sep)?;
                (su.len(), 0)
            };
            let _ = (sep_len, subj_len);
            let mut parts: Vec<(Data, AsciiState)> = Vec::new();
            let sep_vec: Vec<u16> = match heap.string_units(sep)? {
                StringUnits::Ascii(b) => b.iter().copied().map(u16::from).collect(),
                StringUnits::Utf16(u) => u.to_vec(),
            };
            let subj_units = heap.string_units(subject)?;
            flat_charge(fuel, subj_units.len().saturating_add(sep_vec.len()))?;
            split_units_into(subj_units, &sep_vec, &mut parts);
            let mut vals = Vec::with_capacity(parts.len());
            for (data, state) in parts {
                match heap.alloc_string_slice_data(data, state) {
                    Ok(v) => vals.push(v),
                    Err(err) => {
                        heap.drop_values(vals)?;
                        return Err(err);
                    }
                }
            }
            alloc_list(heap, &vals)
        }
    }
}

fn lines_of_str(s: &str, keep: bool) -> Vec<String> {
    let bytes = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let start = i;
        while i < bytes.len() && bytes[i] != b'\r' && bytes[i] != b'\n' {
            i += 1;
        }
        let mut end = i;
        if i < bytes.len() {
            i += if bytes[i] == b'\r' && bytes.get(i + 1) == Some(&b'\n') {
                2
            } else {
                1
            };
            if keep {
                end = i;
            }
        }
        out.push(s[start..end].to_owned());
    }
    out
}

fn lines_of_utf16(units: &[u16], keep: bool) -> Vec<(Data, AsciiState)> {
    let view = StringUnits::Utf16(units);
    let mut out = Vec::new();
    let mut i = 0;
    while i < units.len() {
        let start = i;
        while i < units.len() && units[i] != u16::from(b'\r') && units[i] != u16::from(b'\n') {
            i += 1;
        }
        let mut end = i;
        if i < units.len() {
            i += if units[i] == u16::from(b'\r') && units.get(i + 1) == Some(&u16::from(b'\n')) {
                2
            } else {
                1
            };
            if keep {
                end = i;
            }
        }
        out.push(view.slice_to_data(start, end));
    }
    out
}

fn split_units_into(subject: StringUnits<'_>, sep: &[u16], out: &mut Vec<(Data, AsciiState)>) {
    if sep.is_empty() {
        if subject.is_empty() {
            out.push((Data::String(String::new()), AsciiState::Ascii));
        } else {
            for i in 0..subject.len() {
                out.push(subject.slice_to_data(i, i + 1));
            }
        }
        return;
    }
    let sep_len = sep.len();
    let mut start = 0;
    let mut i = 0;
    while i + sep_len <= subject.len() {
        let matches = match subject {
            StringUnits::Ascii(s) => s[i..i + sep_len]
                .iter()
                .zip(sep)
                .all(|(&b, &u)| u16::from(b) == u),
            StringUnits::Utf16(s) => &s[i..i + sep_len] == sep,
        };
        if matches {
            out.push(subject.slice_to_data(start, i));
            i += sep_len;
            start = i;
        } else {
            i += 1;
        }
    }
    out.push(subject.slice_to_data(start, subject.len()));
}

fn utf16_contains(subject: &[u16], needle: &[u16]) -> bool {
    needle.is_empty() || subject.windows(needle.len()).any(|w| w == needle)
}

fn utf16_contains_ascii(subject: &[u16], needle: &[u8]) -> bool {
    if needle.is_empty() {
        return true;
    }
    if needle.len() > subject.len() {
        return false;
    }
    (0..=subject.len() - needle.len()).any(|i| {
        subject[i..i + needle.len()]
            .iter()
            .zip(needle)
            .all(|(&u, &b)| u == u16::from(b))
    })
}

fn ascii_contains_utf16(subject: &[u8], needle: &[u16]) -> bool {
    if needle.is_empty() {
        return true;
    }
    if needle.len() > subject.len() || needle.iter().any(|&u| u >= 0x80) {
        return false;
    }
    (0..=subject.len() - needle.len()).any(|i| {
        subject[i..i + needle.len()]
            .iter()
            .zip(needle)
            .all(|(&b, &u)| u16::from(b) == u)
    })
}

fn str_ends_with_utf16(s: &str, suf: &[u16]) -> bool {
    let mut suf_it = suf.iter().rev().copied();
    for ch in s.chars().rev() {
        let mut buf = [0_u16; 2];
        for &u in ch.encode_utf16(&mut buf).iter().rev() {
            match suf_it.next() {
                Some(expected) if expected == u => {}
                Some(_) => return false,
                None => return true,
            }
        }
    }
    suf_it.next().is_none()
}

fn utf16_ends_with_str(s: &[u16], suf: &str) -> bool {
    let mut s_it = s.iter().rev().copied();
    for ch in suf.chars().rev() {
        let mut buf = [0_u16; 2];
        for &u in ch.encode_utf16(&mut buf).iter().rev() {
            if s_it.next() != Some(u) {
                return false;
            }
        }
    }
    true
}
