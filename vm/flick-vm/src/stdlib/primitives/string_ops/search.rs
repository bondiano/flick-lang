//! Zero-copy UTF-8 fast paths and exact UTF-16 fallbacks for string search,
//! splitting, line scanning, code-point iteration, and replacement.

use super::{data_list, option_int, string_list_with_ascii};
use crate::reference::{AsciiState, Data, Error, Heap, StringRef, StringUnits, Value};
use crate::stdlib::hooks::{Fuel, charge};

pub(in crate::stdlib::primitives) fn starts_with(
    heap: &Heap,
    needle: &Value,
    subject: &Value,
) -> Result<bool, Error> {
    Ok(
        match (heap.string_ref(needle)?, heap.string_ref(subject)?) {
            (StringRef::Utf8(n, _), StringRef::Utf8(s, _)) => s.starts_with(n),
            (StringRef::Utf16(n), StringRef::Utf16(s)) => s.starts_with(n),
            (StringRef::Utf16(n), StringRef::Utf8(s, _)) => {
                let mut it = s.encode_utf16();
                n.iter().all(|&u| it.next() == Some(u))
            }
            (StringRef::Utf8(n, _), StringRef::Utf16(s)) => {
                let mut it = s.iter().copied();
                n.encode_utf16().all(|u| it.next() == Some(u))
            }
        },
    )
}

pub(in crate::stdlib::primitives) fn includes(
    heap: &Heap,
    needle: &Value,
    subject: &Value,
) -> Result<bool, Error> {
    Ok(
        match (heap.string_ref(needle)?, heap.string_ref(subject)?) {
            (StringRef::Utf8(n, _), StringRef::Utf8(s, _)) => s.contains(n),
            (StringRef::Utf16(n), StringRef::Utf16(s)) => utf16_contains(s, n),
            (StringRef::Utf8(n, _), StringRef::Utf16(s)) => {
                if n.is_empty() {
                    true
                } else if n.is_ascii() {
                    utf16_contains_ascii(s, n.as_bytes())
                } else {
                    let nu: Vec<u16> = n.encode_utf16().collect();
                    utf16_contains(s, &nu)
                }
            }
            (StringRef::Utf16(n), StringRef::Utf8(s, state)) => {
                if n.is_empty() {
                    true
                } else if state == AsciiState::Ascii
                    || (state == AsciiState::Unknown && s.is_ascii())
                {
                    ascii_contains_utf16(s.as_bytes(), n)
                } else if let Some(cached) = heap.cached_utf16(subject) {
                    utf16_contains(cached, n)
                } else {
                    let su: Vec<u16> = s.encode_utf16().collect();
                    utf16_contains(&su, n)
                }
            }
        },
    )
}

pub(super) fn ends_with(
    heap: &Heap,
    suffix: &Value,
    subject: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let matched = match (heap.string_ref(suffix)?, heap.string_ref(subject)?) {
        (StringRef::Utf8(suf, _), StringRef::Utf8(s, _)) => {
            charge(fuel, suf.len())?;
            s.ends_with(suf)
        }
        (StringRef::Utf16(suf), StringRef::Utf16(s)) => {
            charge(fuel, suf.len())?;
            s.ends_with(suf)
        }
        (StringRef::Utf16(suf), StringRef::Utf8(s, _)) => {
            charge(fuel, suf.len())?;
            str_ends_with_utf16(s, suf)
        }
        (StringRef::Utf8(suf, _), StringRef::Utf16(s)) => {
            charge(fuel, suf.len())?;
            utf16_ends_with_str(s, suf)
        }
    };
    Ok(Value::Bool(matched))
}

pub(super) fn index_of(
    heap: &mut Heap,
    part: &Value,
    subject: &Value,
    last: bool,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    if let (StringRef::Utf8(p, _), StringRef::Utf8(s, state)) =
        (heap.string_ref(part)?, heap.string_ref(subject)?)
    {
        if p.is_empty() {
            let idx = if last {
                let len = heap.string_units(subject)?.len();
                i32::try_from(len).ok()
            } else {
                Some(0)
            };
            return option_int(heap, idx);
        }
        charge(fuel, s.len().saturating_add(p.len()))?;
        let found = if last { s.rfind(p) } else { s.find(p) }.and_then(|byte_idx| {
            let unit_idx = if state == AsciiState::Ascii || s[..byte_idx].is_ascii() {
                byte_idx
            } else {
                s[..byte_idx].encode_utf16().count()
            };
            i32::try_from(unit_idx).ok()
        });
        return option_int(heap, found);
    }
    let found = {
        let (p_units, s_units) = heap.string_units_pair(part, subject)?;
        charge(fuel, s_units.len().saturating_add(p_units.len()))?;
        string_units_index_of(s_units, p_units, last)
    };
    option_int(heap, found)
}

pub(super) fn split(
    heap: &mut Heap,
    sep: &Value,
    subject: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    if let (StringRef::Utf8(sep_s, _), StringRef::Utf8(subj_s, subj_state)) =
        (heap.string_ref(sep)?, heap.string_ref(subject)?)
    {
        charge(fuel, subj_s.len().saturating_add(sep_s.len()))?;
        if !sep_s.is_empty() {
            let known_ascii = subj_state == AsciiState::Ascii;
            let parts: Vec<String> = subj_s.split(sep_s).map(str::to_owned).collect();
            return string_list_with_ascii(heap, parts, known_ascii);
        }
        if subj_s.is_empty() {
            let empty = heap.try_alloc_string(String::new(), AsciiState::Ascii)?;
            return heap.construct("$list", vec![empty]);
        }
        if subj_state == AsciiState::Ascii || subj_s.is_ascii() {
            let parts: Vec<String> = subj_s
                .bytes()
                .map(|b| String::from(char::from(b)))
                .collect();
            return string_list_with_ascii(heap, parts, true);
        }
        let units: Vec<u16> = subj_s.encode_utf16().collect();
        let mut values = Vec::with_capacity(units.len());
        for unit in units {
            match heap.try_alloc_utf16_unit(unit) {
                Ok(val) => values.push(val),
                Err(err) => {
                    heap.drop_values(values)?;
                    return Err(err);
                }
            }
        }
        return heap.construct("$list", values);
    }

    let parts = {
        let (sep_u, subj_u) = heap.string_units_pair(sep, subject)?;
        charge(fuel, subj_u.len().saturating_add(sep_u.len()))?;
        split_units(subj_u, sep_u)
    };
    data_list(heap, parts)
}

pub(super) fn lines(
    heap: &mut Heap,
    arg: &Value,
    keep: bool,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    match heap.string_ref(arg)? {
        StringRef::Utf8(s, state) => {
            charge(fuel, s.len())?;
            let known_ascii = state == AsciiState::Ascii;
            let parts = lines_of_str(s, keep);
            string_list_with_ascii(heap, parts, known_ascii)
        }
        StringRef::Utf16(units) => {
            charge(fuel, units.len())?;
            let parts = lines_of_utf16(units, keep);
            data_list(heap, parts)
        }
    }
}

pub(super) fn chars(heap: &mut Heap, arg: &Value, fuel: Fuel<'_>) -> Result<Value, Error> {
    match heap.string_ref(arg)? {
        StringRef::Utf8(s, state) => {
            charge(fuel, s.len())?;
            let known_ascii = state == AsciiState::Ascii;
            let parts: Vec<String> = s
                .chars()
                .map(|ch| {
                    let mut buf = String::with_capacity(ch.len_utf8());
                    buf.push(ch);
                    buf
                })
                .collect();
            string_list_with_ascii(heap, parts, known_ascii)
        }
        StringRef::Utf16(units) => {
            charge(fuel, units.len())?;
            let mut parts = Vec::with_capacity(units.len());
            let mut i = 0;
            while i < units.len() {
                let len = if (0xD800..=0xDBFF).contains(&units[i])
                    && i + 1 < units.len()
                    && (0xDC00..=0xDFFF).contains(&units[i + 1])
                {
                    2
                } else {
                    1
                };
                parts.push(StringUnits::Utf16(units).slice_to_data(i, i + len));
                i += len;
            }
            data_list(heap, parts)
        }
    }
}

pub(super) fn replace_all(
    heap: &mut Heap,
    pat: &Value,
    repl: &Value,
    subject: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    if let (StringRef::Utf8(p, _), StringRef::Utf8(r, r_state), StringRef::Utf8(s, s_state)) = (
        heap.string_ref(pat)?,
        heap.string_ref(repl)?,
        heap.string_ref(subject)?,
    ) {
        if !p.is_empty() {
            charge(
                fuel,
                s.len().saturating_add(p.len()).saturating_add(r.len()),
            )?;
            let out = s.replace(p, r);
            let out_state = if s_state == AsciiState::Ascii && r_state == AsciiState::Ascii {
                AsciiState::Ascii
            } else {
                AsciiState::Unknown
            };
            return heap.try_alloc_string(out, out_state);
        }
        if s_state == AsciiState::Ascii || s.is_ascii() {
            charge(fuel, s.len().saturating_add(r.len()))?;
            let mut out = String::with_capacity(
                s.len()
                    .saturating_add(r.len().saturating_mul(s.len().saturating_add(1))),
            );
            out.push_str(r);
            for ch in s.chars() {
                out.push(ch);
                out.push_str(r);
            }
            let out_state = if r_state == AsciiState::Ascii {
                AsciiState::Ascii
            } else {
                AsciiState::Unknown
            };
            return heap.try_alloc_string(out, out_state);
        }
    }
    let units = heap.utf16_units(subject)?;
    let pat_u = heap.utf16_units(pat)?;
    let repl_u = heap.utf16_units(repl)?;
    charge(
        fuel,
        units
            .len()
            .saturating_add(pat_u.len())
            .saturating_add(repl_u.len()),
    )?;
    let out = utf16_replace_all(&units, &pat_u, &repl_u);
    heap.try_alloc_utf16_slice(&out)
}

pub(super) fn lines_of_str(s: &str, keep: bool) -> Vec<String> {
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

fn units_match_at(subject: StringUnits<'_>, pos: usize, pat: StringUnits<'_>) -> bool {
    match (subject, pat) {
        (StringUnits::Ascii(s), StringUnits::Ascii(p)) => &s[pos..pos + p.len()] == p,
        (StringUnits::Utf16(s), StringUnits::Utf16(p)) => &s[pos..pos + p.len()] == p,
        (StringUnits::Ascii(s), StringUnits::Utf16(p)) => s[pos..pos + p.len()]
            .iter()
            .zip(p)
            .all(|(&b, &u)| u16::from(b) == u),
        (StringUnits::Utf16(s), StringUnits::Ascii(p)) => s[pos..pos + p.len()]
            .iter()
            .zip(p)
            .all(|(&u, &b)| u == u16::from(b)),
    }
}

fn string_units_index_of(
    subject: StringUnits<'_>,
    part: StringUnits<'_>,
    last: bool,
) -> Option<i32> {
    if part.is_empty() {
        let idx = if last { subject.len() } else { 0 };
        return i32::try_from(idx).ok();
    }
    if part.len() > subject.len() {
        return None;
    }
    let range = 0..=subject.len() - part.len();
    let idx = if last {
        range.rev().find(|&i| units_match_at(subject, i, part))?
    } else {
        range
            .into_iter()
            .find(|&i| units_match_at(subject, i, part))?
    };
    i32::try_from(idx).ok()
}

fn split_units(subject: StringUnits<'_>, sep: StringUnits<'_>) -> Vec<(Data, AsciiState)> {
    let mut out = Vec::new();
    if sep.is_empty() {
        if subject.is_empty() {
            out.push((Data::String(String::new()), AsciiState::Ascii));
        } else {
            out.reserve(subject.len());
            for i in 0..subject.len() {
                out.push(subject.slice_to_data(i, i + 1));
            }
        }
        return out;
    }
    let sep_len = sep.len();
    let mut start = 0;
    let mut i = 0;
    while i + sep_len <= subject.len() {
        if units_match_at(subject, i, sep) {
            out.push(subject.slice_to_data(start, i));
            i += sep_len;
            start = i;
        } else {
            i += 1;
        }
    }
    out.push(subject.slice_to_data(start, subject.len()));
    out
}

fn utf16_replace_all(subject: &[u16], pat: &[u16], repl: &[u16]) -> Vec<u16> {
    if pat.is_empty() {
        let mut out = Vec::with_capacity(subject.len() + repl.len() * (subject.len() + 1));
        out.extend_from_slice(repl);
        for &u in subject {
            out.push(u);
            out.extend_from_slice(repl);
        }
        return out;
    }
    let mut out = Vec::with_capacity(subject.len());
    let mut i = 0;
    while i < subject.len() {
        if i + pat.len() <= subject.len() && &subject[i..i + pat.len()] == pat {
            out.extend_from_slice(repl);
            i += pat.len();
        } else {
            out.push(subject[i]);
            i += 1;
        }
    }
    out
}
