//! Capitalization, margin stripping, and Unicode normalization helpers for `String`.

use unicode_normalization::UnicodeNormalization;

use super::search::lines_of_str;
use crate::reference::{AsciiState, Data, Error, Heap, StringRef, Value};
use crate::stdlib::hooks::{Fuel, charge};

pub(super) fn capitalize(
    heap: &mut Heap,
    arg: &Value,
    upper: bool,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    match heap.string_ref(arg)? {
        StringRef::Utf8(s, ascii_state) => {
            charge(fuel, s.len())?;
            let mut chars = s.chars();
            let Some(first) = chars.next() else {
                return heap.try_alloc_string(String::new(), AsciiState::Ascii);
            };
            let rest = chars.as_str();
            let mut out = String::with_capacity(s.len());
            if upper {
                out.extend(first.to_uppercase());
            } else {
                out.extend(first.to_lowercase());
            }
            out.push_str(rest);
            let out_state = if ascii_state == AsciiState::Ascii {
                AsciiState::Ascii
            } else {
                AsciiState::Unknown
            };
            heap.try_alloc_string(out, out_state)
        }
        StringRef::Utf16(units) => {
            charge(fuel, units.len())?;
            let out = capitalize_utf16_units(units, upper);
            heap.try_alloc_utf16_slice(&out)
        }
    }
}

fn capitalize_utf16_units(units: &[u16], upper: bool) -> Vec<u16> {
    let Some(&first) = units.first() else {
        return Vec::new();
    };
    let (ch, rest) = if (0xD800..=0xDBFF).contains(&first)
        && let Some(&second) = units.get(1)
        && (0xDC00..=0xDFFF).contains(&second)
    {
        let cp = 0x10000 + ((u32::from(first) - 0xD800) << 10) + (u32::from(second) - 0xDC00);
        (char::from_u32(cp), &units[2..])
    } else {
        (char::from_u32(u32::from(first)), &units[1..])
    };
    let mut out: Vec<u16> = match ch {
        Some(c) => {
            let mapped = if upper {
                c.to_uppercase().to_string()
            } else {
                c.to_lowercase().to_string()
            };
            mapped.encode_utf16().collect()
        }
        None => units[..units.len() - rest.len()].to_vec(),
    };
    out.extend_from_slice(rest);
    out
}

pub(super) fn strip_margin(s: &str, margin: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for line in lines_of_str(s, true) {
        let trimmed = line.trim_start_matches(|c: char| c <= ' ');
        if margin.encode_utf16().count() == 1
            && let Some(rest) = trimmed.strip_prefix(margin)
        {
            out.push_str(rest);
        } else {
            out.push_str(&line);
        }
    }
    out
}

#[derive(Clone, Copy)]
enum NormalForm {
    Nfc,
    Nfd,
    Nfkc,
    Nfkd,
}

fn parse_normal_form(heap: &Heap, form: &Value) -> Result<NormalForm, Error> {
    let Value::Object(tok) = form else {
        return Err(Error::ExpectedObject);
    };
    let Data::Tagged { tag, .. } = &heap.object(tok.id)?.data else {
        return Err(Error::ExpectedObject);
    };
    match tag.rsplit('.').next().unwrap_or(tag) {
        "NFC" => Ok(NormalForm::Nfc),
        "NFD" => Ok(NormalForm::Nfd),
        "NFKC" => Ok(NormalForm::Nfkc),
        "NFKD" => Ok(NormalForm::Nfkd),
        _ => Err(Error::RangeError(format!(
            "Invalid normalization form: {tag}"
        ))),
    }
}

pub(super) fn normalize(
    heap: &mut Heap,
    form_val: &Value,
    subject: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let form = parse_normal_form(heap, form_val)?;
    match heap.string_ref(subject)? {
        StringRef::Utf8(s, ascii_state) => {
            charge(fuel, s.len())?;
            if ascii_state == AsciiState::Ascii || s.is_ascii() {
                return heap.try_alloc_string(s.to_owned(), AsciiState::Ascii);
            }
            let out: String = match form {
                NormalForm::Nfc => s.nfc().collect(),
                NormalForm::Nfd => s.nfd().collect(),
                NormalForm::Nfkc => s.nfkc().collect(),
                NormalForm::Nfkd => s.nfkd().collect(),
            };
            heap.try_alloc_string(out, AsciiState::Unknown)
        }
        StringRef::Utf16(units) => {
            charge(fuel, units.len())?;
            let out = normalize_utf16_units(form, units);
            heap.try_alloc_utf16_slice(&out)
        }
    }
}

fn push_normalized_segment(form: NormalForm, segment: &str, out: &mut Vec<u16>) {
    let mut buf = [0_u16; 2];
    let push_ch = |ch: char| out.extend_from_slice(ch.encode_utf16(&mut buf));
    match form {
        NormalForm::Nfc => segment.nfc().for_each(push_ch),
        NormalForm::Nfd => segment.nfd().for_each(push_ch),
        NormalForm::Nfkc => segment.nfkc().for_each(push_ch),
        NormalForm::Nfkd => segment.nfkd().for_each(push_ch),
    }
}

fn normalize_utf16_units(form: NormalForm, units: &[u16]) -> Vec<u16> {
    let mut out = Vec::with_capacity(units.len());
    let mut segment = String::new();
    for decoded in char::decode_utf16(units.iter().copied()) {
        match decoded {
            Ok(ch) => segment.push(ch),
            Err(unpaired) => {
                if !segment.is_empty() {
                    push_normalized_segment(form, &segment, &mut out);
                    segment.clear();
                }
                out.push(unpaired.unpaired_surrogate());
            }
        }
    }
    if !segment.is_empty() {
        push_normalized_segment(form, &segment, &mut out);
    }
    out
}
