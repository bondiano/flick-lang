//! Exact UTF-16 key representation for JSON objects and `ReadonlyRecord`
//! values whose keys include lone surrogates.
//!
//! Canonical invariant (mirroring `Data::String` vs `Data::Utf16`):
//! - Objects whose keys are all valid UTF-16 (no lone surrogates) are stored as
//!   `Data::Record` with UTF-8 field names.
//! - Objects with at least one lone-surrogate key are stored as
//!   `Data::Tagged { tag: "$utf16_record", fields: [k0, v0, k1, v1, ...] }`
//!   where each `k_i` is allocated via `heap.alloc_utf16`.

use std::mem;

use flick_core::opt::json_string;

use super::{Data, Error, Fuel, Heap, Value, charge, show_utf16_string};

pub(super) const UTF16_RECORD_TAG: &str = "$utf16_record";
pub(super) type Utf16Pairs = Vec<(Vec<u16>, Value)>;

/// Parses an ECMAScript canonical array index (`0..2^32 - 1`) from UTF-16 units.
pub(super) fn array_index_utf16(units: &[u16]) -> Option<u32> {
    let &first = units.first()?;
    if !(u16::from(b'0')..=u16::from(b'9')).contains(&first) {
        return None;
    }
    if first == u16::from(b'0') && units.len() > 1 {
        return None;
    }
    let mut acc = 0_u64;
    for &u in units {
        if !(u16::from(b'0')..=u16::from(b'9')).contains(&u) {
            return None;
        }
        acc = acc
            .checked_mul(10)?
            .checked_add(u64::from(u - u16::from(b'0')))?;
        if acc >= u64::from(u32::MAX) {
            return None;
        }
    }
    u32::try_from(acc).ok()
}

/// Inserts or updates `(key, value)` maintaining ECMAScript `OwnPropertyKeys`
/// order using exact UTF-16 code-unit key comparison.
pub(super) fn put_js_key_utf16(
    fields: &mut Vec<(Vec<u16>, Value)>,
    key: Vec<u16>,
    value: Value,
) -> Option<Value> {
    if let Some(pos) = fields.iter().position(|(k, _)| k == &key) {
        let old = mem::replace(&mut fields[pos].1, value);
        return Some(old);
    }
    let at = if let Some(n) = array_index_utf16(&key) {
        fields
            .iter()
            .position(|(k, _)| array_index_utf16(k).is_none_or(|m| m > n))
            .unwrap_or(fields.len())
    } else {
        fields.len()
    };
    fields.insert(at, (key, value));
    None
}

pub(super) fn drop_utf16_pairs(
    heap: &mut Heap,
    pairs: Vec<(Vec<u16>, Value)>,
) -> Result<(), Error> {
    heap.drop_values(pairs.into_iter().map(|(_, v)| v).collect())
}

pub(super) fn dup_utf16_pairs(
    heap: &mut Heap,
    pairs: &[(Vec<u16>, Value)],
) -> Result<Vec<(Vec<u16>, Value)>, Error> {
    let mut out = Vec::with_capacity(pairs.len());
    for (k, v) in pairs {
        match heap.dup(v) {
            Ok(owned) => out.push((k.clone(), owned)),
            Err(err) => {
                drop_utf16_pairs(heap, out)?;
                return Err(err);
            }
        }
    }
    Ok(out)
}

/// Allocates a `Data::Record` when every key is valid UTF-16, or a canonical
/// `$utf16_record` tagged cell when at least one key contains a lone surrogate.
pub(super) fn alloc_utf16_record(
    heap: &mut Heap,
    pairs: Vec<(Vec<u16>, Value)>,
) -> Result<Value, Error> {
    let all_utf8 = pairs.iter().all(|(k, _)| String::from_utf16(k).is_ok());
    if all_utf8 {
        let mut utf8 = Vec::with_capacity(pairs.len());
        for (k, v) in pairs {
            let s = String::from_utf16(&k).expect("checked valid UTF-16 key");
            utf8.push((s, v));
        }
        return heap.record(utf8);
    }
    let mut flat = Vec::with_capacity(pairs.len() * 2);
    for (k, v) in pairs {
        flat.push(heap.alloc_utf16(k));
        flat.push(v);
    }
    heap.construct(UTF16_RECORD_TAG, flat)
}

pub(super) fn record_len(heap: &Heap, val: &Value) -> Result<Option<usize>, Error> {
    let Value::Object(token) = val else {
        return Ok(None);
    };
    Ok(match &heap.object(token.id())?.data {
        Data::Record(fields) => Some(fields.len()),
        Data::Tagged { tag, fields, .. }
            if tag == UTF16_RECORD_TAG && fields.len().is_multiple_of(2) =>
        {
            Some(fields.len() / 2)
        }
        _ => None,
    })
}

pub(super) fn record_utf16_pairs(heap: &Heap, val: &Value) -> Result<Option<Utf16Pairs>, Error> {
    let Value::Object(token) = val else {
        return Ok(None);
    };
    match &heap.object(token.id())?.data {
        Data::Record(fields) => Ok(Some(
            fields
                .iter()
                .map(|(k, v)| (k.encode_utf16().collect(), v.representation()))
                .collect(),
        )),
        Data::Tagged { tag, fields, .. }
            if tag == UTF16_RECORD_TAG && fields.len().is_multiple_of(2) =>
        {
            let mut out = Vec::with_capacity(fields.len() / 2);
            for [key, val] in fields.as_chunks::<2>().0 {
                out.push((heap.utf16_units(key)?, val.representation()));
            }
            Ok(Some(out))
        }
        _ => Ok(None),
    }
}

pub(super) fn key_eq_utf16(heap: &Heap, key_val: &Value, want: &[u16]) -> Result<bool, Error> {
    let Value::Object(tok) = key_val else {
        return Err(Error::ExpectedString);
    };
    match &heap.object(tok.id())?.data {
        Data::String(s) => Ok(s.encode_utf16().eq(want.iter().copied())),
        Data::Utf16(u) => Ok(u.as_slice() == want),
        _ => Err(Error::ExpectedString),
    }
}

pub(super) fn utf16_key_value_eq(heap: &Heap, left: &Value, right: &Value) -> Result<bool, Error> {
    let (Value::Object(a), Value::Object(b)) = (left, right) else {
        return Err(Error::ExpectedString);
    };
    match (&heap.object(a.id())?.data, &heap.object(b.id())?.data) {
        (Data::String(x), Data::String(y)) => Ok(x == y),
        (Data::Utf16(x), Data::Utf16(y)) => Ok(x == y),
        (Data::String(_), Data::Utf16(_)) | (Data::Utf16(_), Data::String(_)) => Ok(false),
        _ => Err(Error::ExpectedString),
    }
}

/// Enqueues order-independent value pairs for two `$utf16_record` field slices.
pub(super) fn equal_utf16_records<'a>(
    heap: &Heap,
    a: &'a [Value],
    b: &'a [Value],
    pending: &mut Vec<(&'a Value, &'a Value)>,
) -> Result<bool, Error> {
    if a.len() != b.len() {
        return Ok(false);
    }
    for [ak, av] in a.as_chunks::<2>().0 {
        let mut matched = None;
        for [bk, bv] in b.as_chunks::<2>().0 {
            if utf16_key_value_eq(heap, ak, bk)? {
                matched = Some(bv);
                break;
            }
        }
        let Some(right) = matched else {
            return Ok(false);
        };
        pending.push((av, right));
    }
    Ok(true)
}

/// Looks up `key` in a `Data::Record` or `$utf16_record`, returning `None` for
/// non-record values or absent keys.
pub(super) fn lookup_utf16_key_opt(
    heap: &Heap,
    val: &Value,
    key: &[u16],
) -> Result<Option<Value>, Error> {
    let Value::Object(tok) = val else {
        return Ok(None);
    };
    match &heap.object(tok.id())?.data {
        Data::Record(fields) => {
            let Ok(key_str) = String::from_utf16(key) else {
                return Ok(None);
            };
            Ok(fields
                .iter()
                .find(|(k, _)| *k == &key_str)
                .map(|(_, v)| v.representation()))
        }
        Data::Tagged { tag, fields, .. }
            if tag == UTF16_RECORD_TAG && fields.len().is_multiple_of(2) =>
        {
            for [k, v] in fields.as_chunks::<2>().0 {
                if key_eq_utf16(heap, k, key)? {
                    return Ok(Some(v.representation()));
                }
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}

/// Formats a key `Value` (`Data::String` or `Data::Utf16`) as a JSON string
/// literal, escaping lone surrogates as `\ud800`..`\udfff`.
pub(super) fn format_json_key_str(heap: &Heap, key_val: &Value) -> Result<String, Error> {
    let Value::Object(tok) = key_val else {
        return Err(Error::ExpectedString);
    };
    match &heap.object(tok.id())?.data {
        Data::String(s) => Ok(json_string(s)),
        Data::Utf16(u) => Ok(show_utf16_string(u)),
        _ => Err(Error::ExpectedString),
    }
}

pub(super) fn write_json_key(
    heap: &Heap,
    key_val: &Value,
    out: &mut String,
    fuel: Fuel<'_>,
) -> Result<(), Error> {
    let Value::Object(tok) = key_val else {
        return Err(Error::ExpectedString);
    };
    match &heap.object(tok.id())?.data {
        Data::String(s) => {
            charge(fuel, s.len())?;
            out.push_str(&json_string(s));
            Ok(())
        }
        Data::Utf16(u) => {
            charge(fuel, u.len())?;
            out.push_str(&show_utf16_string(u));
            Ok(())
        }
        _ => Err(Error::ExpectedString),
    }
}
