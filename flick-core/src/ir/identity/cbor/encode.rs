//! Strict RFC 8949 §4.2.1 iterative canonical CBOR encoder and frame writer.

use super::error::CborError;
use super::value::CborValue;
use super::{
    AI_UINT8, AI_UINT16, AI_UINT32, AI_UINT64, MAJOR_ARRAY, MAJOR_BYTES, MAJOR_MAP, MAJOR_NEGATIVE,
    MAJOR_SIMPLE, MAJOR_TEXT, MAJOR_UNSIGNED, MAX_INLINE_ARG, SIMPLE_FALSE, SIMPLE_NULL,
    SIMPLE_TRUE, len_as_u64,
};

enum EncodeItem<'a> {
    Value(&'a CborValue),
    RawBytes(&'a [u8]),
}

/// Encodes a [`CborValue`] into strict RFC 8949 §4.2.1 deterministic CBOR bytes.
pub fn encode_canonical(value: &CborValue) -> Vec<u8> {
    let mut out = Vec::new();
    encode_canonical_into(value, &mut out);
    out
}

/// Appends the strict RFC 8949 §4.2.1 deterministic CBOR bytes of `value` into `out`.
pub fn encode_canonical_into(value: &CborValue, out: &mut Vec<u8>) {
    let mut stack = vec![EncodeItem::Value(value)];
    while let Some(item) = stack.pop() {
        match item {
            EncodeItem::RawBytes(bytes) => out.extend_from_slice(bytes),
            EncodeItem::Value(val) => match val {
                CborValue::Unsigned(n) => write_head(out, MAJOR_UNSIGNED, *n),
                CborValue::Negative(n) => write_head(out, MAJOR_NEGATIVE, *n),
                CborValue::Bytes(bytes) => {
                    write_head(out, MAJOR_BYTES, len_as_u64(bytes.len()));
                    out.extend_from_slice(bytes);
                }
                CborValue::Text(text) => {
                    write_head(out, MAJOR_TEXT, len_as_u64(text.len()));
                    out.extend_from_slice(text.as_bytes());
                }
                CborValue::Array(items) => {
                    write_head(out, MAJOR_ARRAY, len_as_u64(items.len()));
                    for elem in items.iter().rev() {
                        stack.push(EncodeItem::Value(elem));
                    }
                }
                CborValue::Map(entries) => {
                    write_head(out, MAJOR_MAP, len_as_u64(entries.len()));
                    // BTreeMap iterates in ascending CanonicalKey byte order;
                    // push in reverse so the LIFO stack emits ascending order.
                    for (key, elem) in entries.iter().rev() {
                        stack.push(EncodeItem::Value(elem));
                        stack.push(EncodeItem::RawBytes(key.encoded_bytes()));
                    }
                }
                CborValue::Bool(false) => out.push((MAJOR_SIMPLE << 5) | SIMPLE_FALSE),
                CborValue::Bool(true) => out.push((MAJOR_SIMPLE << 5) | SIMPLE_TRUE),
                CborValue::Null => out.push((MAJOR_SIMPLE << 5) | SIMPLE_NULL),
            },
        }
    }
}

/// Encodes a framed semantic object `[domain, schema, payload]` in canonical CBOR.
pub fn encode_frame(domain: &str, schema: u8, payload: &CborValue) -> Result<Vec<u8>, CborError> {
    if domain.is_empty() {
        return Err(CborError::InvalidSemanticValue(
            "frame domain must not be empty",
        ));
    }
    if schema == 0 {
        return Err(CborError::InvalidSemanticValue(
            "frame schema version must be at least 1",
        ));
    }
    let mut out = Vec::new();
    write_head(&mut out, MAJOR_ARRAY, 3);
    write_head(&mut out, MAJOR_TEXT, len_as_u64(domain.len()));
    out.extend_from_slice(domain.as_bytes());
    write_head(&mut out, MAJOR_UNSIGNED, u64::from(schema));
    encode_canonical_into(payload, &mut out);
    Ok(out)
}

/// Streams canonical CBOR for `[domain, schema, bstr(payload)]` to `sink`
/// without copying `payload`.
pub(in crate::ir::identity) fn stream_bytes_frame(
    domain: &str,
    schema: u8,
    payload: &[u8],
    mut sink: impl FnMut(&[u8]),
) {
    let mut prefix = Vec::with_capacity(1 + 9 + domain.len() + 2 + 9);
    write_head(&mut prefix, MAJOR_ARRAY, 3);
    write_head(&mut prefix, MAJOR_TEXT, len_as_u64(domain.len()));
    prefix.extend_from_slice(domain.as_bytes());
    write_head(&mut prefix, MAJOR_UNSIGNED, u64::from(schema));
    write_head(&mut prefix, MAJOR_BYTES, len_as_u64(payload.len()));
    sink(&prefix);
    sink(payload);
}

fn write_head(out: &mut Vec<u8>, major: u8, value: u64) {
    let prefix = major << 5;
    if let Ok(small) = u8::try_from(value) {
        if small <= MAX_INLINE_ARG {
            out.push(prefix | small);
        } else {
            out.push(prefix | AI_UINT8);
            out.push(small);
        }
    } else if let Ok(v) = u16::try_from(value) {
        out.push(prefix | AI_UINT16);
        out.extend_from_slice(&v.to_be_bytes());
    } else if let Ok(v) = u32::try_from(value) {
        out.push(prefix | AI_UINT32);
        out.extend_from_slice(&v.to_be_bytes());
    } else {
        out.push(prefix | AI_UINT64);
        out.extend_from_slice(&value.to_be_bytes());
    }
}
