//! The value ABI of the plugin boundary, `flick.vm-plugin` 0.1.0: a table
//! of the same form as a backend's `descriptor.value-abi`, which
//! `flick_backend::validate_value_abi` accepts, and the conversions that
//! keep to it. A value outside it is refused with the table's reason.

use flick_backend::{Abi, AbiConversion, AbiDirection, ValueAbi, ValueAbiEntry, ValueAbiRefusal};

use flick_vm_core::plugins_buffers::BufferHost;

use super::{PluginError, PluginValue};
use crate::reference::{Data, Error, Heap, Value};

pub const VALUE_ABI_NAME: &str = "flick.vm-plugin";
pub const VALUE_ABI_VERSION: &str = "0.1.0";

/// What crosses: `(lang item, Flick type, WIT case)`.
const ENTRIES: [(&str, &str, &str); 14] = [
    ("unit", "Unit", "unit"),
    ("bool", "Bool", "bool(bool)"),
    ("int", "Int", "int(s32)"),
    ("int8", "Int8", "int8(s8)"),
    ("int16", "Int16", "int16(s16)"),
    ("int64", "Int64", "int64(s64)"),
    ("uint8", "UInt8", "uint8(u8)"),
    ("uint16", "UInt16", "uint16(u16)"),
    ("uint32", "UInt32", "uint32(u32)"),
    ("uint64", "UInt64", "uint64(u64)"),
    ("float", "Float", "float(f64)"),
    ("float32", "Float32", "float32(f32)"),
    ("string", "String", "string(string)"),
    ("bytes", "Bytes", "bytes(buffer)"),
];

const REFUSALS: [(&str, &str); 7] = [
    ("bigint", "pass an Int64 or the digits as a String"),
    (
        "list",
        "lists do not cross the plugin boundary in 0.1.0; pass Bytes or a String",
    ),
    (
        "tuple",
        "tuples do not cross the plugin boundary in 0.1.0; pass each field",
    ),
    (
        "function",
        "a closure belongs to the VM's heap and cannot cross",
    ),
    (
        "option",
        "variants do not cross in 0.1.0; return a sentinel or fail",
    ),
    (
        "record",
        "a record crosses as its fields, in the order of their labels, only as a \
         parameter whose fields are scalars",
    ),
    (
        "adt",
        "user-defined variants have no stable layout; pass scalar fields",
    ),
];

/// The table of what crosses the plugin boundary, in a backend's form.
#[must_use]
pub fn value_abi() -> ValueAbi {
    ValueAbi {
        abi: Abi {
            name: VALUE_ABI_NAME.to_owned(),
            version: VALUE_ABI_VERSION.to_owned(),
        },
        opaque_type: "none: no handle crosses".to_owned(),
        catch_error_type: "string".to_owned(),
        catch_lang_item: Some("string".to_owned()),
        entries: ENTRIES
            .iter()
            .map(|&(key, flick_type, host_type)| {
                let (conversion, notes) = if key == "bytes" {
                    (
                        AbiConversion::View,
                        "a buffer in the plugin's memory, lent to the call or moved to it",
                    )
                } else {
                    (AbiConversion::Copy, "copied into the call and out of it")
                };
                ValueAbiEntry {
                    key: key.to_owned(),
                    flick_type: flick_type.to_owned(),
                    host_type: host_type.to_owned(),
                    conversion,
                    direction: AbiDirection::Both,
                    notes: notes.to_owned(),
                }
            })
            .collect(),
        unsupported: REFUSALS
            .iter()
            .map(|&(key, reason)| ValueAbiRefusal {
                key: key.to_owned(),
                reason: reason.to_owned(),
            })
            .collect(),
        fallback_reason: "only the types of the table cross the plugin boundary".to_owned(),
        admits_copied_data: false,
    }
}

/// What a record's fields may be: a record crosses as its fields.
const SCALARS: [&str; 12] = [
    "Unit", "Bool", "Int", "Int8", "Int16", "Int64", "UInt8", "UInt16", "UInt32", "UInt64",
    "Float", "Float32",
];

/// Whether `row` (the contents inside `->{...}`) names only effects permitted
/// on plugin boundary arrows (`Alloc`, `State`, `IO`, and when `allow_async`
/// is true, `Async`).
pub(super) fn is_allowed_effect_row(row: &str, allow_async: bool) -> bool {
    for part in row.split(',').map(str::trim).filter(|s| !s.is_empty()) {
        let ok = matches!(
            part,
            "Alloc" | "Prelude.Alloc" | "State" | "Prelude.State" | "IO" | "Prelude.IO"
        ) || (allow_async && matches!(part, "Async" | "Prelude.Async"));
        if !ok {
            return false;
        }
    }
    true
}

/// Whether a signature names only the table's types, and records of
/// scalars as parameters, a check made when a plugin loads, before a
/// program links to it.
pub(super) fn check_signature(
    plugin: &str,
    name: &str,
    signature: &str,
    allow_async: bool,
) -> Result<(), PluginError> {
    let refuse = |reason: String| PluginError::Unbound {
        plugin: plugin.to_owned(),
        binding: name.to_owned(),
        reason: format!("declares `{signature}`, and {reason}"),
    };
    let types = arrow_parts_checked(signature, allow_async).map_err(refuse)?;
    let result = types.len() - 1;
    for (at, ty) in types.into_iter().enumerate() {
        let ty = ty
            .trim()
            .trim_start_matches('(')
            .trim_end_matches(')')
            .trim();
        if let Some(fields) = ty.strip_prefix('{').and_then(|t| t.strip_suffix('}')) {
            if at == result {
                return Err(refuse(
                    "a record result does not cross; return its fields one by one".to_owned(),
                ));
            }
            for field in fields.split(';').filter(|f| !f.trim().is_empty()) {
                let scalar = field.split_once(':').map(|(_, t)| t.trim());
                if !scalar.is_some_and(|t| SCALARS.contains(&t)) {
                    return Err(refuse(format!(
                        "the field `{}` is not a scalar, which a record's fields must be",
                        field.trim()
                    )));
                }
            }
        } else if !ENTRIES.iter().any(|&(_, flick_type, _)| flick_type == ty) {
            let head = ty.split_whitespace().next().unwrap_or(ty);
            return Err(refuse(format!(
                "`{head}` is not in the value ABI `{VALUE_ABI_NAME}@{VALUE_ABI_VERSION}`"
            )));
        }
    }
    Ok(())
}

/// The types of a signature between its arrows; an effect row `->{...}`
/// belongs to its arrow, and a record's braces to the record.
#[cfg(any(test, all(feature = "native-regions", not(target_arch = "wasm32"))))]
pub(super) fn arrow_parts(signature: &str) -> Vec<&str> {
    arrow_parts_checked(signature, true).unwrap_or_else(|_| vec![signature])
}

fn arrow_parts_checked(signature: &str, allow_async: bool) -> Result<Vec<&str>, String> {
    // bytes, not chars: the ASCII separators keep every slice on a char boundary
    let bytes = signature.as_bytes();
    let mut parts = Vec::new();
    let (mut depth, mut start, mut at) = (0_usize, 0, 0);
    while at < bytes.len() {
        let rest = &bytes[at..];
        if depth == 0 && rest.starts_with(b"->") {
            parts.push(&signature[start..at]);
            at += 2;
            if bytes.get(at) == Some(&b'{')
                && let Some(rel_end) = bytes[at + 1..].iter().position(|&b| b == b'}')
            {
                let row = &signature[at + 1..at + 1 + rel_end];
                if !is_allowed_effect_row(row, allow_async) {
                    return Err(format!("effect row `{{{row}}}` is not permitted here"));
                }
                at += 2 + rel_end;
            }
            start = at;
            continue;
        }
        match rest[0] {
            b'{' => depth += 1,
            b'}' => depth = depth.saturating_sub(1),
            _ => {}
        }
        at += 1;
    }
    parts.push(&signature[start..]);
    Ok(parts)
}

/// Copies an argument out of the heap into `out`, its bytes into a buffer
/// of `buffers` moved to the call and a record as its fields, in the order
/// of their labels; the caller keeps it.
pub(crate) fn to_plugin(
    heap: &Heap,
    value: &Value,
    buffers: &dyn BufferHost,
    out: &mut Vec<PluginValue>,
) -> Result<(), Error> {
    if let Value::Object(token) = value
        && let Data::Record(fields) = &heap.object(token.id())?.data
    {
        let mut fields: Vec<_> = fields.iter().collect();
        fields.sort_unstable_by_key(|&(label, _)| label);
        for (_, field) in fields {
            out.push(scalar(field)?);
        }
        return Ok(());
    }
    out.push(match value {
        Value::Object(_) => match heap.string_lossy(value) {
            Ok(text) => PluginValue::String(text),
            Err(_) => {
                PluginValue::OwnedBytes(buffers.adopt(heap.bytes(value).map_err(|_| refused())?)?)
            }
        },
        _ => scalar(value)?,
    });
    Ok(())
}

fn scalar(value: &Value) -> Result<PluginValue, Error> {
    Ok(match value {
        Value::Unit => PluginValue::Unit,
        Value::Bool(v) => PluginValue::Bool(*v),
        Value::Int(v) => PluginValue::Int(*v),
        Value::Int8(v) => PluginValue::Int8(*v),
        Value::Int16(v) => PluginValue::Int16(*v),
        Value::Int64(v) => PluginValue::Int64(*v),
        Value::UInt8(v) => PluginValue::Uint8(*v),
        Value::UInt16(v) => PluginValue::Uint16(*v),
        Value::UInt32(v) => PluginValue::Uint32(*v),
        Value::UInt64(v) => PluginValue::Uint64(*v),
        Value::Float(v) => PluginValue::Float(*v),
        Value::Float32(v) => PluginValue::Float32(*v),
        _ => return Err(refused()),
    })
}

/// Moves a result into the heap, within its limit, its bytes taken out of
/// `buffers`.
pub(crate) fn from_plugin(
    heap: &mut Heap,
    value: PluginValue,
    buffers: &dyn BufferHost,
) -> Result<Value, Error> {
    Ok(match value {
        PluginValue::Unit => Value::Unit,
        PluginValue::Bool(v) => Value::Bool(v),
        PluginValue::Int(v) => Value::Int(v),
        PluginValue::Int8(v) => Value::Int8(v),
        PluginValue::Int16(v) => Value::Int16(v),
        PluginValue::Int64(v) => Value::Int64(v),
        PluginValue::Uint8(v) => Value::UInt8(v),
        PluginValue::Uint16(v) => Value::UInt16(v),
        PluginValue::Uint32(v) => Value::UInt32(v),
        PluginValue::Uint64(v) => Value::UInt64(v),
        PluginValue::Float(v) => Value::Float(v),
        PluginValue::Float32(v) => Value::Float32(v),
        PluginValue::String(v) => heap.try_allocate(Data::String(v))?,
        // a result's buffer is the caller's, whichever case carries it
        PluginValue::Bytes(buffer) | PluginValue::OwnedBytes(buffer) => {
            heap.try_allocate(Data::Bytes(buffers.take(buffer)?.into()))?
        }
    })
}

fn refused() -> Error {
    Error::Plugin(format!(
        "a value outside the value ABI `{VALUE_ABI_NAME}@{VALUE_ABI_VERSION}` cannot cross"
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signatures_name_only_the_table_types() {
        assert!(check_signature("p", "f", "Int -> Int -> Int", false).is_ok());
        assert!(check_signature("p", "f", "String ->{} String", false).is_ok());
        assert!(check_signature("p", "f", "(Bytes) -> UInt8", false).is_ok());
        assert!(check_signature("p", "f", "Int64 ->{Async} String", true).is_ok());
        assert!(check_signature("p", "f", "Int64 ->{IO, Async} String", true).is_ok());
        assert!(check_signature("p", "f", "Int64 ->{Async} String", false).is_err());
        let refused = check_signature("p", "f", "List Int -> Int", false).expect_err("a list");
        assert!(refused.to_string().contains("`List`"), "{refused}");
        let record = "{ offset : Int; scale : Int64 } -> Bytes ->{} Bytes";
        assert!(check_signature("p", "f", record, false).is_ok());
        let nested =
            check_signature("p", "f", "{ name : String } -> Int", false).expect_err("text");
        assert!(nested.to_string().contains("`name : String`"), "{nested}");
        let result = check_signature("p", "f", "Int -> { a : Int }", false).expect_err("a result");
        assert!(result.to_string().contains("record result"), "{result}");
    }

    #[test]
    fn a_signature_of_any_text_is_split_or_refused_without_a_panic() {
        assert_eq!(
            arrow_parts("{ größe : Int } -> Int"),
            ["{ größe : Int } ", " Int"]
        );
        assert!(check_signature("p", "f", "{ größe : Int } ->{} Int", false).is_ok());
        assert!(check_signature("p", "f", "Größe -> Int", false).is_err());
    }
}
