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
        "records have no stable layout; pass scalar fields",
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

/// Whether a signature names only the table's types, a check made when a
/// plugin loads, before a program links to it.
pub(super) fn check_signature(
    plugin: &str,
    name: &str,
    signature: &str,
) -> Result<(), PluginError> {
    let words = signature
        .split(|c: char| c.is_whitespace() || "->{}()".contains(c))
        .filter(|word| !word.is_empty());
    for word in words {
        if !ENTRIES.iter().any(|&(_, flick_type, _)| flick_type == word) {
            return Err(PluginError::Unbound {
                plugin: plugin.to_owned(),
                binding: name.to_owned(),
                reason: format!(
                    "declares `{signature}`, and `{word}` is not in the value ABI \
                     `{VALUE_ABI_NAME}@{VALUE_ABI_VERSION}`"
                ),
            });
        }
    }
    Ok(())
}

/// Copies an argument out of the heap, its bytes into a buffer of
/// `buffers` moved to the call; the caller keeps it.
pub(crate) fn to_plugin(
    heap: &Heap,
    value: &Value,
    buffers: &dyn BufferHost,
) -> Result<PluginValue, Error> {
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
        Value::Object(_) => match heap.string_lossy(value) {
            Ok(text) => PluginValue::String(text),
            Err(_) => {
                PluginValue::OwnedBytes(buffers.adopt(heap.bytes(value).map_err(|_| refused())?)?)
            }
        },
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
            heap.try_allocate(Data::Bytes(buffers.take(buffer)?))?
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
        assert!(check_signature("p", "f", "Int -> Int -> Int").is_ok());
        assert!(check_signature("p", "f", "String ->{} String").is_ok());
        assert!(check_signature("p", "f", "(Bytes) -> UInt8").is_ok());
        let refused = check_signature("p", "f", "List Int -> Int").expect_err("a list");
        assert!(refused.to_string().contains("`List`"), "{refused}");
    }
}
