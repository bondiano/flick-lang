//! Official `flick/vm` versioned C value-ABI specification (`flick.c-ffi@0.1.0`).

use super::{
    AbiConversion, AbiDirection, ValueAbiEntrySpec, ValueAbiId, ValueAbiRefusalSpec, ValueAbiSpec,
};

const VM_ENTRIES: &[(&str, &str, &str, AbiConversion, AbiDirection, &str)] = &[
    (
        "unit",
        "Unit",
        "void",
        AbiConversion::None,
        AbiDirection::Both,
        "No C parameter when `arity 0` (or sole `Unit` parameter of a `FuncRef`), and `void` return",
    ),
    (
        "bool",
        "Bool",
        "bool (_Bool)",
        AbiConversion::None,
        AbiDirection::Both,
        "C99 `_Bool` (`0` or `1`)",
    ),
    (
        "int8",
        "Int8",
        "int8_t",
        AbiConversion::None,
        AbiDirection::Both,
        "Signed 8-bit integer (`int8_t`)",
    ),
    (
        "int16",
        "Int16",
        "int16_t",
        AbiConversion::None,
        AbiDirection::Both,
        "Signed 16-bit integer (`int16_t`)",
    ),
    (
        "int",
        "Int",
        "int32_t",
        AbiConversion::None,
        AbiDirection::Both,
        "Signed 32-bit integer (`int32_t`)",
    ),
    (
        "int64",
        "Int64",
        "int64_t",
        AbiConversion::None,
        AbiDirection::Both,
        "Signed 64-bit integer (`int64_t`)",
    ),
    (
        "uint8",
        "UInt8 (Byte)",
        "uint8_t",
        AbiConversion::None,
        AbiDirection::Both,
        "Unsigned 8-bit integer (`uint8_t`)",
    ),
    (
        "uint16",
        "UInt16",
        "uint16_t",
        AbiConversion::None,
        AbiDirection::Both,
        "Unsigned 16-bit integer (`uint16_t`)",
    ),
    (
        "uint32",
        "UInt32",
        "uint32_t",
        AbiConversion::None,
        AbiDirection::Both,
        "Unsigned 32-bit integer (`uint32_t`)",
    ),
    (
        "uint64",
        "UInt64",
        "uint64_t",
        AbiConversion::None,
        AbiDirection::Both,
        "Unsigned 64-bit integer (`uint64_t`)",
    ),
    (
        "float32",
        "Float32",
        "float",
        AbiConversion::None,
        AbiDirection::Both,
        "IEEE 754 binary32 (`float`)",
    ),
    (
        "float",
        "Float",
        "double",
        AbiConversion::None,
        AbiDirection::Both,
        "IEEE 754 binary64 (`double`)",
    ),
    (
        "string",
        "String",
        "const char *",
        AbiConversion::Copy,
        AbiDirection::Both,
        "NUL-terminated UTF-8 C string copied across the call (`optional i` / `nullable` maps `None` to `NULL`)",
    ),
    (
        "bytes",
        "Bytes",
        "const uint8_t *",
        AbiConversion::View,
        AbiDirection::In,
        "Borrowed read-only byte pointer valid for the duration of the call (`optional i` passes `NULL` for `None`)",
    ),
    (
        "func_ref",
        "FuncRef (a -> b)",
        "R (*)(…)",
        AbiConversion::None,
        AbiDirection::In,
        "C function pointer backed by a `libffi` trampoline bound to the owning VM OS thread",
    ),
];

const VM_UNSUPPORTED: &[(&str, &str)] = &[
    (
        "function",
        "closures carry a VM heap environment and cannot cross as plain C function pointers; use `FuncRef (a -> b)` for a capture-free C callback",
    ),
    (
        "bigint",
        "arbitrary-precision `BigInt` has no fixed-width C integer layout; pass `Int64`, `UInt64`, or digits as `String`",
    ),
    (
        "list",
        "Flick `List` has no flat C array layout; pass `Bytes` or an opaque C handle",
    ),
    (
        "tuple",
        "tuples have no guaranteed C layout; declare a `@c \"struct\"` single-constructor product type",
    ),
    (
        "record",
        "structural records reorder fields alphabetically and have no C struct layout; declare a `@c \"struct\"` single-constructor product type or an opaque handle",
    ),
    (
        "adt",
        "tagged ADTs have no C layout; declare a `@c \"struct\"` single-constructor product type or an opaque nominal handle",
    ),
    (
        "option",
        "C has no tagged `Option` layout; add `optional i` (for parameters) or `nullable` (for results) on a pointer, `String`, `Bytes`, or opaque handle type",
    ),
    (
        "result",
        "C has no tagged `Result` layout; return an error code or nullable pointer and convert in Flick",
    ),
    (
        "eff",
        "`Eff` values belong to the Flick runtime and cannot cross a C boundary",
    ),
    (
        "js_value",
        "`JsValue` is specific to `flick/js` and is not supported by native C bindings",
    ),
    (
        "unknown",
        "untyped `Unknown` values belong to the VM heap and cannot cross a C boundary",
    ),
    ("never", "direct C bindings do not map uninhabited `Never`"),
];

impl ValueAbiSpec {
    /// The official `flick/vm` native C value-ABI table (`flick.c-ffi@0.1.0`).
    pub fn vm() -> Self {
        Self {
            abi: ValueAbiId {
                name: "flick.c-ffi".to_owned(),
                version: "0.1.0".to_owned(),
            },
            opaque_type: "void *".to_owned(),
            catch_error_type: "const char *".to_owned(),
            catch_lang_item: Some("string".to_owned()),
            entries: VM_ENTRIES
                .iter()
                .map(
                    |&(key, flick_type, host_type, conversion, direction, notes)| {
                        ValueAbiEntrySpec {
                            key: key.to_owned(),
                            flick_type: flick_type.to_owned(),
                            host_type: host_type.to_owned(),
                            conversion,
                            direction,
                            notes: notes.to_owned(),
                        }
                    },
                )
                .collect(),
            unsupported: VM_UNSUPPORTED
                .iter()
                .map(|&(key, reason)| ValueAbiRefusalSpec {
                    key: key.to_owned(),
                    reason: reason.to_owned(),
                })
                .collect(),
            fallback_reason:
                "type is outside the `flick.c-ffi` value ABI table; use an opaque nominal handle or `@c \"struct\"`"
                    .to_owned(),
            admits_copied_data: false,
        }
    }
}
