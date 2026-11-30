//! Versioned value-ABI table published by `flick/lua` (`flick.lua-ffi@0.1.0`)
//! and backend-declared Lua foreign adapter words.

use flick_backend::{
    Abi, AbiConversion, AbiDirection, AdapterArg, AdapterArgKind, AdapterWord, ValueAbi,
    ValueAbiEntry, ValueAbiRefusal,
};

pub(crate) const ABI_NAME: &str = "flick.lua-ffi";
pub(crate) const ABI_VERSION: &str = "0.1.0";

const LUA_ENTRIES: &[(&str, &str, &str, AbiConversion, AbiDirection, &str)] = &[
    (
        "unit",
        "Unit",
        "nil / discarded",
        AbiConversion::None,
        AbiDirection::Both,
        "No Lua parameter with `arity 0`; a foreign `Unit` result discards host return values and yields Flick `()` (held as `true`, never `nil`)",
    ),
    (
        "bool",
        "Bool",
        "boolean",
        AbiConversion::None,
        AbiDirection::Both,
        "Lua `boolean` (`true` or `false`); never truthiness-coerced across FFI",
    ),
    (
        "int",
        "Int",
        "number",
        AbiConversion::None,
        AbiDirection::Both,
        "Lua IEEE 754 binary64 `number` wrapped to signed 32-bit integer (`Int32`) on ingress",
    ),
    (
        "int8",
        "Int8",
        "number",
        AbiConversion::None,
        AbiDirection::Both,
        "Lua `number` wrapped to signed 8-bit integer on ingress",
    ),
    (
        "int16",
        "Int16",
        "number",
        AbiConversion::None,
        AbiDirection::Both,
        "Lua `number` wrapped to signed 16-bit integer on ingress",
    ),
    (
        "uint8",
        "UInt8 (Byte)",
        "number",
        AbiConversion::None,
        AbiDirection::Both,
        "Lua `number` masked to unsigned 8-bit integer on ingress",
    ),
    (
        "uint16",
        "UInt16",
        "number",
        AbiConversion::None,
        AbiDirection::Both,
        "Lua `number` masked to unsigned 16-bit integer on ingress",
    ),
    (
        "uint32",
        "UInt32",
        "number",
        AbiConversion::None,
        AbiDirection::Both,
        "Lua `number` masked to unsigned 32-bit integer on ingress",
    ),
    (
        "float",
        "Float",
        "number",
        AbiConversion::None,
        AbiDirection::Both,
        "Lua IEEE 754 binary64 `number`",
    ),
    (
        "float32",
        "Float32",
        "number",
        AbiConversion::None,
        AbiDirection::Both,
        "Lua `number` rounded to IEEE 754 binary32 on ingress",
    ),
    (
        "string",
        "String",
        "string",
        AbiConversion::Copy,
        AbiDirection::Both,
        "Lua byte `string`; host UTF-8 is normalized to WTF-8 (`U+FFFD` for ill-formed bytes) on ingress",
    ),
    (
        "bytes",
        "Bytes",
        "string",
        AbiConversion::None,
        AbiDirection::Both,
        "Immutable Lua raw byte `string` preserving embedded NUL bytes",
    ),
    (
        "never",
        "Never",
        "never",
        AbiConversion::None,
        AbiDirection::Both,
        "Uninhabited bottom type",
    ),
    (
        "option",
        "Option a",
        "nil | T (boundary) or nil-safe tagged table",
        AbiConversion::Copy,
        AbiDirection::Both,
        "Nil-safe tagged variant internally (`None`, `Some None`, `Some false`, `Some ()` never collide); `nullable` maps host `nil` to `None` while preserving `false`, and `optional i` passes `None` as `nil`",
    ),
    (
        "result",
        "Result e a",
        "(V…, E) or (boolean, V | E) or tagged table",
        AbiConversion::Copy,
        AbiDirection::Both,
        "Nil-safe tagged variant internally; `returns nil_err` maps `(val…, err)` (e.g. `love.filesystem.read`) and `returns ok_err` maps `(ok, val_or_err)` into `Result e a`",
    ),
    (
        "tuple",
        "(a, b, …)",
        "multiple return values (r1, r2, …) or dense table",
        AbiConversion::Copy,
        AbiDirection::Both,
        "Multi-return capture via `select('#', ...)` preserving arity, trailing `nil`, and `false` without table holes; dense 1-based table copy when passed or nested",
    ),
    (
        "list",
        "List a",
        "{ T, … }",
        AbiConversion::Copy,
        AbiDirection::Both,
        "Freshly copied 1-based Lua sequence table; host mutations never alias Flick `List`; `variadic` spreads elements as trailing Lua arguments",
    ),
    (
        "func_ref",
        "FuncRef (a -> b)",
        "function(a, …) -> b",
        AbiConversion::None,
        AbiDirection::Both,
        "Capture-free Flick function adapted to host arity with identity preserved across repeated crossings",
    ),
    (
        "function",
        "a -> b",
        "function(a, …) -> b",
        AbiConversion::None,
        AbiDirection::Both,
        "Pure Flick closure or partial application adapted to host arity, preserving staged evaluation, captures, and weak-cached callback identity",
    ),
];

const LUA_UNSUPPORTED: &[(&str, &str)] = &[
    (
        "record",
        "structural records have no stable Lua table layout; use an opaque nominal handle or an explicit codec/adapter",
    ),
    (
        "adt",
        "user-defined ADTs have no stable Lua representation and private variant tags are not a foreign or save format; use an opaque nominal handle or an explicit codec/adapter",
    ),
    (
        "bigint",
        "Lua `number` is IEEE 754 binary64 and cannot represent arbitrary-precision `BigInt`; convert explicitly across FFI",
    ),
    (
        "int64",
        "portable Lua 5.1 `number` loses precision above 2^53; convert `Int64` explicitly or use a host adapter",
    ),
    (
        "uint64",
        "portable Lua 5.1 `number` loses precision above 2^53; convert `UInt64` explicitly or use a host adapter",
    ),
    (
        "js_value",
        "`JsValue` is specific to `flick/js` and not supported by `flick/lua`",
    ),
    (
        "unknown",
        "`Unknown` has no direct Lua representation; use an explicit codec or opaque handle",
    ),
];

/// Returns the backend's refusal reason for an unsupported value-ABI key.
pub(crate) fn unsupported_reason(key: &str) -> &'static str {
    LUA_UNSUPPORTED
        .iter()
        .find_map(|&(k, reason)| (k == key).then_some(reason))
        .unwrap_or(FALLBACK_REASON)
}

pub(crate) const FALLBACK_REASON: &str = "type is outside the `flick.lua-ffi` value ABI; use an opaque nominal handle or an explicit codec/adapter";

/// Publishes the `flick.lua-ffi@0.1.0` value-ABI table for `Descriptor.value_abi`.
pub(crate) fn table() -> ValueAbi {
    ValueAbi {
        abi: Abi {
            name: ABI_NAME.into(),
            version: ABI_VERSION.into(),
        },
        opaque_type: "any".into(),
        catch_error_type: "any".into(),
        catch_lang_item: Some("string".into()),
        entries: LUA_ENTRIES
            .iter()
            .map(
                |&(key, flick_type, host_type, conversion, direction, notes)| ValueAbiEntry {
                    key: key.into(),
                    flick_type: flick_type.into(),
                    host_type: host_type.into(),
                    conversion,
                    direction,
                    notes: notes.into(),
                },
            )
            .collect(),
        unsupported: LUA_UNSUPPORTED
            .iter()
            .map(|&(key, reason)| ValueAbiRefusal {
                key: key.into(),
                reason: reason.into(),
            })
            .collect(),
        fallback_reason: FALLBACK_REASON.into(),
        admits_copied_data: false,
    }
}

/// Lua-specific foreign metadata adapter words declared in `Descriptor.foreign_adapters`.
pub(crate) fn adapters() -> Vec<AdapterWord> {
    vec![
        AdapterWord {
            name: "this".into(),
            args: vec![],
            repeatable: false,
            doc: "First parameter is the receiver of a Lua colon method call (`recv:method(args…)`), evaluated once and passed as `self`.".into(),
        },
        AdapterWord {
            name: "variadic".into(),
            args: vec![],
            repeatable: false,
            doc: "Last parameter is `List a`, unpacked as trailing Lua call arguments while preserving leading `optional` `nil` holes.".into(),
        },
        AdapterWord {
            name: "returns".into(),
            args: vec![AdapterArg {
                name: "convention".into(),
                kind: AdapterArgKind::Keyword(vec![
                    "multi".into(),
                    "nil_err".into(),
                    "ok_err".into(),
                ]),
            }],
            repeatable: false,
            doc: "Multi-return FFI result convention: `multi` (fixed tuple via `select('#', ...)`), `nil_err` (`(val…, err)` like `love.filesystem.read`), or `ok_err` (`(ok, val_or_err)` like `pcall`).".into(),
        },
    ]
}
