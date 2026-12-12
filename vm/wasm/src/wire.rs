//! Protocol `WireValue` JSON serialization, `TypeDescriptor` opaque masking,
//! and base64 CBOR `memory::Program` decoding for [`super::repl::ReplVmSession`].

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD as BASE64;
use flick_core::ir::memory::{Name, Program};
use flick_core::repl::{PrintLimits, PrintableValue};
use serde::Deserialize;
use serde_json::{Value, json};

/// JSON representation of a memory-IR global [`Name`].
#[derive(Debug, Clone, Deserialize)]
pub struct NameJson {
    pub module: String,
    pub name: String,
}

impl NameJson {
    pub fn into_name(self) -> Name {
        Name::new(&self.module, &self.name)
    }
}

/// JSON representation of [`PrintLimits`].
#[derive(Debug, Clone, Deserialize)]
#[allow(clippy::struct_field_names)]
pub struct PrintLimitsJson {
    #[serde(default = "default_max_depth")]
    pub max_depth: usize,
    #[serde(default = "default_max_list_items")]
    pub max_list_items: usize,
    #[serde(default = "default_max_record_fields")]
    pub max_record_fields: usize,
}

const fn default_max_depth() -> usize {
    16
}
const fn default_max_list_items() -> usize {
    100
}
const fn default_max_record_fields() -> usize {
    64
}

impl From<PrintLimitsJson> for PrintLimits {
    fn from(raw: PrintLimitsJson) -> Self {
        Self {
            max_depth: raw.max_depth,
            max_list_items: raw.max_list_items,
            max_record_fields: raw.max_record_fields,
        }
    }
}

/// Subset of `TypeDescriptor` / `ValueShape` (matching `runtime/src/rt/repl_value.ts`)
/// used to apply opaque-type hiding on VM-extracted [`PrintableValue`] trees so
/// VM and JS workers produce identical `WireValue` output.
#[derive(Debug, Clone, Deserialize)]
pub struct TypeDescriptorJson {
    #[serde(default)]
    pub opaque_name: Option<String>,
    #[serde(default)]
    pub shape: Option<ValueShapeJson>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ValueShapeJson {
    Int64,
    Uint64,
    Bigint,
    Float,
    List {
        elem: Box<ValueShapeJson>,
    },
    Tuple {
        items: Vec<ValueShapeJson>,
    },
    Record {
        fields: Vec<(String, ValueShapeJson)>,
    },
    Ref {
        inner: Box<ValueShapeJson>,
    },
    Opaque {
        name: String,
    },
    Function,
    Task,
    Dynamic,
}

/// Decodes a base64-encoded CBOR `flick_core::ir::memory::Program` emitted by
/// `flick-wasm`'s `ReplSession::submit`.
pub fn decode_memory_program_b64(cbor_b64: &str) -> Result<Program, String> {
    let bytes = BASE64
        .decode(cbor_b64)
        .map_err(|err| format!("invalid base64 memory IR: {err}"))?;
    let mut rest = bytes.as_slice();
    ciborium::from_reader(&mut rest).map_err(|err| format!("invalid CBOR memory IR: {err}"))
}

/// Applies opaque-type masking from `descriptor` onto `value`, preserving
/// explicit `Show` output (`PrintableValue::Shown`) unconditionally.
pub fn apply_type_descriptor(
    value: PrintableValue,
    descriptor: Option<&TypeDescriptorJson>,
) -> PrintableValue {
    let Some(desc) = descriptor else {
        return value;
    };
    if matches!(value, PrintableValue::Shown(_)) {
        return value;
    }
    if let Some(opaque) = desc.opaque_name.as_deref() {
        return PrintableValue::Opaque(opaque.to_owned());
    }
    match desc.shape.as_ref() {
        Some(shape) => apply_shape(value, shape),
        None => value,
    }
}

fn apply_shape(value: PrintableValue, shape: &ValueShapeJson) -> PrintableValue {
    if matches!(
        value,
        PrintableValue::Shown(_) | PrintableValue::Cycle | PrintableValue::Ellipsis
    ) {
        return value;
    }
    match shape {
        ValueShapeJson::Opaque { name } => PrintableValue::Opaque(name.clone()),
        ValueShapeJson::List { elem } => match value {
            PrintableValue::List { items, truncated } => PrintableValue::List {
                items: items.into_iter().map(|it| apply_shape(it, elem)).collect(),
                truncated,
            },
            other => other,
        },
        ValueShapeJson::Tuple { items: shapes } => match value {
            PrintableValue::Tuple(vals) => PrintableValue::Tuple(
                vals.into_iter()
                    .enumerate()
                    .map(|(i, v)| match shapes.get(i) {
                        Some(s) => apply_shape(v, s),
                        None => v,
                    })
                    .collect(),
            ),
            other => other,
        },
        ValueShapeJson::Record {
            fields: field_shapes,
        } => match value {
            PrintableValue::Record { fields, truncated } => PrintableValue::Record {
                fields: fields
                    .into_iter()
                    .map(|(k, v)| {
                        let mapped = match field_shapes.iter().find(|(fk, _)| fk == &k) {
                            Some((_, s)) => apply_shape(v, s),
                            None => v,
                        };
                        (k, mapped)
                    })
                    .collect(),
                truncated,
            },
            other => other,
        },
        ValueShapeJson::Ref { inner } => match value {
            PrintableValue::Ref(boxed) => PrintableValue::Ref(Box::new(apply_shape(*boxed, inner))),
            other => other,
        },
        ValueShapeJson::Int64
        | ValueShapeJson::Uint64
        | ValueShapeJson::Bigint
        | ValueShapeJson::Float
        | ValueShapeJson::Function
        | ValueShapeJson::Task
        | ValueShapeJson::Dynamic => value,
    }
}

/// Encodes a [`PrintableValue`] into the protocol `WireValue` JSON schema
/// shared with `runtime/src/rt/repl_value.ts` and `flick-wasm::format_repl_value`.
pub fn encode_wire_value(value: &PrintableValue) -> Value {
    match value {
        PrintableValue::Unit => json!({ "kind": "unit" }),
        PrintableValue::Bool(b) => json!({ "kind": "bool", "value": b }),
        PrintableValue::Number(text) => json!({ "kind": "number", "text": text }),
        PrintableValue::String(s) => json!({ "kind": "string", "value": s }),
        PrintableValue::List { items, truncated } => json!({
            "kind": "list",
            "items": items.iter().map(encode_wire_value).collect::<Vec<_>>(),
            "truncated": truncated,
        }),
        PrintableValue::Tuple(items) => json!({
            "kind": "tuple",
            "items": items.iter().map(encode_wire_value).collect::<Vec<_>>(),
        }),
        PrintableValue::Record { fields, truncated } => json!({
            "kind": "record",
            "fields": fields
                .iter()
                .map(|(k, v)| json!([k, encode_wire_value(v)]))
                .collect::<Vec<_>>(),
            "truncated": truncated,
        }),
        PrintableValue::Constructor { name, fields } => json!({
            "kind": "constructor",
            "name": name,
            "fields": fields.iter().map(encode_wire_value).collect::<Vec<_>>(),
        }),
        PrintableValue::Function => json!({ "kind": "function" }),
        PrintableValue::Task => json!({ "kind": "task" }),
        PrintableValue::Ref(inner) => json!({
            "kind": "ref",
            "inner": encode_wire_value(inner),
        }),
        PrintableValue::Opaque(type_name) => json!({
            "kind": "opaque",
            "type_name": type_name,
        }),
        PrintableValue::Shown(text) => json!({
            "kind": "shown",
            "text": text,
        }),
        PrintableValue::Cycle => json!({ "kind": "cycle" }),
        PrintableValue::Ellipsis => json!({ "kind": "ellipsis" }),
    }
}
