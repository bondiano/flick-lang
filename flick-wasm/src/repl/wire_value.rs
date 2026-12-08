//! Manual `WireValue` JSON parsing and pretty-printing for browser REPL output.

use flick_core::repl::{PrintOptions, PrintableValue, format_value_with_type};
use serde_json::Value;
use wasm_bindgen::prelude::*;

fn take_json_string(
    map: &mut serde_json::Map<String, Value>,
    field: &str,
) -> Result<String, String> {
    match map.remove(field) {
        Some(Value::String(s)) => Ok(s),
        Some(_) => Err(format!("invalid field `{field}`: expected string")),
        None => Err(format!("missing field `{field}`")),
    }
}

fn take_json_array(
    map: &mut serde_json::Map<String, Value>,
    field: &str,
) -> Result<Vec<Value>, String> {
    match map.remove(field) {
        Some(Value::Array(items)) => Ok(items),
        Some(_) => Err(format!("invalid field `{field}`: expected array")),
        None => Err(format!("missing field `{field}`")),
    }
}

fn take_truncated(map: &mut serde_json::Map<String, Value>) -> Result<usize, String> {
    match map.remove("truncated") {
        None => Ok(0),
        Some(v) => {
            let n = v
                .as_u64()
                .ok_or_else(|| "invalid field `truncated`: expected integer".to_owned())?;
            usize::try_from(n).map_err(|_| "invalid field `truncated`: integer overflow".to_owned())
        }
    }
}

fn parse_value_array(
    map: &mut serde_json::Map<String, Value>,
    field: &str,
) -> Result<Vec<PrintableValue>, String> {
    take_json_array(map, field)?
        .into_iter()
        .map(parse_printable_value)
        .collect()
}

fn parse_record_fields(
    map: &mut serde_json::Map<String, Value>,
) -> Result<Vec<(String, PrintableValue)>, String> {
    let raw_fields = take_json_array(map, "fields")?;
    let mut fields = Vec::with_capacity(raw_fields.len());
    for entry in raw_fields {
        let Value::Array(mut pair) = entry else {
            return Err("invalid record field entry: expected [name, value]".to_owned());
        };
        if pair.len() != 2 {
            return Err("invalid record field entry: expected 2 elements".to_owned());
        }
        let val = parse_printable_value(pair.pop().expect("len == 2"))?;
        let Value::String(name) = pair.pop().expect("len == 2") else {
            return Err("invalid record field name: expected string".to_owned());
        };
        fields.push((name, val));
    }
    Ok(fields)
}

pub(super) fn parse_printable_value(value: Value) -> Result<PrintableValue, String> {
    let Value::Object(mut map) = value else {
        return Err("expected JSON object".to_owned());
    };
    let kind = map
        .get("kind")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing or non-string field `kind`".to_owned())?
        .to_owned();
    match kind.as_str() {
        "unit" => Ok(PrintableValue::Unit),
        "bool" => match map.remove("value") {
            Some(Value::Bool(b)) => Ok(PrintableValue::Bool(b)),
            Some(_) => Err("invalid field `value`: expected boolean".to_owned()),
            None => Err("missing field `value`".to_owned()),
        },
        "number" => Ok(PrintableValue::Number(take_json_string(&mut map, "text")?)),
        "string" => Ok(PrintableValue::String(take_json_string(&mut map, "value")?)),
        "list" => Ok(PrintableValue::List {
            truncated: take_truncated(&mut map)?,
            items: parse_value_array(&mut map, "items")?,
        }),
        "tuple" => Ok(PrintableValue::Tuple(parse_value_array(&mut map, "items")?)),
        "record" => Ok(PrintableValue::Record {
            truncated: take_truncated(&mut map)?,
            fields: parse_record_fields(&mut map)?,
        }),
        "constructor" => Ok(PrintableValue::Constructor {
            name: take_json_string(&mut map, "name")?,
            fields: parse_value_array(&mut map, "fields")?,
        }),
        "function" => Ok(PrintableValue::Function),
        "task" => Ok(PrintableValue::Task),
        "ref" => {
            let inner = map
                .remove("inner")
                .ok_or_else(|| "missing field `inner`".to_owned())?;
            Ok(PrintableValue::Ref(Box::new(parse_printable_value(inner)?)))
        }
        "opaque" => Ok(PrintableValue::Opaque(take_json_string(
            &mut map,
            "type_name",
        )?)),
        "shown" => Ok(PrintableValue::Shown(take_json_string(&mut map, "text")?)),
        "cycle" => Ok(PrintableValue::Cycle),
        "ellipsis" => Ok(PrintableValue::Ellipsis),
        other => Err(format!("unknown WireValue kind `{other}`")),
    }
}

pub(super) fn format_repl_value_inner(
    wire_value_json: &str,
    display_type: Option<&str>,
    width: Option<u32>,
) -> Result<String, String> {
    let raw: Value = serde_json::from_str(wire_value_json)
        .map_err(|err| format!("invalid WireValue JSON: {err}"))?;
    let printable =
        parse_printable_value(raw).map_err(|err| format!("invalid WireValue JSON: {err}"))?;
    let mut options = PrintOptions::plain();
    if let Some(cols) = width {
        options = options.with_width(cols as usize);
    }
    Ok(format_value_with_type(&printable, display_type, &options))
}

/// Formats a protocol `WireValue` JSON tree (produced by either `flick-vm-wasm`
/// or the browser `rt` JS worker) using `flick-core`'s exact `flick-pretty`
/// `value : Type` printer so both engines produce byte-identical output.
#[wasm_bindgen]
#[allow(clippy::needless_pass_by_value)]
pub fn format_repl_value(
    wire_value_json: &str,
    display_type: Option<String>,
    width: Option<u32>,
) -> Result<String, JsValue> {
    format_repl_value_inner(wire_value_json, display_type.as_deref(), width)
        .map_err(|err| JsValue::from_str(&err))
}
