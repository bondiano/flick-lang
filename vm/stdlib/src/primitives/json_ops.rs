//! Counted `Json`, `Formatter`, `Inspectable`, and `Version` primitives.

use flick_core::ir::Lit;
use flick_core::ir::memory::JsonIntrinsic;
use flick_core::opt::{js_number, json_string};

use super::json_patch_ops;
use super::json_pointer_ops::{
    escape_token_op, format_uri_fragment_op, indent_json, parse_uri_fragment_op, unescape_token_op,
};
use super::utf16_record::{
    UTF16_RECORD_TAG, alloc_utf16_record, drop_utf16_pairs, put_js_key_utf16, write_json_key,
};
use super::{Data, Error, Fuel, Heap, Value, charge, show_utf16_string};

pub(super) fn run(
    heap: &mut Heap,
    op: JsonIntrinsic,
    args: &[Value],
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    charge(fuel, 1)?;
    match op {
        JsonIntrinsic::Parse => parse_json(heap, &args[0], fuel),
        JsonIntrinsic::Stringify => {
            let text = stringify_value(heap, &args[0], fuel)?;
            heap.literal(&Lit::String(text))
        }
        JsonIntrinsic::FormatJson => format_json_op(heap, &args[0], &args[1], fuel),
        JsonIntrinsic::InspectToString => inspect_to_string(heap, &args[0], &args[1], fuel),
        JsonIntrinsic::EscapeToken => escape_token_op(heap, &args[0], fuel),
        JsonIntrinsic::UnescapeToken => unescape_token_op(heap, &args[0], fuel),
        JsonIntrinsic::ParseUriFragment => parse_uri_fragment_op(heap, &args[0], fuel),
        JsonIntrinsic::FormatUriFragment => format_uri_fragment_op(heap, &args[0], fuel),
        JsonIntrinsic::PatchGet => json_patch_ops::patch_get(heap, &args[0], &args[1], fuel),
        JsonIntrinsic::PatchApply => json_patch_ops::patch_apply(heap, &args[0], &args[1], fuel),
        JsonIntrinsic::VersionCurrent => heap.literal(&Lit::String("4.1.2".into())),
    }
}

fn format_json_op(
    heap: &mut Heap,
    indent_val: &Value,
    data: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    let Value::Int(indent) = *indent_val else {
        return Err(Error::ExpectedInt);
    };
    let compact = stringify_value(heap, data, fuel)?;
    let out = if indent <= 0 {
        compact
    } else {
        indent_json(&compact, usize::try_from(indent).unwrap_or(0))
    };
    heap.literal(&Lit::String(out))
}

fn inspect_to_string(
    heap: &mut Heap,
    indent_val: &Value,
    data: &Value,
    fuel: Fuel<'_>,
) -> Result<Value, Error> {
    if let Value::Object(tok) = data
        && matches!(
            heap.object(tok.id())?.data,
            Data::String(_) | Data::Utf16(_)
        )
    {
        return heap.dup(data);
    }
    format_json_op(heap, indent_val, data, fuel)
}

pub(super) fn stringify_value(heap: &Heap, value: &Value, fuel: Fuel<'_>) -> Result<String, Error> {
    let mut out = String::new();
    write_json(heap, value, &mut out, fuel)?;
    Ok(out)
}

fn write_json(heap: &Heap, value: &Value, out: &mut String, fuel: Fuel<'_>) -> Result<(), Error> {
    charge(fuel, 1)?;
    match value {
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Int(i) => out.push_str(&i.to_string()),
        Value::Float(f) => {
            if f.is_nan() || f.is_infinite() {
                out.push_str("null");
            } else if *f == 0.0 {
                out.push('0');
            } else {
                out.push_str(&js_number(*f));
            }
        }
        Value::Object(tok) => match &heap.object(tok.id())?.data {
            Data::String(s) => {
                charge(fuel, s.len())?;
                out.push_str(&json_string(s));
            }
            Data::Utf16(units) => {
                charge(fuel, units.len())?;
                out.push_str(&show_utf16_string(units));
            }
            Data::Tagged { tag, fields, .. } if tag == "$list" => {
                write_json_list(heap, fields, out, fuel)?;
            }
            Data::Tagged { tag, fields, .. }
                if tag == UTF16_RECORD_TAG && fields.len().is_multiple_of(2) =>
            {
                out.push('{');
                for (i, [key, val]) in fields.as_chunks::<2>().0.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_json_key(heap, key, out, fuel)?;
                    out.push(':');
                    write_json(heap, val, out, fuel)?;
                }
                out.push('}');
            }
            Data::ListSlice { .. } => {
                let (backing, offset, len) = heap.list_view(value)?;
                let Data::Tagged { fields, .. } = &heap.object(backing)?.data else {
                    return Err(Error::PatternKind("list"));
                };
                write_json_list(heap, &fields[offset..offset + len], out, fuel)?;
            }
            Data::Record(fields) => {
                out.push('{');
                for (i, (k, v)) in fields.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    charge(fuel, k.len())?;
                    out.push_str(&json_string(k));
                    out.push(':');
                    write_json(heap, v, out, fuel)?;
                }
                out.push('}');
            }
            _ => out.push_str("null"),
        },
        _ => out.push_str("null"),
    }
    Ok(())
}

fn write_json_list(
    heap: &Heap,
    elems: &[Value],
    out: &mut String,
    fuel: Fuel<'_>,
) -> Result<(), Error> {
    out.push('[');
    for (i, elem) in elems.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_json(heap, elem, out, fuel)?;
    }
    out.push(']');
    Ok(())
}

pub(super) fn schema_error_single(
    heap: &mut Heap,
    path: &str,
    message: &str,
) -> Result<Value, Error> {
    let msg_val = heap.literal(&Lit::String(message.to_owned()))?;
    let path_str = if path.is_empty() { "(root)" } else { path };
    let path_val = match heap.literal(&Lit::String(path_str.to_owned())) {
        Ok(v) => v,
        Err(err) => {
            heap.drop_value(msg_val)?;
            return Err(err);
        }
    };
    let issue = heap.record(vec![("message".into(), msg_val), ("path".into(), path_val)])?;
    let issues = heap.construct("$list", vec![issue])?;
    let err = heap.construct("Prelude.SchemaError.SchemaError", vec![issues])?;
    heap.construct("Prelude.Result.Err", vec![err])
}

fn parse_json(heap: &mut Heap, text_val: &Value, fuel: Fuel<'_>) -> Result<Value, Error> {
    let units = heap.utf16_units(text_val)?;
    charge(fuel, units.len())?;
    let mut parser = JsonParser {
        u: &units,
        i: 0,
        problem: None,
    };
    parser.space();
    if let Some(val) = parser.value(heap, fuel)? {
        parser.space();
        if parser.i < parser.u.len() {
            heap.drop_value(val)?;
            let at = parser.at();
            let msg = format!("not JSON: Unexpected non-whitespace character after JSON {at}");
            schema_error_single(heap, "", &msg)
        } else {
            heap.construct("Prelude.Result.Ok", vec![val])
        }
    } else {
        let msg = format!("not JSON: {}", parser.reason());
        schema_error_single(heap, "", &msg)
    }
}

struct JsonParser<'a> {
    u: &'a [u16],
    i: usize,
    problem: Option<String>,
}

impl JsonParser<'_> {
    fn at(&self) -> String {
        let before = &self.u[..self.i.min(self.u.len())];
        let line = before.iter().filter(|&&c| c == u16::from(b'\n')).count() + 1;
        let last_nl = before
            .iter()
            .rposition(|&c| c == u16::from(b'\n'))
            .map_or(0, |p| p + 1);
        let col = (before.len() - last_nl) + 1;
        let pos = before.len();
        format!("at position {pos} (line {line} column {col})")
    }

    fn expect(&mut self, what: &str) {
        self.problem = Some(format!("{what} in JSON {}", self.at()));
    }

    fn reason(&self) -> String {
        if let Some(prob) = &self.problem {
            return prob.clone();
        }
        if self.i >= self.u.len() {
            return "Unexpected end of JSON input".into();
        }
        for special in ["NaN", "Infinity", "undefined", "[object Object]"] {
            if self.u.len() == special.len()
                && self
                    .u
                    .iter()
                    .zip(special.bytes())
                    .all(|(&unit, b)| unit == u16::from(b))
            {
                return format!("\"{special}\" is not valid JSON");
            }
        }
        let pos = self.i;
        let slice_str = |a: usize, b: usize| String::from_utf16_lossy(&self.u[a..b]);
        let ctx = 10_usize;
        let source = if self.u.len() < 2 * ctx + 1 {
            format!("\"{}\"", slice_str(0, self.u.len()))
        } else if pos < ctx {
            format!("\"{}\"...", slice_str(0, pos + ctx))
        } else if pos < self.u.len() - ctx {
            format!("...\"{}\"...", slice_str(pos - ctx, pos + ctx))
        } else {
            format!("...\"{}\"", slice_str(pos - ctx, self.u.len()))
        };
        let tok = slice_str(pos, (pos + 1).min(self.u.len()));
        format!("Unexpected token '{tok}', {source} is not valid JSON")
    }

    fn space(&mut self) {
        while self.i < self.u.len() && matches!(self.u[self.i], 0x20 | 0x09 | 0x0A | 0x0D) {
            self.i += 1;
        }
    }

    fn next_byte(&self) -> u8 {
        self.u
            .get(self.i)
            .and_then(|&c| u8::try_from(c).ok())
            .filter(|&b| b < 0x80)
            .unwrap_or(0)
    }

    fn value(&mut self, heap: &mut Heap, fuel: Fuel<'_>) -> Result<Option<Value>, Error> {
        charge(fuel, 1)?;
        if self.i >= self.u.len() {
            return Ok(None);
        }
        match self.next_byte() {
            b'{' => self.object(heap, fuel),
            b'[' => self.array(heap, fuel),
            b'"' => match self.string_units(fuel)? {
                Some(units) => Ok(Some(heap.alloc_utf16(units))),
                None => Ok(None),
            },
            b't' => Ok(self.literal("true").then_some(Value::Bool(true))),
            b'f' => Ok(self.literal("false").then_some(Value::Bool(false))),
            b'n' => Ok(self.literal("null").then(|| heap.allocate(Data::JsonNull))),
            b'-' | b'0'..=b'9' => Ok(self.number().map(Value::Float)),
            _ => Ok(None),
        }
    }

    fn literal(&mut self, word: &str) -> bool {
        let bytes = word.as_bytes();
        for &want in &bytes[1..] {
            self.i += 1;
            if self.i >= self.u.len() {
                return false;
            }
            let c = self.next_byte();
            if c == want {
                continue;
            }
            if c == b'"' {
                self.expect("Unexpected string");
            } else if c == b'-' || c.is_ascii_digit() {
                self.expect("Unexpected number");
            }
            return false;
        }
        self.i += 1;
        true
    }

    fn number(&mut self) -> Option<f64> {
        let start = self.i;
        if self.next_byte() == b'-' {
            self.i += 1;
        }
        if self.next_byte() == b'0' {
            self.i += 1;
            if self.next_byte().is_ascii_digit() {
                self.expect("Unexpected number");
                return None;
            }
        } else if self.eat_digits() == 0 {
            self.expect("No number after minus sign");
            return None;
        }
        if self.next_byte() == b'.' {
            self.i += 1;
            if self.eat_digits() == 0 {
                self.expect("Unterminated fractional number");
                return None;
            }
        }
        if matches!(self.next_byte(), b'e' | b'E') {
            self.i += 1;
            if matches!(self.next_byte(), b'+' | b'-') {
                self.i += 1;
            }
            if self.eat_digits() == 0 {
                self.expect("Exponent part is missing a number");
                return None;
            }
        }
        let ascii: String = self.u[start..self.i]
            .iter()
            .map(|&c| char::from(u8::try_from(c).expect("number token is ASCII")))
            .collect();
        Some(ascii.parse::<f64>().unwrap_or(f64::NAN))
    }

    fn eat_digits(&mut self) -> usize {
        let start = self.i;
        while self.next_byte().is_ascii_digit() {
            self.i += 1;
        }
        self.i - start
    }

    fn string_units(&mut self, fuel: Fuel<'_>) -> Result<Option<Vec<u16>>, Error> {
        let out = self.quoted_units(fuel)?;
        if out.is_none() && self.problem.is_none() {
            self.expect("Unterminated string");
        }
        Ok(out)
    }

    fn quoted_units(&mut self, fuel: Fuel<'_>) -> Result<Option<Vec<u16>>, Error> {
        self.i += 1;
        let mut units = Vec::new();
        while self.i < self.u.len() {
            charge(fuel, 1)?;
            let unit = self.u[self.i];
            if unit == u16::from(b'"') {
                self.i += 1;
                return Ok(Some(units));
            }
            if unit < 0x20 {
                self.expect("Bad control character in string literal");
                return Ok(None);
            }
            if unit == u16::from(b'\\') {
                if self.i + 1 >= self.u.len() {
                    self.problem = Some("Unexpected end of JSON input".into());
                    return Ok(None);
                }
                let esc = self.u[self.i + 1];
                self.i += 2;
                match u8::try_from(esc).ok() {
                    Some(b'"' | b'\\' | b'/') => units.push(esc),
                    Some(b'b') => units.push(0x08),
                    Some(b'f') => units.push(0x0c),
                    Some(b'n') => units.push(u16::from(b'\n')),
                    Some(b'r') => units.push(u16::from(b'\r')),
                    Some(b't') => units.push(u16::from(b'\t')),
                    Some(b'u') => {
                        let mut code = 0_u16;
                        for _ in 0..4 {
                            let Some(d) = hex_digit(self.u.get(self.i).copied()) else {
                                self.expect("Bad Unicode escape");
                                return Ok(None);
                            };
                            code = (code << 4) | u16::from(d);
                            self.i += 1;
                        }
                        units.push(code);
                    }
                    _ => {
                        self.i -= 1;
                        self.expect("Bad escaped character");
                        return Ok(None);
                    }
                }
            } else {
                units.push(unit);
                self.i += 1;
            }
        }
        Ok(None)
    }

    fn array(&mut self, heap: &mut Heap, fuel: Fuel<'_>) -> Result<Option<Value>, Error> {
        self.i += 1;
        self.space();
        if self.next_byte() == b']' {
            self.i += 1;
            return Ok(Some(heap.construct("$list", Vec::new())?));
        }
        let mut items = Vec::new();
        loop {
            self.space();
            match self.value(heap, fuel) {
                Ok(Some(v)) => items.push(v),
                Ok(None) => {
                    heap.drop_values(items)?;
                    return Ok(None);
                }
                Err(err) => {
                    heap.drop_values(items)?;
                    return Err(err);
                }
            }
            self.space();
            match self.next_byte() {
                b',' => self.i += 1,
                b']' => {
                    self.i += 1;
                    return Ok(Some(heap.construct("$list", items)?));
                }
                _ => {
                    heap.drop_values(items)?;
                    self.expect("Expected ',' or ']' after array element");
                    return Ok(None);
                }
            }
        }
    }

    fn object(&mut self, heap: &mut Heap, fuel: Fuel<'_>) -> Result<Option<Value>, Error> {
        self.i += 1;
        self.space();
        if self.next_byte() == b'}' {
            self.i += 1;
            return Ok(Some(heap.record(Vec::new())?));
        }
        let mut fields: Vec<(Vec<u16>, Value)> = Vec::new();
        let mut first = true;
        loop {
            self.space();
            if self.next_byte() != b'"' {
                drop_utf16_pairs(heap, fields)?;
                self.expect(if first {
                    "Expected property name or '}'"
                } else {
                    "Expected double-quoted property name"
                });
                return Ok(None);
            }
            first = false;
            let key = match self.string_units(fuel) {
                Ok(Some(u)) => u,
                Ok(None) => {
                    drop_utf16_pairs(heap, fields)?;
                    return Ok(None);
                }
                Err(err) => {
                    drop_utf16_pairs(heap, fields)?;
                    return Err(err);
                }
            };
            self.space();
            if self.next_byte() != b':' {
                drop_utf16_pairs(heap, fields)?;
                self.expect("Expected ':' after property name");
                return Ok(None);
            }
            self.i += 1;
            self.space();
            let val = match self.value(heap, fuel) {
                Ok(Some(v)) => v,
                Ok(None) => {
                    drop_utf16_pairs(heap, fields)?;
                    return Ok(None);
                }
                Err(err) => {
                    drop_utf16_pairs(heap, fields)?;
                    return Err(err);
                }
            };
            if let Some(old) = put_js_key_utf16(&mut fields, key, val) {
                heap.drop_value(old)?;
            }
            self.space();
            match self.next_byte() {
                b',' => self.i += 1,
                b'}' => {
                    self.i += 1;
                    return Ok(Some(alloc_utf16_record(heap, fields)?));
                }
                _ => {
                    drop_utf16_pairs(heap, fields)?;
                    self.expect("Expected ',' or '}' after property value");
                    return Ok(None);
                }
            }
        }
    }
}

fn hex_digit(unit: Option<u16>) -> Option<u8> {
    let b = u8::try_from(unit?).ok()?;
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}
