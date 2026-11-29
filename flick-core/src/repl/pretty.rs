//! Width-aware `flick-pretty` structural printer for REPL results (`value : Type`)
//! with optional semantic ANSI coloring.

use std::fmt::Write as _;

use flick_pretty::{Document, DocumentArena, docvec};

use super::value::{PrintOptions, PrintableValue};
use crate::types::{Type, show_signature};

const INDENT: usize = 2;

const ANSI_RESET: &str = "\x1b[0m";
const ANSI_NUMBER: &str = "\x1b[33m";
const ANSI_STRING: &str = "\x1b[32m";
const ANSI_BOOL_UNIT: &str = "\x1b[35m";
const ANSI_CONSTRUCTOR: &str = "\x1b[36m";
const ANSI_FIELD: &str = "\x1b[34m";
const ANSI_META: &str = "\x1b[2m";
const ANSI_TYPE: &str = "\x1b[2;36m";

/// Pretty-prints a [`PrintableValue`] without a trailing type annotation.
#[must_use]
pub fn format_printable(value: &PrintableValue, options: &PrintOptions) -> String {
    let arena = DocumentArena::new();
    let printer = ValuePrinter {
        a: &arena,
        color: options.color,
    };
    printer.value(value, false).to_pretty_string(options.width)
}

/// Pretty-prints a REPL result as `value : Type` (wrapping `: Type` cleanly
/// under the value when the combined line exceeds `options.width`).
#[must_use]
pub fn format_value(value: &PrintableValue, ty: Option<&Type>, options: &PrintOptions) -> String {
    let ty_text = ty.map(show_signature);
    format_value_with_type(value, ty_text.as_deref(), options)
}

/// Pretty-prints a REPL result as `value : Type` using a pre-rendered type
/// signature string, matching [`format_value`] byte-for-byte.
#[must_use]
pub fn format_value_with_type(
    value: &PrintableValue,
    display_type: Option<&str>,
    options: &PrintOptions,
) -> String {
    let arena = DocumentArena::new();
    let printer = ValuePrinter {
        a: &arena,
        color: options.color,
    };
    let val_doc = printer.value(value, false);
    let Some(ty_text) = display_type else {
        return val_doc.to_pretty_string(options.width);
    };
    let ty_doc = printer.styled(ANSI_TYPE, ty_text);
    let colon = printer.styled(ANSI_META, ":");
    let combined = docvec![
        &arena,
        val_doc,
        docvec![&arena, arena.break_("", " "), colon, " ", ty_doc].nest(&arena, INDENT)
    ]
    .group(&arena);
    combined.to_pretty_string(options.width)
}

/// Escapes `raw` as a Flick double-quoted string literal.
#[must_use]
pub fn escape_flick_string(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 2);
    out.push('"');
    for ch in raw.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            c if c.is_control() => {
                let _ = write!(out, "\\u{{{:x}}}", u32::from(c));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

struct ValuePrinter<'a> {
    a: &'a DocumentArena<'a>,
    color: bool,
}

impl<'a> ValuePrinter<'a> {
    fn styled(&self, code: &'static str, text: &str) -> Document<'a> {
        let a = self.a;
        let body = a.text(a.alloc_str(text));
        if self.color {
            docvec![a, a.zero_width(code), body, a.zero_width(ANSI_RESET)]
        } else {
            body
        }
    }

    fn value(&self, val: &PrintableValue, atom: bool) -> Document<'a> {
        let a = self.a;
        match val {
            PrintableValue::Unit => self.styled(ANSI_BOOL_UNIT, "()"),
            PrintableValue::Bool(b) => {
                self.styled(ANSI_BOOL_UNIT, if *b { "true" } else { "false" })
            }
            PrintableValue::Number(s) => {
                let num = self.styled(ANSI_NUMBER, s);
                if atom && s.starts_with('-') {
                    docvec![a, "(", num, ")"]
                } else {
                    num
                }
            }
            PrintableValue::String(s) => {
                let escaped = escape_flick_string(s);
                self.styled(ANSI_STRING, &escaped)
            }
            PrintableValue::List { items, truncated } => self.list(items, *truncated),
            PrintableValue::Tuple(items) => self.tuple(items),
            PrintableValue::Record { fields, truncated } => self.record(fields, *truncated),
            PrintableValue::Constructor { name, fields } => self.constructor(name, fields, atom),
            PrintableValue::Function => self.styled(ANSI_META, "<function>"),
            PrintableValue::Task => self.styled(ANSI_META, "<task>"),
            PrintableValue::Ref(inner) => {
                let head = self.styled(ANSI_META, "ref");
                let inner_doc = self.value(inner, true);
                let body = docvec![
                    a,
                    head,
                    docvec![a, a.break_("", " "), inner_doc].nest(a, INDENT)
                ]
                .group(a);
                if atom {
                    docvec![a, "(", body, ")"].group(a)
                } else {
                    body
                }
            }
            PrintableValue::Opaque(name) => self.styled(ANSI_META, &format!("<{name}>")),
            PrintableValue::Shown(text) => a.text(a.alloc_str(text)),
            PrintableValue::Cycle => self.styled(ANSI_META, "<cycle>"),
            PrintableValue::Ellipsis => self.styled(ANSI_META, "…"),
        }
    }

    fn list(&self, items: &[PrintableValue], truncated: usize) -> Document<'a> {
        let a = self.a;
        if items.is_empty() && truncated == 0 {
            return a.text("[]");
        }
        let mut docs: Vec<Document<'a>> =
            items.iter().map(|item| self.value(item, false)).collect();
        if truncated > 0 {
            docs.push(self.styled(ANSI_META, &format!("… ({truncated} more)")));
        }
        let joined = a.join(docs, a.break_(",", ", "));
        docvec![
            a,
            "[",
            docvec![a, a.break_("", ""), joined].nest(a, INDENT),
            a.break_("", ""),
            "]"
        ]
        .group(a)
    }

    fn tuple(&self, items: &[PrintableValue]) -> Document<'a> {
        let a = self.a;
        if items.is_empty() {
            return self.styled(ANSI_BOOL_UNIT, "()");
        }
        let docs: Vec<Document<'a>> = items.iter().map(|item| self.value(item, false)).collect();
        let joined = a.join(docs, a.break_(",", ", "));
        docvec![
            a,
            "(",
            docvec![a, a.break_("", ""), joined].nest(a, INDENT),
            a.break_("", ""),
            ")"
        ]
        .group(a)
    }

    fn record(&self, fields: &[(String, PrintableValue)], truncated: usize) -> Document<'a> {
        let a = self.a;
        if fields.is_empty() && truncated == 0 {
            return a.text("{}");
        }
        let mut docs: Vec<Document<'a>> = fields
            .iter()
            .map(|(label, val)| {
                let key = self.styled(ANSI_FIELD, label);
                let rhs = self.value(val, false);
                docvec![
                    a,
                    key,
                    " =",
                    docvec![a, a.break_("", " "), rhs].nest(a, INDENT)
                ]
                .group(a)
            })
            .collect();
        if truncated > 0 {
            docs.push(self.styled(ANSI_META, &format!("… ({truncated} more)")));
        }
        let joined = a.join(docs, a.break_(",", ", "));
        docvec![
            a,
            "{",
            docvec![a, a.break_("", " "), joined].nest(a, INDENT),
            a.break_("", " "),
            "}"
        ]
        .group(a)
    }

    fn constructor(&self, name: &str, fields: &[PrintableValue], atom: bool) -> Document<'a> {
        let a = self.a;
        let head = self.styled(ANSI_CONSTRUCTOR, name);
        if fields.is_empty() {
            return head;
        }
        let args: Vec<Document<'a>> = fields.iter().map(|f| self.value(f, true)).collect();
        let joined = a.join(args, a.break_("", " "));
        let body = docvec![
            a,
            head,
            docvec![a, a.break_("", " "), joined].nest(a, INDENT)
        ]
        .group(a);
        if atom {
            docvec![a, "(", body, ")"].group(a)
        } else {
            body
        }
    }
}
