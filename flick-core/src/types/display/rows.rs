//! Row and record-field display: effect rows, `-S` exclusions, and record fields.

use super::tokens::TypeSink;
use super::{Naming, Prec, Printer};
use crate::syntax::fields::FieldMode;
use crate::types::Elem;
use crate::types::lang::Lang;
use crate::types::local_storage::slot_parts;
use crate::types::ty::{Row, Type};

impl Printer<'_, '_> {
    pub(super) fn print_effect_row<S: TypeSink>(&self, t: &Type, row: &Row, out: &mut S) {
        if row.entries.is_empty() && row.tail.is_none() {
            out.push_keyword("none");
        } else {
            out.push_char('{');
            self.print_row_items(t, out);
            out.push_char('}');
        }
    }

    /// The items of a service or error row without braces: `Users, Log | r`.
    pub(super) fn print_row_items<S: TypeSink>(&self, t: &Type, out: &mut S) {
        let printer = self.row_printer();
        let row = match t {
            Type::Row(row) => row,
            // `-S` before the `|`, as it is written
            Type::Without { row, gone } => {
                let visible: Vec<Elem> = gone
                    .iter()
                    .filter(|l| !l.is_provided_exclusion())
                    .cloned()
                    .collect();
                if !visible.is_empty() {
                    printer.print_gone(&visible, true, out);
                    out.push_punct(" | ");
                }
                printer.print(row, Prec::App, out);
                return;
            }
            _ => {
                printer.print(t, Prec::App, out);
                return;
            }
        };
        if row.entries.is_empty() && row.tail.is_none() {
            out.push_keyword("none");
            return;
        }
        // a set holds its errors in `Fail`; it reads as it is written, `{A; E}`
        let is_fail = |item: &Type| item.spine().0.is_lang(Lang::Fail);
        let items = row.entries.iter().map(|(_, item)| item);
        for (i, item) in items.clone().filter(|item| !is_fail(item)).enumerate() {
            if i > 0 {
                out.push_punct(", ");
            }
            printer.print(item, Prec::App, out);
        }
        let services = items.clone().any(|item| !is_fail(item));
        let tail = match row.tail.as_deref() {
            Some(Type::Without { row, gone }) => {
                let visible: Vec<Elem> = gone
                    .iter()
                    .filter(|l| !l.is_provided_exclusion())
                    .cloned()
                    .collect();
                if visible.is_empty() {
                    if services {
                        out.push_punct(" | ");
                    }
                } else {
                    printer.print_gone(&visible, !services, out);
                    out.push_punct(" | ");
                }
                Some(&**row)
            }
            Some(tail) => {
                if services {
                    out.push_punct(" | ");
                }
                Some(tail)
            }
            None => None,
        };
        if let Some(tail) = tail {
            printer.print(tail, Prec::App, out);
        }
        for item in items.filter(|item| is_fail(item)) {
            if let [errors] = item.spine().1[..] {
                out.push_punct("; ");
                printer.print_row_items(errors, out);
            }
        }
    }

    /// `-A, -B`: the names a row variable is taken without, after the items
    /// before them unless they are the `first`.
    fn print_gone<S: TypeSink>(&self, gone: &[Elem], first: bool, out: &mut S) {
        for (i, label) in gone.iter().enumerate() {
            out.push_punct(if i == 0 && first { "-" } else { ", -" });
            match (self.naming, label.name().and_then(|n| n.rsplit_once('.'))) {
                (Naming::InScope(checker), Some((module, name))) => {
                    let written = checker.written_type_name(module, name);
                    out.push_ref(&written, module, name);
                }
                (Naming::Qualified, Some((module, name))) if !module.is_empty() => {
                    out.push_ref(&format!("{module}.{name}"), module, name);
                }
                (_, Some((module, name))) if !module.is_empty() => {
                    out.push_ref(name, module, name);
                }
                _ => out.push_str(&label.short()),
            }
        }
    }

    pub(super) fn print_fields<S: TypeSink>(&self, row: &Row, out: &mut S) {
        if row.entries.is_empty() && row.tail.is_none() {
            out.push_punct("{}");
            return;
        }
        out.push_punct("{ ");
        for (i, (label, ty)) in row.entries.iter().enumerate() {
            if i > 0 {
                out.push_punct("; ");
            }
            let (mode, ty) = slot_parts(ty);
            match mode {
                FieldMode::Mutable => {
                    out.push_keyword("mut");
                    out.push_str(" ");
                }
                FieldMode::Atomic => {
                    out.push_keyword("atomic");
                    out.push_str(" ");
                }
                FieldMode::Plain => {}
            }
            let (sep, inner) = row
                .optional_payload(label, ty)
                .filter(|_| mode == FieldMode::Plain)
                .map_or((" : ", ty), |inner| ("? : ", inner));
            out.push_str(&label.to_string());
            out.push_punct(sep);
            self.print(inner, Prec::Top, out);
        }
        if let Some(tail) = &row.tail {
            out.push_punct(if row.entries.is_empty() { "| " } else { " | " });
            self.print(tail, Prec::App, out);
        }
        out.push_punct(" }");
    }
}
