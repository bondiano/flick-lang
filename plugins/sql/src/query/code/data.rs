//! The text of a query and its tables, placeholders and results as the
//! runtime reads them: each value's column, or its kind and whether it may
//! be `NULL` as the classes `Sql.Param` (PostgreSQL) or `Sql.SqliteParam`
//! (SQLite) say of its type.

use flick_plugin::{Expr, Field, NodeId};

use super::super::text::Piece;
use super::super::{At, Form, Out, Query};
use super::{Emit, field};
use crate::dialect::Dialect;

impl Emit<'_, '_, '_> {
    /// The text, tables, placeholders and results as the runtime reads them.
    pub(super) fn data(&mut self, query: &Query, outputs: &[Option<usize>]) -> NodeId {
        let text = self.sql(&query.sql.0);
        let tables: Vec<NodeId> = (0..self.cx.tables.len())
            .map(|t| {
                let table = self.table(t);
                self.apply("Sql.Derive.erase", vec![table])
            })
            .collect();
        let tables = self.b.expr(Expr::Items(tables));
        let slots = self.cx.slots.clone();
        let params: Vec<NodeId> = slots.iter().map(|at| self.slot_value(*at)).collect();
        let params = self.b.expr(Expr::Items(params));
        let columns: Vec<NodeId> = (query.columns.iter().zip(outputs))
            .map(|(c, proxy)| self.result(c, *proxy))
            .collect();
        let columns = self.b.expr(Expr::Items(columns));
        self.b.expr(Expr::Record(vec![
            field("text", text),
            field("tables", tables),
            field("params", params),
            field("columns", columns),
        ]))
    }

    /// The text of `pieces`: literals joined, and the casts of the types.
    fn sql(&mut self, pieces: &[Piece]) -> NodeId {
        let mut parts: Vec<NodeId> = Vec::new();
        let mut text = String::new();
        let flush = |e: &mut Self, text: &mut String, parts: &mut Vec<NodeId>| {
            if !text.is_empty() {
                parts.push(e.text(text));
                text.clear();
            }
        };
        for piece in pieces {
            match piece {
                Piece::Text(s) => text.push_str(s),
                Piece::Slot(n) => {
                    let placeholder = self.cx.dialect.placeholder(n + 1);
                    let cast = match self.cx.slots[*n] {
                        // SQLite types `?1 IS NULL` without a cast
                        _ if self.cx.dialect == Dialect::Sqlite => None,
                        At::Capture(k) => {
                            let c = &self.cx.captures[k];
                            let plain = !c.template && !c.form.as_ref().is_some_and(|f| f.via);
                            plain.then_some((c.proxy, c.span))
                        }
                        _ => None,
                    };
                    match cast {
                        Some((proxy, span)) => {
                            flush(self, &mut text, &mut parts);
                            self.b.at(span);
                            parts.push(self.method("cast_open", proxy));
                            text.push_str(&placeholder);
                            flush(self, &mut text, &mut parts);
                            parts.push(self.method("cast_close", proxy));
                            self.b.at(self.cx.block.whole());
                        }
                        None => text.push_str(&placeholder),
                    }
                }
                Piece::Cast(method, proxy) => {
                    flush(self, &mut text, &mut parts);
                    parts.push(self.method(method, *proxy));
                }
            }
        }
        flush(self, &mut text, &mut parts);
        match parts[..] {
            [] => self.text(""),
            [one] => one,
            _ => self.b.expr(Expr::Concat(parts)),
        }
    }

    /// A placeholder as the runtime reads it: its name, whether it may be
    /// `NULL`, its column or kind, and the value of a capture or literal.
    fn slot_value(&mut self, at: At) -> NodeId {
        // what the type of the value decides is wrong where the value is
        let origin = match at {
            At::Param(i) => self.cx.params[i].span,
            At::Capture(k) => self.cx.captures[k].span,
            At::Literal(k) => self.cx.literals[k].at,
        };
        self.b.at(origin);
        let node = self.slot_record(at);
        self.b.at(self.cx.block.whole());
        node
    }

    fn slot_record(&mut self, at: At) -> NodeId {
        if let At::Capture(k) = at
            && self.cx.captures[k].template
        {
            // the runtime splices the template's text and values in its place
            let name = self.cx.captures[k].text.clone();
            let fields = vec![
                field("name", self.text(&name)),
                field("nullable", self.b.expr(Expr::Boolean(false))),
                field("sql_kind", self.text("template")),
                field("value", self.name(&format!("c{k}"))),
            ];
            let record = self.b.expr(Expr::Record(fields));
            return self.apply("Sql.Derive.erase", vec![record]);
        }
        let (name, nullable, form, proxy, value) = match at {
            At::Param(i) => {
                let p = &self.cx.params[i];
                (
                    p.name.clone(),
                    Some(p.nullable),
                    p.form.clone(),
                    p.proxy,
                    None,
                )
            }
            At::Capture(k) => {
                let c = &self.cx.captures[k];
                let via = c.form.as_ref().is_some_and(|f| f.via);
                (
                    c.text.clone(),
                    via.then_some(false),
                    c.form.clone(),
                    c.proxy,
                    Some(format!("c{k}")),
                )
            }
            At::Literal(k) => {
                let l = &self.cx.literals[k];
                (
                    String::new(),
                    Some(false),
                    None,
                    l.proxy,
                    Some(format!("l{k}")),
                )
            }
        };
        let mut fields = vec![field("name", self.text(&name))];
        let nullable = match nullable {
            Some(n) => self.b.expr(Expr::Boolean(n)),
            None => self.class_method("nullable_of", proxy),
        };
        fields.push(field("nullable", nullable));
        self.form(&mut fields, form.as_ref(), None, Some(proxy));
        if let Some(value) = value {
            let value = self.name(&value);
            fields.push(field("value", value));
        }
        let record = self.b.expr(Expr::Record(fields));
        self.apply("Sql.Derive.erase", vec![record])
    }

    /// A result as the runtime reads it.
    fn result(&mut self, c: &Out, proxy: Option<usize>) -> NodeId {
        let name = self.text(&c.label);
        let nullable = self.b.expr(Expr::Boolean(c.null));
        let mut fields = vec![field("name", name), field("nullable", nullable)];
        self.form(&mut fields, c.form.as_ref(), c.known.kind(), proxy);
        let record = self.b.expr(Expr::Record(fields));
        self.apply("Sql.Derive.erase", vec![record])
    }

    /// The column a value crosses as, or its kind.
    fn form(
        &mut self,
        fields: &mut Vec<Field>,
        form: Option<&Form>,
        known: Option<&str>,
        proxy: Option<usize>,
    ) {
        if let Some(form) = form {
            let table = u32::try_from(form.table).expect("a query reads fewer than 2^32 tables");
            let table = self.b.expr(Expr::Number(f64::from(table)));
            let column = self.text(&form.column);
            fields.push(field("table", table));
            fields.push(field("column", column));
            // whether the column's codec reads the value; the runtime of
            // SQLite cannot ask a column whether it has one
            if self.cx.dialect == Dialect::Sqlite {
                fields.push(field("via", self.b.expr(Expr::Boolean(form.via))));
            }
            return;
        }
        let kind = match (known, proxy) {
            (Some(kind), _) => self.text(kind),
            (None, Some(proxy)) => self.class_method("kind_of", proxy),
            (None, None) => self.text("text"),
        };
        fields.push(field("sql_kind", kind));
    }

    /// The method `method` of the class of placeholders of the dialect,
    /// `Sql.Param` or `Sql.SqliteParam`, on the type proxy `proxy` names.
    fn class_method(&mut self, method: &str, proxy: usize) -> NodeId {
        match self.cx.dialect {
            Dialect::Postgres => self.method(method, proxy),
            Dialect::Sqlite => self.method(&format!("sqlite_{method}"), proxy),
        }
    }
}
