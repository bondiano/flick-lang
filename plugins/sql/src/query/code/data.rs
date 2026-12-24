//! The text of a query and its tables, placeholders and results as the
//! runtime reads them: each value's column, or its kind and whether it may
//! be `NULL` as the classes `Sql.Param` (PostgreSQL) or `Sql.SqliteParam`
//! (SQLite) say of its type.

use flick_plugin::{Expr, Field, NodeId, Pat};

use super::super::text::Piece;
use super::super::{At, Form, Out, Query, Sql};
use super::{Emit, field};
use crate::dialect::Dialect;

impl Emit<'_, '_, '_> {
    /// The text, tables, placeholders and results as the runtime reads them.
    pub(super) fn data(&mut self, query: &Query, outputs: &[Option<usize>]) -> NodeId {
        let tables: Vec<NodeId> = (0..self.cx.tables.len())
            .map(|t| {
                let table = self.table(t);
                self.apply("Sql.Derive.erase", vec![table])
            })
            .collect();
        let tables = self.b.expr(Expr::Items(tables));
        let columns: Vec<NodeId> = (query.columns.iter().zip(outputs))
            .map(|(c, proxy)| self.result(c, *proxy))
            .collect();
        let columns = self.b.expr(Expr::Items(columns));
        let dynamic = self
            .cx
            .captures
            .iter()
            .any(|c| c.guard.is_some() || (self.cx.dialect == Dialect::Sqlite && c.list));
        if dynamic {
            let prefix = self.text(match self.cx.dialect {
                Dialect::Postgres => "$",
                Dialect::Sqlite => "?",
            });
            let parts = self.parts(&query.sql);
            return self.apply("Sql.Derive.assemble", vec![prefix, parts, tables, columns]);
        }
        let text = self.sql(&query.sql.0);
        let slots = self.cx.slots.clone();
        let params: Vec<NodeId> = slots.iter().map(|at| self.slot_value(*at)).collect();
        let params = self.b.expr(Expr::Items(params));
        self.b.expr(Expr::Record(vec![
            field("text", text),
            field("tables", tables),
            field("params", params),
            field("columns", columns),
        ]))
    }

    /// Nullable PostgreSQL captures need a cast when their type is
    /// otherwise unknown. A guarded comparison has a present value.
    fn cast(&self, n: usize) -> Option<(usize, flick_plugin::Span)> {
        let At::Capture(k) = self.cx.slots[n] else {
            return None;
        };
        let c = &self.cx.captures[k];
        let column_typed = c.form.as_ref().is_some_and(|f| f.via || c.guard.is_some());
        (self.cx.dialect == Dialect::Postgres && !c.template && !c.list && !column_typed)
            .then_some((c.proxy, c.span))
    }

    /// Keep a slot together with its values until the active clauses are
    /// known. No SQL string is parsed or searched for placeholder markers.
    fn parts(&mut self, sql: &Sql) -> NodeId {
        let mut parts = Vec::new();
        for piece in &sql.0 {
            let part = match piece {
                Piece::When(k, body) => {
                    let body = self.parts(body);
                    self.b.at(self.cx.captures[*k].span);
                    let guard = self.name(&format!("c{k}"));
                    let included = self.apply("Sql.Derive.optional", vec![guard, body]);
                    self.b.at(self.cx.block.whole());
                    included
                }
                Piece::Where(conditions) => {
                    let conditions = conditions.iter().map(|c| self.parts(c)).collect();
                    let items = self.b.expr(Expr::Items(conditions));
                    self.apply("Sql.Derive.filters", vec![items])
                }
                Piece::Slot(n) => self.slot_parts(*n),
                Piece::Text(s) => {
                    let text = self.text(s);
                    let words = self.apply("Sql.Derive.Words", vec![text]);
                    self.b.expr(Expr::Items(vec![words]))
                }
                Piece::Cast(method, proxy) => {
                    let cast = self.method(method, *proxy);
                    let words = self.apply("Sql.Derive.Words", vec![cast]);
                    self.b.expr(Expr::Items(vec![words]))
                }
            };
            parts.push(part);
        }
        match parts[..] {
            [] => self.b.expr(Expr::Items(vec![])),
            [one] => one,
            _ => self.b.expr(Expr::Concat(parts)),
        }
    }

    fn slot_parts(&mut self, n: usize) -> NodeId {
        let values = match self.cx.slots[n] {
            At::Capture(k) if self.cx.captures[k].list && self.cx.dialect == Dialect::Sqlite => {
                self.sqlite_list(k)
            }
            at => {
                let value = self.slot_value(at);
                self.b.expr(Expr::Items(vec![value]))
            }
        };
        let slot = u32::try_from(n).expect("a query has fewer than 2^32 slots");
        let index = self.b.expr(Expr::Number(f64::from(slot)));
        let bind = self.apply("Sql.Derive.Values", vec![index, values]);
        let Some((proxy, span)) = self.cast(n) else {
            return self.b.expr(Expr::Items(vec![bind]));
        };
        self.b.at(span);
        let open = self.method("cast_open", proxy);
        let close = self.method("cast_close", proxy);
        self.b.at(self.cx.block.whole());
        let before = self.apply("Sql.Derive.Words", vec![open]);
        let after = self.apply("Sql.Derive.Words", vec![close]);
        self.b.expr(Expr::Items(vec![before, bind, after]))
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
                Piece::When(..) | Piece::Where(_) => unreachable!("a conditional query uses parts"),
                Piece::Text(s) => text.push_str(s),
                Piece::Slot(n) => {
                    let placeholder = self.cx.dialect.placeholder(n + 1);
                    let cast = self.cast(*n);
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

    /// SQLite expands a captured list into ordinary scalar parameters,
    /// each passed through the column's codec by the usual binder.
    pub(super) fn sqlite_list(&mut self, k: usize) -> NodeId {
        let c = &self.cx.captures[k];
        let (name, form) = (c.text.clone(), c.form.clone());
        let mut fields = vec![
            field("name", self.text(&name)),
            field("nullable", self.b.expr(Expr::Boolean(false))),
            field("value", self.name("item")),
        ];
        self.form(&mut fields, form.as_ref(), None, None);
        let record = self.b.expr(Expr::Record(fields));
        let body = self.apply("Sql.Derive.erase", vec![record]);
        let item = self.b.pat(Pat::Var("item".into()));
        let each = self.b.expr(Expr::Lambda {
            params: vec![item],
            body,
        });
        let capture = self.name(&self.capture_name(k));
        let items = if self.cx.captures[k].guard.is_some() {
            let empty = self.b.expr(Expr::Items(vec![]));
            self.apply("Option.with_default", vec![empty, capture])
        } else {
            capture
        };
        self.apply("List.map", vec![each, items])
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
                let via = c.list || c.form.as_ref().is_some_and(|f| f.via);
                (
                    c.text.clone(),
                    if c.guard.is_some() {
                        Some(true)
                    } else {
                        via.then_some(false)
                    },
                    c.form.clone(),
                    c.proxy,
                    Some(self.capture_name(k)),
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
        let list = match at {
            At::Param(i) => self.cx.params[i].list,
            At::Capture(k) => self.cx.captures[k].list,
            At::Literal(_) => false,
        };
        if list {
            fields.push(field("list", self.b.expr(Expr::Boolean(true))));
        }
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
