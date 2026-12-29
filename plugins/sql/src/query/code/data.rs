//! The text of a query, scope, or order and its tables, placeholders and
//! results as the runtime reads them: each value's column, or its kind and
//! whether it may be `NULL` as the classes `Sql.Param` (PostgreSQL) or
//! `Sql.SqliteParam` (SQLite) say of its type.

use flick_plugin::{Expr, Field, NodeId, Pat};

use super::super::null::Null;
use super::super::text::Piece;
use super::super::{At, CaptureRole, ExprDef, Form, OrderDef, Out, Query, ScopeDef};
use super::{Emit, field};
use crate::dialect::Dialect;

impl Emit<'_, '_, '_> {
    fn erased_tables(&mut self) -> NodeId {
        let tables: Vec<NodeId> = (0..self.cx.tables.len())
            .map(|t| {
                let table = self.table(t);
                self.apply("Sql.Derive.erase", vec![table])
            })
            .collect();
        self.b.expr(Expr::Items(tables))
    }

    fn prefix_text(&mut self) -> NodeId {
        self.text(match self.cx.dialect {
            Dialect::Postgres => "$",
            Dialect::Sqlite => "?",
        })
    }

    /// Runtime `ScopeData` record `{ joins; predicates; tables }`.
    pub(super) fn scope_data(&mut self, def: &ScopeDef) -> NodeId {
        let joins = self.parts(&def.joins);
        let predicates = self.predicate_lists(&def.predicates);
        let tables = self.erased_tables();
        self.b.expr(Expr::Record(vec![
            field("joins", joins),
            field("predicates", predicates),
            field("tables", tables),
        ]))
    }

    /// Runtime `OrderData` record `{ items; tables }`.
    pub(super) fn order_data(&mut self, def: &OrderDef) -> NodeId {
        let items = self.order_lists(&def.items);
        let tables = self.erased_tables();
        self.b.expr(Expr::Record(vec![
            field("items", items),
            field("tables", tables),
        ]))
    }

    /// Runtime `ExprData` record `{ parts; tables }`.
    pub(super) fn expr_data(&mut self, def: &ExprDef) -> NodeId {
        let parts = self.parts(&def.sql);
        let tables = self.erased_tables();
        self.b.expr(Expr::Record(vec![
            field("parts", parts),
            field("tables", tables),
        ]))
    }

    /// The text, tables, placeholders and results as the runtime reads them.
    pub(super) fn data(&mut self, query: &Query, outputs: &[Option<usize>]) -> NodeId {
        let tables = self.erased_tables();
        let columns: Vec<NodeId> = (query.columns.iter().zip(outputs))
            .map(|(c, proxy)| self.result(c, *proxy))
            .collect();
        let columns = self.b.expr(Expr::Items(columns));
        if let Some(opt) = &query.optional_update {
            let prefix = self.prefix_text();
            let before = self.parts(&opt.prefix);
            let sets: Vec<NodeId> = opt.sets.iter().map(|s| self.parts(s)).collect();
            let sets = self.b.expr(Expr::Items(sets));
            let after = self.parts(&opt.suffix);
            let update = self.b.expr(Expr::Record(vec![
                field("before", before),
                field("sets", sets),
                field("after", after),
            ]));
            return self.apply(
                "Sql.Derive.assemble_optional_update",
                vec![prefix, update, tables, columns],
            );
        }
        let dynamic = query.sql.is_dynamic()
            || self.cx.captures.iter().any(|c| {
                c.guard.is_some()
                    || (self.cx.dialect == Dialect::Sqlite && c.role == CaptureRole::List)
            });
        if dynamic {
            let prefix = self.prefix_text();
            let parts = self.parts(&query.sql);
            return self.apply("Sql.Derive.assemble", vec![prefix, parts, tables, columns]);
        }
        let text = self.sql(&query.sql.0);
        let slots = self.cx.slots.clone();
        let params: Vec<NodeId> = slots
            .iter()
            .map(|at| self.slot_value(*at, false, None))
            .collect();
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
    pub(super) fn cast(&self, n: usize) -> Option<(usize, flick_plugin::Span)> {
        let At::Capture(k) = self.cx.slots[n] else {
            return None;
        };
        let c = &self.cx.captures[k];
        if c.role != CaptureRole::Value {
            return None;
        }
        let column_typed = c
            .form
            .as_ref()
            .is_some_and(|f| f.is_via() || f.is_poly() || c.guard.is_some());
        (self.cx.dialect == Dialect::Postgres && !column_typed).then_some((c.proxy, c.span))
    }

    /// Build the `List String` of SQLite `via` column names on `table`.
    pub(super) fn via_lookup(&mut self, table: usize) -> NodeId {
        if self.cx.dialect != Dialect::Sqlite {
            return self.b.expr(Expr::Items(vec![]));
        }
        let via_cols: Vec<String> = self
            .cx
            .columns(table)
            .iter()
            .filter(|c| c.via)
            .map(|c| c.name.clone())
            .collect();
        let items: Vec<NodeId> = via_cols.iter().map(|n| self.text(n)).collect();
        self.b.expr(Expr::Items(items))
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
                Piece::ExtCast(method, proxy) => {
                    flush(self, &mut text, &mut parts);
                    let px = self.name(&format!("px{proxy}"));
                    parts.push(self.apply(&format!("Sql.Derive.Ext.{method}"), vec![px]));
                }
                _ => unreachable!("a dynamic query uses parts"),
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
    pub(super) fn slot_value(
        &mut self,
        at: At,
        in_ctx: bool,
        override_value: Option<&str>,
    ) -> NodeId {
        // what the type of the value decides is wrong where the value is
        let origin = match at {
            At::Param(i) => self.cx.params[i].span,
            At::Capture(k) => self.cx.captures[k].span,
            At::Literal(k) => self.cx.literals[k].at,
        };
        self.b.at(origin);
        let node = self.slot_record(at, in_ctx, override_value);
        self.b.at(self.cx.block.whole());
        node
    }

    /// SQLite expands a captured list into ordinary scalar parameters,
    /// each passed through the column's codec by the usual binder.
    pub(super) fn sqlite_list(&mut self, k: usize, in_ctx: bool) -> NodeId {
        let c = &self.cx.captures[k];
        let (name, form) = (c.text.clone(), c.form.clone());
        let mut fields = vec![
            field("name", self.text(&name)),
            field("nullable", self.b.expr(Expr::Boolean(false))),
            field("value", self.name("item")),
        ];
        self.form(&mut fields, form.as_ref(), None, None, in_ctx);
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

    fn slot_record(&mut self, at: At, in_ctx: bool, override_value: Option<&str>) -> NodeId {
        if let At::Capture(k) = at
            && self.cx.captures[k].role == CaptureRole::Template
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
        if let At::Capture(k) = at
            && self.cx.captures[k].role == CaptureRole::SpliceExpr
        {
            return self.splice_slot_record(k, in_ctx);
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
                let unwrapped = override_value.is_some();
                let direct = unwrapped
                    || c.role == CaptureRole::List
                    || c.form.as_ref().is_some_and(|f| f.is_via() || f.is_poly());
                let nullable = if unwrapped {
                    Some(false)
                } else if c.guard.is_some() {
                    Some(true)
                } else {
                    direct.then_some(false)
                };
                (
                    c.text.clone(),
                    nullable,
                    c.form.clone(),
                    c.proxy,
                    Some(override_value.map_or_else(|| self.capture_name(k), str::to_owned)),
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
            At::Capture(k) => self.cx.captures[k].role == CaptureRole::List,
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
        self.form(
            &mut fields,
            form.as_ref(),
            None,
            (proxy != usize::MAX).then_some(proxy),
            in_ctx,
        );
        if let Some(value) = value {
            let value = self.name(&value);
            fields.push(field("value", value));
        }
        let record = self.b.expr(Expr::Record(fields));
        self.apply("Sql.Derive.erase", vec![record])
    }

    /// Slot record for the plain-value branch of a `$(e)` `SpliceExpr` capture.
    fn splice_slot_record(&mut self, k: usize, in_ctx: bool) -> NodeId {
        let c = &self.cx.captures[k];
        let (name, form) = (c.text.clone(), c.form.clone());
        let cap_null = self.name(&format!("c{k}"));
        let plain_null = self.apply("Sql.Derive.Ext.plain_null_of", vec![cap_null]);
        let nullable = self.apply("Sql.Derive.Ext.null_flag", vec![plain_null]);
        let mut fields = vec![field("name", self.text(&name)), field("nullable", nullable)];
        if form.is_some() {
            self.form(&mut fields, form.as_ref(), None, None, in_ctx);
        } else {
            let cap_flag = self.name(&format!("c{k}"));
            let flag = self.apply("Sql.Derive.Ext.is_expr_of", vec![cap_flag]);
            let dialect = self.dialect_proxy();
            let cap_val = self.name(&format!("c{k}"));
            let kind = self.apply("Sql.Derive.Ext.splice_kind", vec![flag, dialect, cap_val]);
            fields.push(field("sql_kind", kind));
        }
        let value = self.name(&format!("c{k}"));
        fields.push(field("value", value));
        let record = self.b.expr(Expr::Record(fields));
        self.apply("Sql.Derive.erase", vec![record])
    }

    /// A result as the runtime reads it.
    fn result(&mut self, c: &Out, proxy: Option<usize>) -> NodeId {
        let name = self.text(&c.label);
        let nullable = match &c.null {
            Null::NonNull => self.b.expr(Expr::Boolean(false)),
            Null::Nullable => self.b.expr(Expr::Boolean(true)),
            Null::Dynamic(_) => {
                let null_p = self.null_proxy(&c.null);
                self.apply("Sql.Derive.Ext.null_flag", vec![null_p])
            }
        };
        let mut fields = vec![field("name", name), field("nullable", nullable)];
        self.form(&mut fields, c.form.as_ref(), c.known.kind(), proxy, false);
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
        in_ctx: bool,
    ) {
        if let Some(form) = form {
            match form {
                Form::Table { table, column, via } => {
                    let table_num =
                        u32::try_from(*table).expect("a query reads fewer than 2^32 tables");
                    let table_lit = self.b.expr(Expr::Number(f64::from(table_num)));
                    let table_expr = if in_ctx {
                        let ctx = self.name("ctx");
                        self.apply("Sql.Derive.shift_table", vec![ctx, table_lit])
                    } else {
                        table_lit
                    };
                    let column = self.text(column);
                    fields.push(field("table", table_expr));
                    fields.push(field("column", column));
                    if self.cx.dialect == Dialect::Sqlite {
                        fields.push(field("via", self.b.expr(Expr::Boolean(*via))));
                    }
                }
                Form::Poly { column } => {
                    let ctx = self.name("ctx");
                    let table_expr = self.b.expr(Expr::Get {
                        record: ctx,
                        label: "target_table".into(),
                    });
                    let col_text = self.text(column);
                    fields.push(field("table", table_expr));
                    fields.push(field("column", col_text));
                    if self.cx.dialect == Dialect::Sqlite {
                        let ctx2 = self.name("ctx");
                        let via_cols = self.b.expr(Expr::Get {
                            record: ctx2,
                            label: "target_via".into(),
                        });
                        let col_arg = self.text(column);
                        let via_val = self.apply("Sql.Derive.has_name", vec![via_cols, col_arg]);
                        fields.push(field("via", via_val));
                    }
                }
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
