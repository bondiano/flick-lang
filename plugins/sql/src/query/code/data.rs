//! The text of a query, scope, order, or expr and its tables, placeholders and
//! results as the runtime reads them: each value's column, or its kind and
//! whether it may be `NULL` as the classes `Sql.Param` (PostgreSQL) or
//! `Sql.SqliteParam` (SQLite) say of its type.

use flick_plugin::{Expr, Field, NodeId};

use super::super::null::Null;
use super::super::text::Piece;
use super::super::{At, CaptureRole, ExprDef, Form, OrderDef, Out, Query, ScopeDef};
use super::{Emit, field};
use crate::dialect::Dialect;

impl Emit<'_, '_, '_> {
    #[inline(never)]
    fn erased_tables(&mut self) -> NodeId {
        let mut tables = Vec::with_capacity(self.cx.tables.len());
        for t in 0..self.cx.tables.len() {
            let table = self.table(t);
            tables.push(self.erase(table));
        }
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
        self.record(&[
            ("joins", joins),
            ("predicates", predicates),
            ("tables", tables),
        ])
    }

    /// Runtime `OrderData` record `{ items; tables }`.
    pub(super) fn order_data(&mut self, def: &OrderDef) -> NodeId {
        let items = self.order_lists(&def.items);
        let tables = self.erased_tables();
        self.record(&[("items", items), ("tables", tables)])
    }

    /// Runtime `ExprData` record `{ parts; tables }`.
    pub(super) fn expr_data(&mut self, def: &ExprDef) -> NodeId {
        let parts = self.parts(&def.sql);
        let tables = self.erased_tables();
        self.record(&[("parts", parts), ("tables", tables)])
    }

    /// The text, tables, placeholders and results as the runtime reads them.
    #[inline(never)]
    pub(super) fn data(&mut self, query: &Query, outputs: &[Option<usize>]) -> NodeId {
        let tables = self.erased_tables();
        let mut col_nodes = Vec::with_capacity(query.columns.len());
        for (c, proxy) in query.columns.iter().zip(outputs) {
            col_nodes.push(self.result(c, *proxy));
        }
        let columns = self.b.expr(Expr::Items(col_nodes));
        if let Some(opt) = &query.optional_update {
            let prefix = self.prefix_text();
            let before = self.parts(&opt.prefix);
            let mut sets = Vec::with_capacity(opt.sets.len());
            for s in &opt.sets {
                sets.push(self.parts(s));
            }
            let sets = self.b.expr(Expr::Items(sets));
            let after = self.parts(&opt.suffix);
            let update = self.record(&[("before", before), ("sets", sets), ("after", after)]);
            return self.derive(
                "assemble_optional_update",
                &[prefix, update, tables, columns],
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
            return self.derive("assemble", &[prefix, parts, tables, columns]);
        }
        let text = self.sql(&query.sql.0);
        let slots = self.cx.slots.clone();
        let mut params = Vec::with_capacity(slots.len());
        for at in slots {
            params.push(self.slot_value(at, false, None));
        }
        let params = self.b.expr(Expr::Items(params));
        self.record(&[
            ("text", text),
            ("tables", tables),
            ("params", params),
            ("columns", columns),
        ])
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
    #[inline(never)]
    pub(super) fn via_lookup(&mut self, table: usize) -> NodeId {
        if self.cx.dialect != Dialect::Sqlite {
            return self.items(&[]);
        }
        let via_cols: Vec<String> = self
            .cx
            .columns(table)
            .iter()
            .filter(|c| c.via)
            .map(|c| c.name.clone())
            .collect();
        let mut items = Vec::with_capacity(via_cols.len());
        for n in &via_cols {
            items.push(self.text(n));
        }
        self.b.expr(Expr::Items(items))
    }

    /// The text of `pieces`: literals joined, and the casts of the types.
    #[inline(never)]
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
                    match self.cast(*n) {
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
                    let px = self.numbered("px", *proxy);
                    parts.push(self.ext(method, &[px]));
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
    #[inline(never)]
    pub(super) fn slot_value(
        &mut self,
        at: At,
        in_ctx: bool,
        override_value: Option<&str>,
    ) -> NodeId {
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
    #[inline(never)]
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
        let body = self.erase(record);
        let each = self.lambda1("item", body);
        let capture = self.name(&self.capture_name(k));
        let items = if self.cx.captures[k].guard.is_some() {
            let empty = self.items(&[]);
            self.apply("Option.with_default", &[empty, capture])
        } else {
            capture
        };
        self.apply("List.map", &[each, items])
    }

    fn slot_record(&mut self, at: At, in_ctx: bool, override_value: Option<&str>) -> NodeId {
        if let At::Capture(k) = at
            && self.cx.captures[k].role == CaptureRole::Template
        {
            let name = self.cx.captures[k].text.clone();
            let name_n = self.text(&name);
            let nul = self.b.expr(Expr::Boolean(false));
            let kind = self.text("template");
            let val = self.numbered("c", k);
            let rec = self.record(&[
                ("name", name_n),
                ("nullable", nul),
                ("sql_kind", kind),
                ("value", val),
            ]);
            return self.erase(rec);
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
                    Some(super::numbered_str("l", k)),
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
        self.erase(record)
    }

    /// Slot record for the plain-value branch of a `$(e)` `SpliceExpr` capture.
    #[inline(never)]
    fn splice_slot_record(&mut self, k: usize, in_ctx: bool) -> NodeId {
        let c = &self.cx.captures[k];
        let (name, form) = (c.text.clone(), c.form.clone());
        let cap_null = self.numbered("c", k);
        let plain_null = self.ext("plain_null_of", &[cap_null]);
        let nullable = self.ext("null_flag", &[plain_null]);
        let mut fields = vec![field("name", self.text(&name)), field("nullable", nullable)];
        if form.is_some() {
            self.form(&mut fields, form.as_ref(), None, None, in_ctx);
        } else {
            let cap_flag = self.numbered("c", k);
            let flag = self.ext("is_expr_of", &[cap_flag]);
            let dialect = self.dialect_proxy();
            let cap_val = self.numbered("c", k);
            let kind = self.ext("splice_kind", &[flag, dialect, cap_val]);
            fields.push(field("sql_kind", kind));
        }
        let value = self.numbered("c", k);
        fields.push(field("value", value));
        let record = self.b.expr(Expr::Record(fields));
        self.erase(record)
    }

    /// A result as the runtime reads it.
    #[inline(never)]
    fn result(&mut self, c: &Out, proxy: Option<usize>) -> NodeId {
        let name = self.text(&c.label);
        let nullable = match &c.null {
            Null::NonNull => self.b.expr(Expr::Boolean(false)),
            Null::Nullable => self.b.expr(Expr::Boolean(true)),
            Null::Dynamic(_) => {
                let null_p = self.null_proxy(&c.null);
                self.ext("null_flag", &[null_p])
            }
        };
        let mut fields = vec![field("name", name), field("nullable", nullable)];
        self.form(&mut fields, c.form.as_ref(), c.known.kind(), proxy, false);
        let record = self.b.expr(Expr::Record(fields));
        self.erase(record)
    }

    /// The column a value crosses as, or its kind.
    #[inline(never)]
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
                        self.derive("shift_table", &[ctx, table_lit])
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
                    let table_expr = self.get(ctx, "target_table");
                    let col_text = self.text(column);
                    fields.push(field("table", table_expr));
                    fields.push(field("column", col_text));
                    if self.cx.dialect == Dialect::Sqlite {
                        let ctx2 = self.name("ctx");
                        let via_cols = self.get(ctx2, "target_via");
                        let col_arg = self.text(column);
                        let via_val = self.derive("has_name", &[via_cols, col_arg]);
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
            Dialect::Sqlite => {
                let mut full = String::with_capacity(7 + method.len());
                full.push_str("sqlite_");
                full.push_str(method);
                self.method(&full, proxy)
            }
        }
    }
}
