//! The code of a checked query, `sql scope`, `sql order`, or `sql expr`:
//!
//! ```text
//! with (Sql.Proxy (), <$e>, <literal>) (fun (px0, c0, l0) ->
//!   Sql.Derive.query
//!     ((fun p -> with (Sql.Derive.columns Users.table) (fun a0 -> …
//!        Sql.Derive.checked [conditions] row)) : { x : _ } -> _)
//!     { text = …; tables = […]; params = […]; columns = […] })
//! ```
//!
//! `Sql.Derive.with x f` types `x` before `f`, so a value of the wrong type
//! is wrong where the query uses it, at the span each term stands for.

mod data;
mod parts;
mod witness;

use std::mem;

use flick_plugin::{Arena, Builder, Expr, Field, NodeId, Pat, Span, Ty};

use super::null::Null;
use super::{CaptureRole, Cx, ExprDef, FragmentTarget, OrderDef, Out, Query, ScopeDef, W};
use crate::dialect::Dialect;

/// The arena of `query`, the template's parameters declared as `declared`.
#[inline(never)]
pub fn arena(cx: &mut Cx, query: &Query, declared: Option<&[String]>) -> Arena {
    let whole = cx.block.whole();
    let mut b = Builder::new(whole);
    let mut e = Emit { cx, b: &mut b };
    let root = e.template(query, declared);
    b.finish(root)
}

/// The arena of a `sql scope` block.
#[inline(never)]
pub fn scope_arena(cx: &mut Cx, def: &ScopeDef) -> Arena {
    let whole = cx.block.whole();
    let mut b = Builder::new(whole);
    let mut e = Emit { cx, b: &mut b };
    let root = e.scope_expr(def);
    b.finish(root)
}

/// The arena of a `sql order` block.
#[inline(never)]
pub fn order_arena(cx: &mut Cx, def: &OrderDef) -> Arena {
    let whole = cx.block.whole();
    let mut b = Builder::new(whole);
    let mut e = Emit { cx, b: &mut b };
    let root = e.order_expr(def);
    b.finish(root)
}

/// The arena of a `sql expr` block.
#[inline(never)]
pub fn expr_arena(cx: &mut Cx, def: &ExprDef) -> Arena {
    let whole = cx.block.whole();
    let mut b = Builder::new(whole);
    let mut e = Emit { cx, b: &mut b };
    let root = e.expr_fragment(def);
    b.finish(root)
}

struct Emit<'c, 'b, 'x> {
    cx: &'c mut Cx<'x>,
    b: &'b mut Builder,
}

fn field(label: &str, value: NodeId) -> Field {
    Field {
        label: label.to_owned(),
        value,
    }
}

impl Emit<'_, '_, '_> {
    #[inline(never)]
    fn name(&mut self, name: &str) -> NodeId {
        self.b.expr(Expr::Name(name.to_owned()))
    }

    #[inline(never)]
    fn numbered(&mut self, prefix: &str, n: usize) -> NodeId {
        let mut s = String::with_capacity(prefix.len() + 4);
        s.push_str(prefix);
        push_usize(&mut s, n);
        self.b.expr(Expr::Name(s))
    }

    #[inline(never)]
    fn apply(&mut self, function: &str, arguments: &[NodeId]) -> NodeId {
        let function = self.name(function);
        self.b.expr(Expr::Apply {
            function,
            arguments: arguments.to_vec(),
        })
    }

    #[inline(never)]
    fn derive(&mut self, name: &str, arguments: &[NodeId]) -> NodeId {
        let mut full = String::with_capacity("Sql.Derive.".len() + name.len());
        full.push_str("Sql.Derive.");
        full.push_str(name);
        let function = self.b.expr(Expr::Name(full));
        self.b.expr(Expr::Apply {
            function,
            arguments: arguments.to_vec(),
        })
    }

    #[inline(never)]
    fn ext(&mut self, name: &str, arguments: &[NodeId]) -> NodeId {
        let mut full = String::with_capacity("Sql.Derive.Ext.".len() + name.len());
        full.push_str("Sql.Derive.Ext.");
        full.push_str(name);
        let function = self.b.expr(Expr::Name(full));
        self.b.expr(Expr::Apply {
            function,
            arguments: arguments.to_vec(),
        })
    }

    #[inline(never)]
    fn erase(&mut self, node: NodeId) -> NodeId {
        self.derive("erase", &[node])
    }

    #[inline(never)]
    fn get(&mut self, record: NodeId, label: &str) -> NodeId {
        self.b.expr(Expr::Get {
            record,
            label: label.to_owned(),
        })
    }

    #[inline(never)]
    fn items(&mut self, nodes: &[NodeId]) -> NodeId {
        self.b.expr(Expr::Items(nodes.to_vec()))
    }

    #[inline(never)]
    fn record(&mut self, fields: &[(&str, NodeId)]) -> NodeId {
        let built = fields.iter().map(|(l, v)| field(l, *v)).collect();
        self.b.expr(Expr::Record(built))
    }

    #[inline(never)]
    fn lambda1(&mut self, param: &str, body: NodeId) -> NodeId {
        let pat = self.b.pat(Pat::Var(param.to_owned()));
        self.b.expr(Expr::Lambda {
            params: vec![pat],
            body,
        })
    }

    #[inline(never)]
    fn tuple2(&mut self, a: NodeId, b: NodeId) -> NodeId {
        self.b.expr(Expr::Tuple(vec![a, b]))
    }

    #[inline(never)]
    fn text(&mut self, s: &str) -> NodeId {
        self.b.expr(Expr::Text(s.to_owned()))
    }

    /// `Sql.Derive.like px<n>`.
    #[inline(never)]
    fn like(&mut self, proxy: usize) -> NodeId {
        let px = self.numbered("px", proxy);
        self.derive("like", &[px])
    }

    /// The method `method` of `Sql` on the type proxy `proxy` names.
    #[inline(never)]
    fn method(&mut self, method: &str, proxy: usize) -> NodeId {
        let like = self.like(proxy);
        let mut full = String::with_capacity(4 + method.len());
        full.push_str("Sql.");
        full.push_str(method);
        self.apply(&full, &[like])
    }

    fn dialect_proxy(&mut self) -> NodeId {
        match self.cx.dialect {
            Dialect::Postgres => self.name("Sql.Derive.pg_dialect"),
            Dialect::Sqlite => self.name("Sql.Derive.sqlite_dialect"),
        }
    }

    fn contract_proxy(&mut self, query: &Query) -> NodeId {
        let mut proxy = match (query.is_write, query.columns.is_empty()) {
            (false, _) => self.name("Sql.Derive.read_contract"),
            (true, false) => self.name("Sql.Derive.write_rows_contract"),
            (true, true) => self.name("Sql.Derive.write_contract"),
        };
        for &capture in &query.used_scopes {
            let cap = self.numbered("c", capture);
            proxy = self.derive("with_scope_tags", &[proxy, cap]);
        }
        proxy
    }

    fn template(&mut self, query: &Query, declared: Option<&[String]>) -> NodeId {
        let outputs: Vec<Option<usize>> = (query.columns.iter())
            .map(|c| (c.form.is_none() && c.known.kind().is_none()).then(|| self.cx.proxy()))
            .collect();
        let dialect = self.dialect_proxy();
        let contract = self.contract_proxy(query);
        let typing = self.typing(query, declared, &outputs);
        let data = self.data(query, &outputs);
        let builder = if query.optional_update.is_some() {
            "query_opt"
        } else {
            "query"
        };
        let template = self.derive(builder, &[dialect, contract, typing, data]);
        self.wrap_bindings(template)
    }

    fn scope_expr(&mut self, def: &ScopeDef) -> NodeId {
        let dialect = self.dialect_proxy();
        let mut tags = self.name("Sql.Derive.no_scope_tags");
        for &capture in &def.used_scopes {
            let cap = self.numbered("c", capture);
            tags = self.derive("add_scope_tags", &[tags, cap]);
        }
        let typing = self.fragment_typing(&def.target, None);
        let data = self.scope_data(def);
        let builder = if def.has_joins { "scope_join" } else { "scope" };
        let expr = self.derive(builder, &[dialect, tags, typing, data]);
        self.wrap_bindings(expr)
    }

    fn order_expr(&mut self, def: &OrderDef) -> NodeId {
        let typing = self.fragment_typing(&def.target, None);
        let data = self.order_data(def);
        let builder = match self.cx.dialect {
            Dialect::Postgres => "order_pg",
            Dialect::Sqlite => "order_sqlite",
        };
        let expr = self.derive(builder, &[typing, data]);
        self.wrap_bindings(expr)
    }

    fn expr_fragment(&mut self, def: &ExprDef) -> NodeId {
        let dialect = self.dialect_proxy();
        let null = self.null_proxy(&def.null);
        let typing = self.fragment_typing(&def.target, Some(&def.w));
        let data = self.expr_data(def);
        let expr = self.ext("expr", &[dialect, null, typing, data]);
        self.wrap_bindings(expr)
    }

    /// Bind all proxies, captures, and literals before `body`.
    #[inline(never)]
    fn wrap_bindings(&mut self, body: NodeId) -> NodeId {
        let mut bound: Vec<(String, NodeId)> = Vec::new();
        for n in 0..self.cx.proxies {
            let unit = self.b.expr(Expr::Unit);
            bound.push((numbered_str("px", n), self.apply("Sql.Proxy", &[unit])));
        }
        for k in 0..self.cx.captures.len() {
            let capture = &self.cx.captures[k];
            if capture.guard.is_none_or(|guard| guard == k) {
                bound.push((numbered_str("c", k), self.hole(capture.inner)));
            }
        }
        for k in 0..self.cx.literals.len() {
            bound.push((numbered_str("l", k), self.hole(self.cx.literals[k].at)));
        }
        self.bind(bound, body)
    }

    /// Each use of a guard refers to the same evaluated value, even if
    /// its column needs a different encoder.
    fn capture_name(&self, k: usize) -> String {
        numbered_str("c", self.cx.captures[k].guard.unwrap_or(k))
    }

    /// Bind independent values together in evaluation order.
    #[inline(never)]
    fn bind(&mut self, bound: Vec<(String, NodeId)>, body: NodeId) -> NodeId {
        if bound.is_empty() {
            return body;
        }
        let mut patterns = Vec::with_capacity(bound.len());
        let mut values = Vec::with_capacity(bound.len());
        for (name, value) in bound {
            patterns.push(self.b.pat(Pat::Var(name)));
            values.push(value);
        }
        let (param, value) = if patterns.len() == 1 {
            (patterns[0], values[0])
        } else {
            (
                self.b.pat(Pat::Tuple(patterns)),
                self.b.expr(Expr::Tuple(values)),
            )
        };
        let lambda = self.b.expr(Expr::Lambda {
            params: vec![param],
            body,
        });
        self.derive("with", &[value, lambda])
    }

    /// The user's expression at `span`, as the compiler parses it.
    fn hole(&mut self, span: Span) -> NodeId {
        match self.cx.compiler.parse_expr(span.start, span.end) {
            Ok(hole) => self.b.expr(Expr::Hole(hole.span)),
            Err(wrong) => {
                self.cx.wrong.push(wrong);
                self.b.expr(Expr::Unit)
            }
        }
    }

    #[inline(never)]
    fn push_value_checks(&mut self, checks: &mut Vec<W>) {
        for (i, p) in self.cx.params.iter().enumerate() {
            if p.form.is_none() {
                checks.push(W::Call("typed_by", vec![W::Proxy(p.proxy), W::Param(i)]));
            }
        }
        for (k, c) in self.cx.captures.iter().enumerate() {
            if c.role == CaptureRole::Value
                && !c.form.as_ref().is_some_and(|f| f.is_via() || f.is_poly())
            {
                checks.push(W::Call(
                    "typed_by",
                    vec![W::Proxy(c.proxy), W::Raw(self.capture_name(k))],
                ));
            } else if c.role == CaptureRole::SpliceExpr && c.form.is_none() {
                checks.push(W::At(
                    Box::new(W::ExtCall(
                        "check_splice_param",
                        vec![
                            W::ExtCall("is_expr_of", vec![W::Raw(numbered_str("c", k))]),
                            W::Raw(match self.cx.dialect {
                                Dialect::Postgres => "Sql.Derive.pg_dialect".into(),
                                Dialect::Sqlite => "Sql.Derive.sqlite_dialect".into(),
                            }),
                            W::Proxy(c.proxy),
                            W::Raw(numbered_str("c", k)),
                        ],
                    )),
                    c.span,
                ));
            }
        }
        for (k, l) in self.cx.literals.iter().enumerate() {
            checks.push(W::Call(
                "typed_by",
                vec![W::Proxy(l.proxy), W::Raw(numbered_str("l", k))],
            ));
        }
    }

    #[inline(never)]
    fn bind_table_columns(&mut self, body: NodeId) -> NodeId {
        let tables: Vec<usize> = self.cx.vars.clone();
        let mut bound = Vec::with_capacity(tables.len());
        for (v, &t) in tables.iter().enumerate() {
            let table = self.table(t);
            let columns = self.derive("columns", &[table]);
            self.b.at(self.cx.tables[t].at);
            let any = self.b.ty(Ty::Wildcard);
            let typed = self.b.expr(Expr::Annot {
                expr: columns,
                ty: any,
            });
            self.b.at(self.cx.block.whole());
            bound.push((numbered_str("a", v), typed));
        }
        self.bind(bound, body)
    }

    /// Phantom typing lambda `(tables -> Unit)` for `sql scope` / `sql order`,
    /// or `(tables -> t)` for `sql expr`.
    #[inline(never)]
    fn fragment_typing(&mut self, target: &FragmentTarget, result: Option<&W>) -> NodeId {
        let mut checks = mem::take(&mut self.cx.checks);
        self.push_value_checks(&mut checks);
        let whole = self.cx.block.whole();
        let mut check_nodes: Vec<NodeId> = Vec::new();
        if let FragmentTarget::Concrete(entries) = target {
            for (alias, var, table) in entries {
                let req = self.name("req");
                let req_field = self.get(req, alias);
                let row = self.row_record(*var, *table);
                check_nodes.push(self.derive("equal", &[req_field, row]));
            }
        }
        let has_spliced = checks.iter().any(|w| {
            matches!(
                w,
                W::At(inner, _)
                    if matches!(
                        inner.as_ref(),
                        W::UseScope { .. }
                            | W::UseOrder { .. }
                            | W::SpliceExpr { .. }
                            | W::UseExpr { .. }
                    )
            )
        });
        for w in &checks {
            check_nodes.push(self.w(w, whole));
        }
        let checks = self.b.expr(Expr::Items(check_nodes));
        let out_node = match result {
            Some(w) => self.w(w, whole),
            None => self.b.expr(Expr::Unit),
        };
        let checked = self.derive("checked", &[checks, out_node]);
        let body = self.bind_table_columns(checked);
        let (param_name, labels): (&str, Vec<String>) = match target {
            FragmentTarget::Concrete(entries) => (
                "req",
                entries.iter().map(|(name, _, _)| name.clone()).collect(),
            ),
            FragmentTarget::Poly => (
                "row",
                self.cx
                    .poly_columns
                    .iter()
                    .map(|c| c.name.clone())
                    .collect(),
            ),
        };
        let function = self.lambda1(param_name, body);
        let input = if matches!(target, FragmentTarget::Poly) && has_spliced {
            self.b.ty(Ty::Wildcard)
        } else {
            let fields = labels
                .iter()
                .map(|l| field(l, self.b.ty(Ty::Wildcard)))
                .collect();
            self.b.ty(Ty::Record(fields))
        };
        let output = if result.is_some() {
            self.b.ty(Ty::Wildcard)
        } else {
            self.b.ty(Ty::Name("Unit".into()))
        };
        let ty = self.b.arrow(input, output);
        self.b.expr(Expr::Annot { expr: function, ty })
    }

    /// The function from the parameters to a row, of the template's type.
    #[inline(never)]
    fn typing(
        &mut self,
        query: &Query,
        declared: Option<&[String]>,
        outputs: &[Option<usize>],
    ) -> NodeId {
        let mut checks = mem::take(&mut self.cx.checks);
        self.push_value_checks(&mut checks);
        for (c, proxy) in query.columns.iter().zip(outputs) {
            if let Some(proxy) = proxy {
                checks.push(W::Call("typed_by", vec![W::Proxy(*proxy), c.w.clone()]));
            }
        }
        let whole = self.cx.block.whole();
        let mut check_nodes = Vec::with_capacity(checks.len());
        for w in &checks {
            check_nodes.push(self.w(w, whole));
        }
        let checks = self.b.expr(Expr::Items(check_nodes));
        let row = self.row(&query.columns);
        let checked = self.derive("checked", &[checks, row]);
        let body = self.bind_table_columns(checked);
        let function = self.lambda1("p", body);
        let labels: Vec<String> = declared.map_or_else(
            || self.cx.params.iter().map(|p| p.name.clone()).collect(),
            <[String]>::to_vec,
        );
        let mut fields = Vec::with_capacity(labels.len());
        for l in &labels {
            let nullable = self.cx.params.iter().any(|p| p.name == *l && p.nullable);
            let any = self.b.ty(Ty::Wildcard);
            let ty = if nullable {
                let option = self.b.ty(Ty::Name("Option".into()));
                self.b.ty(Ty::Apply {
                    function: option,
                    arguments: vec![any],
                })
            } else {
                any
            };
            fields.push(field(l, ty));
        }
        let input = self.b.ty(Ty::Record(fields));
        let output = self.b.ty(Ty::Wildcard);
        let ty = self.b.arrow(input, output);
        self.b.expr(Expr::Annot { expr: function, ty })
    }

    /// `Users.table`, as the module names the table.
    #[inline(never)]
    fn table(&mut self, t: usize) -> NodeId {
        let (written, at) = (self.cx.tables[t].written.clone(), self.cx.tables[t].at);
        self.b.at(at);
        let mut full = String::with_capacity(written.len() + 6);
        full.push_str(&written);
        full.push_str(".table");
        let name = self.b.expr(Expr::Name(full));
        self.b.at(self.cx.block.whole());
        name
    }

    /// The row: each result, in `Option` when it may be `NULL`.
    #[inline(never)]
    pub(super) fn row(&mut self, columns: &[Out]) -> NodeId {
        if columns.is_empty() {
            return self.name("Sql.Derive.nothing");
        }
        let whole = self.cx.block.whole();
        let mut fields = Vec::with_capacity(columns.len());
        for c in columns {
            let mut value = self.w(&c.w, whole);
            match &c.null {
                Null::NonNull => {}
                Null::Nullable => value = self.derive("maybe", &[value]),
                Null::Dynamic(_) => {
                    let proxy = self.null_proxy(&c.null);
                    value = self.ext("maybe_by", &[proxy, value]);
                }
            }
            fields.push(field(&c.label, value));
        }
        self.b.expr(Expr::Record(fields))
    }
}

fn push_usize(out: &mut String, mut n: usize) {
    let mut buf = [0u8; 20];
    let mut i = buf.len();
    loop {
        i -= 1;
        buf[i] = b'0' + u8::try_from(n % 10).expect("digit");
        n /= 10;
        if n == 0 {
            break;
        }
    }
    for &b in &buf[i..] {
        out.push(char::from(b));
    }
}

fn numbered_str(prefix: &str, n: usize) -> String {
    let mut s = String::with_capacity(prefix.len() + 4);
    s.push_str(prefix);
    push_usize(&mut s, n);
    s
}
