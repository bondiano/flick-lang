//! The code of a checked query, `sql scope`, or `sql order`:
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
pub fn arena(cx: &mut Cx, query: &Query, declared: Option<&[String]>) -> Arena {
    let whole = cx.block.whole();
    let mut b = Builder::new(whole);
    let mut e = Emit { cx, b: &mut b };
    let root = e.template(query, declared);
    b.finish(root)
}

/// The arena of a `sql scope` block.
pub fn scope_arena(cx: &mut Cx, def: &ScopeDef) -> Arena {
    let whole = cx.block.whole();
    let mut b = Builder::new(whole);
    let mut e = Emit { cx, b: &mut b };
    let root = e.scope_expr(def);
    b.finish(root)
}

/// The arena of a `sql order` block.
pub fn order_arena(cx: &mut Cx, def: &OrderDef) -> Arena {
    let whole = cx.block.whole();
    let mut b = Builder::new(whole);
    let mut e = Emit { cx, b: &mut b };
    let root = e.order_expr(def);
    b.finish(root)
}

/// The arena of a `sql expr` block.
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
    fn name(&mut self, name: &str) -> NodeId {
        self.b.expr(Expr::Name(name.to_owned()))
    }

    fn apply(&mut self, function: &str, arguments: Vec<NodeId>) -> NodeId {
        let function = self.name(function);
        self.b.expr(Expr::Apply {
            function,
            arguments,
        })
    }

    fn text(&mut self, s: &str) -> NodeId {
        self.b.expr(Expr::Text(s.to_owned()))
    }

    /// `Sql.Derive.like px<n>`.
    fn like(&mut self, proxy: usize) -> NodeId {
        let px = self.name(&format!("px{proxy}"));
        self.apply("Sql.Derive.like", vec![px])
    }

    /// The method `method` of `Sql` on the type proxy `proxy` names.
    fn method(&mut self, method: &str, proxy: usize) -> NodeId {
        let like = self.like(proxy);
        self.apply(&format!("Sql.{method}"), vec![like])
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
            let cap = self.name(&format!("c{capture}"));
            proxy = self.apply("Sql.Derive.with_scope_tags", vec![proxy, cap]);
        }
        proxy
    }

    fn template(&mut self, query: &Query, declared: Option<&[String]>) -> NodeId {
        // every proxy of a result whose kind only its type says
        let outputs: Vec<Option<usize>> = (query.columns.iter())
            .map(|c| (c.form.is_none() && c.known.kind().is_none()).then(|| self.cx.proxy()))
            .collect();
        let dialect = self.dialect_proxy();
        let contract = self.contract_proxy(query);
        let typing = self.typing(query, declared, &outputs);
        let data = self.data(query, &outputs);
        let builder = if query.optional_update.is_some() {
            "Sql.Derive.query_opt"
        } else {
            "Sql.Derive.query"
        };
        let template = self.apply(builder, vec![dialect, contract, typing, data]);
        self.wrap_bindings(template)
    }

    fn scope_expr(&mut self, def: &ScopeDef) -> NodeId {
        let dialect = self.dialect_proxy();
        let mut tags = self.name("Sql.Derive.no_scope_tags");
        for &capture in &def.used_scopes {
            let cap = self.name(&format!("c{capture}"));
            tags = self.apply("Sql.Derive.add_scope_tags", vec![tags, cap]);
        }
        let typing = self.fragment_typing(&def.target, None);
        let data = self.scope_data(def);
        let builder = if def.has_joins {
            "Sql.Derive.scope_join"
        } else {
            "Sql.Derive.scope"
        };
        let expr = self.apply(builder, vec![dialect, tags, typing, data]);
        self.wrap_bindings(expr)
    }

    fn order_expr(&mut self, def: &OrderDef) -> NodeId {
        let typing = self.fragment_typing(&def.target, None);
        let data = self.order_data(def);
        let builder = match self.cx.dialect {
            Dialect::Postgres => "Sql.Derive.order_pg",
            Dialect::Sqlite => "Sql.Derive.order_sqlite",
        };
        let expr = self.apply(builder, vec![typing, data]);
        self.wrap_bindings(expr)
    }

    fn expr_fragment(&mut self, def: &ExprDef) -> NodeId {
        let dialect = self.dialect_proxy();
        let null = self.null_proxy(&def.null);
        let typing = self.fragment_typing(&def.target, Some(&def.w));
        let data = self.expr_data(def);
        let expr = self.apply("Sql.Derive.Ext.expr", vec![dialect, null, typing, data]);
        self.wrap_bindings(expr)
    }

    /// Bind all proxies, captures, and literals before `body`.
    fn wrap_bindings(&mut self, body: NodeId) -> NodeId {
        let mut bound: Vec<(String, NodeId)> = Vec::new();
        for n in 0..self.cx.proxies {
            let unit = self.b.expr(Expr::Unit);
            bound.push((format!("px{n}"), self.apply("Sql.Proxy", vec![unit])));
        }
        for k in 0..self.cx.captures.len() {
            let capture = &self.cx.captures[k];
            if capture.guard.is_none_or(|guard| guard == k) {
                bound.push((format!("c{k}"), self.hole(capture.inner)));
            }
        }
        for k in 0..self.cx.literals.len() {
            bound.push((format!("l{k}"), self.hole(self.cx.literals[k].at)));
        }
        self.bind(bound, body)
    }

    /// Each use of a guard refers to the same evaluated value, even if
    /// its column needs a different encoder.
    fn capture_name(&self, k: usize) -> String {
        format!("c{}", self.cx.captures[k].guard.unwrap_or(k))
    }

    /// Bind independent values together in evaluation order. Nesting a
    /// `with` per slot makes the depth of the serialized IR grow with
    /// the number of parameters in an otherwise flat query.
    fn bind(&mut self, bound: Vec<(String, NodeId)>, body: NodeId) -> NodeId {
        if bound.is_empty() {
            return body;
        }
        let (patterns, values): (Vec<_>, Vec<_>) = bound
            .into_iter()
            .map(|(name, value)| (self.b.pat(Pat::Var(name)), value))
            .unzip();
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
        self.apply("Sql.Derive.with", vec![value, lambda])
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
                            W::ExtCall("is_expr_of", vec![W::Raw(format!("c{k}"))]),
                            W::Raw(match self.cx.dialect {
                                Dialect::Postgres => "Sql.Derive.pg_dialect".into(),
                                Dialect::Sqlite => "Sql.Derive.sqlite_dialect".into(),
                            }),
                            W::Proxy(c.proxy),
                            W::Raw(format!("c{k}")),
                        ],
                    )),
                    c.span,
                ));
            }
        }
        for (k, l) in self.cx.literals.iter().enumerate() {
            checks.push(W::Call(
                "typed_by",
                vec![W::Proxy(l.proxy), W::Raw(format!("l{k}"))],
            ));
        }
    }

    fn bind_table_columns(&mut self, body: NodeId) -> NodeId {
        let tables: Vec<usize> = self.cx.vars.clone();
        let bound = (tables.iter().enumerate())
            .map(|(v, &t)| {
                let table = self.table(t);
                let columns = self.apply("Sql.Derive.columns", vec![table]);
                // its `_` tells an editor the table's columns, at its name
                self.b.at(self.cx.tables[t].at);
                let any = self.b.ty(Ty::Wildcard);
                let typed = self.b.expr(Expr::Annot {
                    expr: columns,
                    ty: any,
                });
                self.b.at(self.cx.block.whole());
                (format!("a{v}"), typed)
            })
            .collect();
        self.bind(bound, body)
    }

    /// Phantom typing lambda `(tables -> Unit)` for `sql scope` / `sql order`,
    /// or `(tables -> t)` for `sql expr`.
    fn fragment_typing(&mut self, target: &FragmentTarget, result: Option<&W>) -> NodeId {
        let mut checks = mem::take(&mut self.cx.checks);
        self.push_value_checks(&mut checks);
        let whole = self.cx.block.whole();
        let mut check_nodes: Vec<NodeId> = Vec::new();
        if let FragmentTarget::Concrete(entries) = target {
            for (alias, var, table) in entries {
                let req = self.name("req");
                let req_field = self.b.expr(Expr::Get {
                    record: req,
                    label: alias.clone(),
                });
                let row = self.row_record(*var, *table);
                check_nodes.push(self.apply("Sql.Derive.equal", vec![req_field, row]));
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
        check_nodes.extend(checks.iter().map(|w| self.w(w, whole)));
        let checks = self.b.expr(Expr::Items(check_nodes));
        let out_node = match result {
            Some(w) => self.w(w, whole),
            None => self.b.expr(Expr::Unit),
        };
        let checked = self.apply("Sql.Derive.checked", vec![checks, out_node]);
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
        let param = self.b.pat(Pat::Var(param_name.into()));
        let function = self.b.expr(Expr::Lambda {
            params: vec![param],
            body,
        });
        let input = if matches!(target, FragmentTarget::Poly) && has_spliced {
            self.b.ty(Ty::Wildcard)
        } else {
            let fields = labels
                .iter()
                .map(|l| {
                    let any = self.b.ty(Ty::Wildcard);
                    field(l, any)
                })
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
        let checks: Vec<NodeId> = checks.iter().map(|w| self.w(w, whole)).collect();
        let checks = self.b.expr(Expr::Items(checks));
        let row = self.row(&query.columns);
        let checked = self.apply("Sql.Derive.checked", vec![checks, row]);
        let body = self.bind_table_columns(checked);
        let p = self.b.pat(Pat::Var("p".into()));
        let function = self.b.expr(Expr::Lambda {
            params: vec![p],
            body,
        });
        // the parameters: those the signature declares, or those used
        let labels: Vec<String> = declared.map_or_else(
            || self.cx.params.iter().map(|p| p.name.clone()).collect(),
            <[String]>::to_vec,
        );
        let fields = (labels.iter())
            .map(|l| {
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
                field(l, ty)
            })
            .collect();
        let input = self.b.ty(Ty::Record(fields));
        let output = self.b.ty(Ty::Wildcard);
        let ty = self.b.arrow(input, output);
        self.b.expr(Expr::Annot { expr: function, ty })
    }

    /// `Users.table`, as the module names the table.
    fn table(&mut self, t: usize) -> NodeId {
        let (written, at) = (self.cx.tables[t].written.clone(), self.cx.tables[t].at);
        self.b.at(at);
        let name = self.name(&format!("{written}.table"));
        self.b.at(self.cx.block.whole());
        name
    }

    /// The row: each result, in `Option` when it may be `NULL`.
    pub(super) fn row(&mut self, columns: &[Out]) -> NodeId {
        if columns.is_empty() {
            return self.name("Sql.Derive.nothing");
        }
        let fields = (columns.iter())
            .map(|c| {
                let whole = self.cx.block.whole();
                let mut value = self.w(&c.w, whole);
                match &c.null {
                    Null::NonNull => {}
                    Null::Nullable => {
                        value = self.apply("Sql.Derive.maybe", vec![value]);
                    }
                    Null::Dynamic(_) => {
                        let proxy = self.null_proxy(&c.null);
                        value = self.apply("Sql.Derive.Ext.maybe_by", vec![proxy, value]);
                    }
                }
                field(&c.label, value)
            })
            .collect();
        self.b.expr(Expr::Record(fields))
    }
}
