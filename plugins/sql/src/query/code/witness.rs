//! Typing witness terms (`W`) emitted into the phantom typing lambda.

use flick_plugin::{Expr, NodeId, Span, Ty};

use super::super::cte::CteColumns;
use super::super::null::{Null, NullAtom};
use super::super::{CaptureRole, ProvidedAlias, ProvidedTables, W};
use super::{Emit, field};
use crate::dialect::Dialect;

impl Emit<'_, '_, '_> {
    /// The term of `w`, its nodes at `at` unless a part says where it is.
    #[inline(never)]
    pub(super) fn w(&mut self, w: &W, at: Span) -> NodeId {
        let node = match w {
            W::At(inner, span) => return self.w(inner, *span),
            W::Column(var, column) => {
                self.b.at(at);
                let alias = self.numbered("a", *var);
                let get = self.get(alias, column);
                self.derive("value", &[get])
            }
            W::PolyColumn(column) => {
                self.b.at(at);
                let row = self.name("row");
                let get = self.get(row, column);
                self.derive("value", &[get])
            }
            W::PolyNullable(column) => {
                self.b.at(at);
                let row = self.name("row");
                let get = self.get(row, column);
                self.derive("nullable_column", &[get])
            }
            W::UseScope {
                pred_only,
                provided,
                capture,
            } => self.use_scope_w(at, *pred_only, provided, *capture),
            W::UseOrder { provided, capture } => self.use_order_w(at, provided, *capture),
            W::FnDialect(_)
            | W::FnCall { .. }
            | W::SpliceExpr { .. }
            | W::UseExpr { .. }
            | W::ExprBase(_)
            | W::MaybeBy(..)
            | W::RequireNullable(_)
            | W::CteTemplate(_)
            | W::CteColBase(..) => self.w_ext(w, at),
            W::Param(i) => self.param_w(at, *i),
            W::Capture(k) => self.capture_w(at, *k),
            W::Literal(k) => {
                self.b.at(at);
                self.numbered("l", *k)
            }
            W::Boolean(v) => {
                self.b.at(at);
                self.b.expr(Expr::Boolean(*v))
            }
            W::Call(name, args) => {
                let built: Vec<NodeId> = args.iter().map(|a| self.w(a, at)).collect();
                self.b.at(at);
                self.derive(name, &built)
            }
            W::ExtCall(name, args) => {
                let built: Vec<NodeId> = args.iter().map(|a| self.w(a, at)).collect();
                self.b.at(at);
                self.ext(name, &built)
            }
            W::Num(name, proxy, inner) => {
                let inner = self.w(inner, at);
                self.b.at(at);
                let px = self.numbered("px", *proxy);
                self.derive(name, &[px, inner])
            }
            W::Fact(inner, span) => {
                let inner = self.w(inner, at);
                self.b.at(*span);
                let any = self.b.ty(Ty::Wildcard);
                self.b.at(at);
                self.b.expr(Expr::Annot {
                    expr: inner,
                    ty: any,
                })
            }
            W::Proxy(n) => {
                self.b.at(at);
                self.numbered("px", *n)
            }
            W::Raw(name) => {
                self.b.at(at);
                self.name(name)
            }
            W::Unit | W::Error => {
                self.b.at(at);
                self.b.expr(Expr::Unit)
            }
        };
        self.b.at(self.cx.block.whole());
        node
    }

    #[inline(never)]
    fn w_ext(&mut self, w: &W, at: Span) -> NodeId {
        match w {
            W::FnDialect(k) => {
                self.b.at(at);
                let dialect = self.dialect_proxy();
                let cap = self.numbered("c", *k);
                self.ext("fn_dialect", &[dialect, cap])
            }
            W::FnCall { capture, args } => {
                let arg_node = match args.as_slice() {
                    [] => {
                        self.b.at(at);
                        self.b.expr(Expr::Unit)
                    }
                    [one] => self.w(one, at),
                    many => {
                        let elems: Vec<NodeId> = many.iter().map(|a| self.w(a, at)).collect();
                        self.b.at(at);
                        self.b.expr(Expr::Tuple(elems))
                    }
                };
                self.b.at(at);
                let cap = self.numbered("c", *capture);
                self.ext("fn_call", &[cap, arg_node])
            }
            W::SpliceExpr { provided, capture } => {
                self.b.at(at);
                let cap_flag = self.numbered("c", *capture);
                let flag = self.ext("is_expr_of", &[cap_flag]);
                let dialect = self.dialect_proxy();
                let prov = self.provided_tables(provided);
                let cap = self.numbered("c", *capture);
                self.ext("check_splice_expr", &[flag, dialect, prov, cap])
            }
            W::UseExpr { provided, capture } => self.use_expr_w(at, provided, *capture),
            W::ExprBase(k) => {
                self.b.at(at);
                let cap = self.numbered("c", *k);
                self.ext("expr_base_of", &[cap])
            }
            W::MaybeBy(null, inner) => {
                let inner_node = self.w(inner, at);
                self.b.at(at);
                let proxy = self.null_proxy(null);
                self.ext("maybe_by", &[proxy, inner_node])
            }
            W::RequireNullable(null) => {
                self.b.at(at);
                let proxy = self.null_proxy(null);
                self.ext("require_nullable", &[proxy])
            }
            W::CteTemplate(k) => {
                self.b.at(at);
                let dialect = self.dialect_proxy();
                let cap = self.numbered("c", *k);
                self.ext("subquery_dialect", &[dialect, cap])
            }
            W::CteColBase(k, col) => {
                self.b.at(at);
                let dialect = self.dialect_proxy();
                let cap = self.numbered("c", *k);
                let row = self.ext("subquery_dialect", &[dialect, cap]);
                let get = self.get(row, col);
                self.ext("expr_base_of", &[get])
            }
            _ => unreachable!("non-ext witness routed to w_ext"),
        }
    }

    #[inline(never)]
    fn use_scope_w(
        &mut self,
        at: Span,
        pred_only: bool,
        provided: &ProvidedTables,
        capture: usize,
    ) -> NodeId {
        self.b.at(at);
        let dialect = self.dialect_proxy();
        let cap1 = self.numbered("c", capture);
        let check_dialect = self.derive("use_scope_dialect", &[dialect, cap1]);
        let prov = self.provided_tables(provided);
        let cap2 = self.numbered("c", capture);
        let check_tables = self.derive("use_scope_tables", &[prov, cap2]);
        let mut checks = vec![check_dialect, check_tables];
        if pred_only {
            let cap3 = self.numbered("c", capture);
            checks.push(self.derive("use_scope_pred", &[cap3]));
        }
        let list = self.b.expr(Expr::Items(checks));
        let ok = self.b.expr(Expr::Boolean(true));
        self.derive("checked", &[list, ok])
    }

    #[inline(never)]
    fn use_order_w(&mut self, at: Span, provided: &ProvidedTables, capture: usize) -> NodeId {
        self.b.at(at);
        let cap_flag = self.numbered("c", capture);
        let flag = self.ext("is_order_of", &[cap_flag]);
        let dialect = self.dialect_proxy();
        let prov = self.provided_tables(provided);
        let cap = self.numbered("c", capture);
        self.ext("check_order_splice", &[flag, dialect, prov, cap])
    }

    #[inline(never)]
    fn use_expr_w(&mut self, at: Span, provided: &ProvidedTables, capture: usize) -> NodeId {
        self.b.at(at);
        let dialect = self.dialect_proxy();
        let cap1 = self.numbered("c", capture);
        let check_dialect = self.ext("use_expr_dialect", &[dialect, cap1]);
        let prov = self.provided_tables(provided);
        let cap2 = self.numbered("c", capture);
        let check_tables = self.ext("use_expr_tables", &[prov, cap2]);
        let list = self.items(&[check_dialect, check_tables]);
        let ok = self.b.expr(Expr::Boolean(true));
        self.derive("checked", &[list, ok])
    }

    #[inline(never)]
    fn param_w(&mut self, at: Span, i: usize) -> NodeId {
        let p = &self.cx.params[i];
        let (name, nullable) = (p.name.clone(), p.nullable);
        self.b.at(at);
        let record = self.name("p");
        let get = self.get(record, &name);
        let any = self.b.ty(Ty::Wildcard);
        let typed = self.b.expr(Expr::Annot { expr: get, ty: any });
        if nullable {
            self.derive("inner", &[typed])
        } else {
            typed
        }
    }

    #[inline(never)]
    fn capture_w(&mut self, at: Span, k: usize) -> NodeId {
        let c = &self.cx.captures[k];
        let direct = c.role == CaptureRole::List
            || c.form.as_ref().is_some_and(|f| f.is_via() || f.is_poly());
        let proxy = c.proxy;
        let guarded = c.guard.is_some() && c.form.is_some();
        self.b.at(at);
        let var = self.name(&self.capture_name(k));
        if guarded {
            self.derive("inner", &[var])
        } else if direct {
            var
        } else {
            let px = self.numbered("px", proxy);
            let param = match self.cx.dialect {
                Dialect::Postgres => "param",
                Dialect::Sqlite => "sqlite_param",
            };
            self.derive(param, &[px, var])
        }
    }

    /// Emit the `Sql.Derive.Ext.NullProxy` expression for `null`.
    #[inline(never)]
    pub(super) fn null_proxy(&mut self, null: &Null) -> NodeId {
        match null {
            Null::NonNull => self.name("Sql.Derive.Ext.non_null_proxy"),
            Null::Nullable => self.name("Sql.Derive.Ext.nullable_proxy"),
            Null::Dynamic(atoms) => {
                let mut iter = atoms.iter();
                let Some(first) = iter.next() else {
                    return self.name("Sql.Derive.Ext.non_null_proxy");
                };
                let mut acc = self.null_atom_proxy(first);
                for atom in iter {
                    let next = self.null_atom_proxy(atom);
                    acc = self.ext("join_null_proxy", &[acc, next]);
                }
                acc
            }
        }
    }

    fn null_atom_proxy(&mut self, atom: &NullAtom) -> NodeId {
        match atom {
            NullAtom::Fn(k) => {
                let cap = self.numbered("c", *k);
                self.ext("fn_null", &[cap])
            }
            NullAtom::Expr(k) => {
                let cap = self.numbered("c", *k);
                self.ext("expr_null_of", &[cap])
            }
            NullAtom::CteCol(k, col) => {
                let dialect = self.dialect_proxy();
                let cap = self.numbered("c", *k);
                let r_var = self.name("r");
                let get = self.get(r_var, col);
                let proj = self.lambda1("r", get);
                self.ext("subquery_col_null", &[dialect, cap, proj])
            }
            NullAtom::Meet(a, b) => {
                let pa = self.null_proxy(a);
                let pb = self.null_proxy(b);
                self.ext("meet_null_proxy", &[pa, pb])
            }
        }
    }

    /// Construct a record value of the exact row type of table `table` using `a{var}`.
    #[inline(never)]
    pub(super) fn row_record(&mut self, var: usize, table: usize) -> NodeId {
        let cols: Vec<(String, bool)> = self
            .cx
            .columns(table)
            .iter()
            .map(|c| (c.name.clone(), c.nullable))
            .collect();
        let mut fields = Vec::with_capacity(cols.len());
        for (name, nullable) in cols {
            let alias = self.numbered("a", var);
            let get = self.get(alias, &name);
            let mut val = self.derive("value", &[get]);
            if nullable {
                val = self.derive("maybe", &[val]);
            }
            fields.push(field(&name, val));
        }
        self.b.expr(Expr::Record(fields))
    }

    #[inline(never)]
    pub(super) fn provided_tables(&mut self, provided: &ProvidedTables) -> NodeId {
        match provided {
            ProvidedTables::Poly => self.name("row"),
            ProvidedTables::Columns(var) => self.numbered("a", *var),
            ProvidedTables::SingleTable { var, alias, table } => {
                let cols = self.numbered("a", *var);
                let row = self.row_record(*var, *table);
                let alias_rec = self.record(&[(alias, row)]);
                self.derive("overlay_tables", &[cols, alias_rec])
            }
            ProvidedTables::Aliases(entries) => {
                let mut fields = Vec::with_capacity(entries.len());
                for entry in entries {
                    let (alias, row) = match entry {
                        ProvidedAlias::Table(alias, var, table) => {
                            (alias.as_str(), self.row_record(*var, *table))
                        }
                        ProvidedAlias::Cte(alias, cte_idx) => {
                            (alias.as_str(), self.cte_row_record(*cte_idx))
                        }
                    };
                    fields.push(field(alias, row));
                }
                self.b.expr(Expr::Record(fields))
            }
        }
    }

    fn cte_row_record(&mut self, cte_idx: usize) -> NodeId {
        match self.cx.ctes[cte_idx].columns.clone() {
            CteColumns::Known(cols) => self.row(&cols),
            CteColumns::Template(cap_k) => {
                let dialect = self.dialect_proxy();
                let cap = self.numbered("c", cap_k);
                self.ext("subquery_dialect", &[dialect, cap])
            }
        }
    }
}
