//! Typing witness terms (`W`) emitted into the phantom typing lambda.

use flick_plugin::{Expr, NodeId, Pat, Span, Ty};

use super::super::cte::CteColumns;
use super::super::null::{Null, NullAtom};
use super::super::{CaptureRole, ProvidedAlias, ProvidedTables, W};
use super::{Emit, field};
use crate::dialect::Dialect;

impl Emit<'_, '_, '_> {
    /// The term of `w`, its nodes at `at` unless a part says where it is.
    pub(super) fn w(&mut self, w: &W, at: Span) -> NodeId {
        let node = match w {
            W::At(inner, span) => return self.w(inner, *span),
            W::Column(var, column) => {
                self.b.at(at);
                let alias = self.name(&format!("a{var}"));
                let get = self.b.expr(Expr::Get {
                    record: alias,
                    label: column.clone(),
                });
                self.apply("Sql.Derive.value", vec![get])
            }
            W::PolyColumn(column) => {
                self.b.at(at);
                let row = self.name("row");
                let get = self.b.expr(Expr::Get {
                    record: row,
                    label: column.clone(),
                });
                self.apply("Sql.Derive.value", vec![get])
            }
            W::PolyNullable(column) => {
                self.b.at(at);
                let row = self.name("row");
                let get = self.b.expr(Expr::Get {
                    record: row,
                    label: column.clone(),
                });
                self.apply("Sql.Derive.nullable_column", vec![get])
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
                self.name(&format!("l{k}"))
            }
            W::Boolean(v) => {
                self.b.at(at);
                self.b.expr(Expr::Boolean(*v))
            }
            W::Call(name, args) => {
                let args = args.iter().map(|a| self.w(a, at)).collect();
                self.b.at(at);
                self.apply(&format!("Sql.Derive.{name}"), args)
            }
            W::ExtCall(name, args) => {
                let args = args.iter().map(|a| self.w(a, at)).collect();
                self.b.at(at);
                self.apply(&format!("Sql.Derive.Ext.{name}"), args)
            }
            W::Num(name, proxy, inner) => {
                let inner = self.w(inner, at);
                self.b.at(at);
                let px = self.name(&format!("px{proxy}"));
                self.apply(&format!("Sql.Derive.{name}"), vec![px, inner])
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
                self.name(&format!("px{n}"))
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

    fn w_ext(&mut self, w: &W, at: Span) -> NodeId {
        match w {
            W::FnDialect(k) => {
                self.b.at(at);
                let dialect = self.dialect_proxy();
                let cap = self.name(&format!("c{k}"));
                self.apply("Sql.Derive.Ext.fn_dialect", vec![dialect, cap])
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
                let cap = self.name(&format!("c{capture}"));
                self.apply("Sql.Derive.Ext.fn_call", vec![cap, arg_node])
            }
            W::SpliceExpr { provided, capture } => {
                self.b.at(at);
                let cap_flag = self.name(&format!("c{capture}"));
                let flag = self.apply("Sql.Derive.Ext.is_expr_of", vec![cap_flag]);
                let dialect = self.dialect_proxy();
                let prov = self.provided_tables(provided);
                let cap = self.name(&format!("c{capture}"));
                self.apply(
                    "Sql.Derive.Ext.check_splice_expr",
                    vec![flag, dialect, prov, cap],
                )
            }
            W::UseExpr { provided, capture } => self.use_expr_w(at, provided, *capture),
            W::ExprBase(k) => {
                self.b.at(at);
                let cap = self.name(&format!("c{k}"));
                self.apply("Sql.Derive.Ext.expr_base_of", vec![cap])
            }
            W::MaybeBy(null, inner) => {
                let inner_node = self.w(inner, at);
                self.b.at(at);
                let proxy = self.null_proxy(null);
                self.apply("Sql.Derive.Ext.maybe_by", vec![proxy, inner_node])
            }
            W::RequireNullable(null) => {
                self.b.at(at);
                let proxy = self.null_proxy(null);
                self.apply("Sql.Derive.Ext.require_nullable", vec![proxy])
            }
            W::CteTemplate(k) => {
                self.b.at(at);
                let dialect = self.dialect_proxy();
                let cap = self.name(&format!("c{k}"));
                self.apply("Sql.Derive.Ext.subquery_dialect", vec![dialect, cap])
            }
            W::CteColBase(k, col) => {
                self.b.at(at);
                let dialect = self.dialect_proxy();
                let cap = self.name(&format!("c{k}"));
                let row = self.apply("Sql.Derive.Ext.subquery_dialect", vec![dialect, cap]);
                let get = self.b.expr(Expr::Get {
                    record: row,
                    label: col.clone(),
                });
                self.apply("Sql.Derive.Ext.expr_base_of", vec![get])
            }
            _ => unreachable!("non-ext witness routed to w_ext"),
        }
    }

    fn use_scope_w(
        &mut self,
        at: Span,
        pred_only: bool,
        provided: &ProvidedTables,
        capture: usize,
    ) -> NodeId {
        self.b.at(at);
        let dialect = self.dialect_proxy();
        let cap1 = self.name(&format!("c{capture}"));
        let check_dialect = self.apply("Sql.Derive.use_scope_dialect", vec![dialect, cap1]);
        let prov = self.provided_tables(provided);
        let cap2 = self.name(&format!("c{capture}"));
        let check_tables = self.apply("Sql.Derive.use_scope_tables", vec![prov, cap2]);
        let mut checks = vec![check_dialect, check_tables];
        if pred_only {
            let cap3 = self.name(&format!("c{capture}"));
            checks.push(self.apply("Sql.Derive.use_scope_pred", vec![cap3]));
        }
        let list = self.b.expr(Expr::Items(checks));
        let ok = self.b.expr(Expr::Boolean(true));
        self.apply("Sql.Derive.checked", vec![list, ok])
    }

    fn use_order_w(&mut self, at: Span, provided: &ProvidedTables, capture: usize) -> NodeId {
        self.b.at(at);
        let cap_flag = self.name(&format!("c{capture}"));
        let flag = self.apply("Sql.Derive.Ext.is_order_of", vec![cap_flag]);
        let dialect = self.dialect_proxy();
        let prov = self.provided_tables(provided);
        let cap = self.name(&format!("c{capture}"));
        self.apply(
            "Sql.Derive.Ext.check_order_splice",
            vec![flag, dialect, prov, cap],
        )
    }

    fn use_expr_w(&mut self, at: Span, provided: &ProvidedTables, capture: usize) -> NodeId {
        self.b.at(at);
        let dialect = self.dialect_proxy();
        let cap1 = self.name(&format!("c{capture}"));
        let check_dialect = self.apply("Sql.Derive.Ext.use_expr_dialect", vec![dialect, cap1]);
        let prov = self.provided_tables(provided);
        let cap2 = self.name(&format!("c{capture}"));
        let check_tables = self.apply("Sql.Derive.Ext.use_expr_tables", vec![prov, cap2]);
        let list = self.b.expr(Expr::Items(vec![check_dialect, check_tables]));
        let ok = self.b.expr(Expr::Boolean(true));
        self.apply("Sql.Derive.checked", vec![list, ok])
    }

    fn param_w(&mut self, at: Span, i: usize) -> NodeId {
        let p = &self.cx.params[i];
        let (name, nullable) = (p.name.clone(), p.nullable);
        self.b.at(at);
        let record = self.name("p");
        let get = self.b.expr(Expr::Get {
            record,
            label: name,
        });
        // its `_` tells an editor the parameter's type, at its name
        let any = self.b.ty(Ty::Wildcard);
        let typed = self.b.expr(Expr::Annot { expr: get, ty: any });
        if nullable {
            self.apply("Sql.Derive.inner", vec![typed])
        } else {
            typed
        }
    }

    fn capture_w(&mut self, at: Span, k: usize) -> NodeId {
        let c = &self.cx.captures[k];
        let direct = c.role == CaptureRole::List
            || c.form.as_ref().is_some_and(|f| f.is_via() || f.is_poly());
        let proxy = c.proxy;
        let guarded = c.guard.is_some() && c.form.is_some();
        self.b.at(at);
        let var = self.name(&self.capture_name(k));
        if guarded {
            self.apply("Sql.Derive.inner", vec![var])
        } else if direct {
            var
        } else {
            let px = self.name(&format!("px{proxy}"));
            let param = match self.cx.dialect {
                Dialect::Postgres => "Sql.Derive.param",
                Dialect::Sqlite => "Sql.Derive.sqlite_param",
            };
            self.apply(param, vec![px, var])
        }
    }

    /// Emit the `Sql.Derive.Ext.NullProxy` expression for `null`.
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
                    acc = self.apply("Sql.Derive.Ext.join_null_proxy", vec![acc, next]);
                }
                acc
            }
        }
    }

    fn null_atom_proxy(&mut self, atom: &NullAtom) -> NodeId {
        match atom {
            NullAtom::Fn(k) => {
                let cap = self.name(&format!("c{k}"));
                self.apply("Sql.Derive.Ext.fn_null", vec![cap])
            }
            NullAtom::Expr(k) => {
                let cap = self.name(&format!("c{k}"));
                self.apply("Sql.Derive.Ext.expr_null_of", vec![cap])
            }
            NullAtom::CteCol(k, col) => {
                let dialect = self.dialect_proxy();
                let cap = self.name(&format!("c{k}"));
                let r_pat = self.b.pat(Pat::Var("r".into()));
                let r_var = self.name("r");
                let get = self.b.expr(Expr::Get {
                    record: r_var,
                    label: col.clone(),
                });
                let proj = self.b.expr(Expr::Lambda {
                    params: vec![r_pat],
                    body: get,
                });
                self.apply("Sql.Derive.Ext.subquery_col_null", vec![dialect, cap, proj])
            }
            NullAtom::Meet(a, b) => {
                let pa = self.null_proxy(a);
                let pb = self.null_proxy(b);
                self.apply("Sql.Derive.Ext.meet_null_proxy", vec![pa, pb])
            }
        }
    }

    /// Construct a record value of the exact row type of table `table` using `a{var}`.
    pub(super) fn row_record(&mut self, var: usize, table: usize) -> NodeId {
        let cols: Vec<(String, bool)> = self
            .cx
            .columns(table)
            .iter()
            .map(|c| (c.name.clone(), c.nullable))
            .collect();
        let fields = cols
            .into_iter()
            .map(|(name, nullable)| {
                let alias = self.name(&format!("a{var}"));
                let get = self.b.expr(Expr::Get {
                    record: alias,
                    label: name.clone(),
                });
                let mut val = self.apply("Sql.Derive.value", vec![get]);
                if nullable {
                    val = self.apply("Sql.Derive.maybe", vec![val]);
                }
                field(&name, val)
            })
            .collect();
        self.b.expr(Expr::Record(fields))
    }

    pub(super) fn provided_tables(&mut self, provided: &ProvidedTables) -> NodeId {
        match provided {
            ProvidedTables::Poly => self.name("row"),
            ProvidedTables::Columns(var) => self.name(&format!("a{var}")),
            ProvidedTables::SingleTable { var, alias, table } => {
                let cols = self.name(&format!("a{var}"));
                let row = self.row_record(*var, *table);
                let alias_rec = self.b.expr(Expr::Record(vec![field(alias, row)]));
                self.apply("Sql.Derive.overlay_tables", vec![cols, alias_rec])
            }
            ProvidedTables::Aliases(entries) => {
                let fields = entries
                    .iter()
                    .map(|entry| match entry {
                        ProvidedAlias::Table(alias, var, table) => {
                            let row = self.row_record(*var, *table);
                            field(alias, row)
                        }
                        ProvidedAlias::Cte(alias, cte_idx) => {
                            let row = self.cte_row_record(*cte_idx);
                            field(alias, row)
                        }
                    })
                    .collect();
                self.b.expr(Expr::Record(fields))
            }
        }
    }

    fn cte_row_record(&mut self, cte_idx: usize) -> NodeId {
        match self.cx.ctes[cte_idx].columns.clone() {
            CteColumns::Known(cols) => self.row(&cols),
            CteColumns::Template(cap_k) => {
                let dialect = self.dialect_proxy();
                let cap = self.name(&format!("c{cap_k}"));
                self.apply("Sql.Derive.Ext.subquery_dialect", vec![dialect, cap])
            }
        }
    }
}
