//! Typing witness terms (`W`) emitted into the phantom typing lambda.

use flick_plugin::{Expr, NodeId, Span, Ty};

use super::super::{CaptureRole, ProvidedTables, W};
use super::Emit;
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
        let dialect = self.dialect_proxy();
        let cap1 = self.name(&format!("c{capture}"));
        let check_dialect = self.apply("Sql.Derive.use_order_dialect", vec![dialect, cap1]);
        let prov = self.provided_tables(provided);
        let cap2 = self.name(&format!("c{capture}"));
        let check_tables = self.apply("Sql.Derive.use_order_tables", vec![prov, cap2]);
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
}
