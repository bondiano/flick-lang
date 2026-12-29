//! Dynamic `Sql.Derive.Part` list builders for optional clauses, scopes,
//! dynamic `ORDER BY`, three-state filters, and partial `UPDATE` setters.

use flick_plugin::{Expr, NodeId, Pat};

use super::super::text::{BoundTarget, Piece, quote};
use super::super::{At, CaptureRole, Sql};
use super::Emit;
use crate::dialect::Dialect;

impl Emit<'_, '_, '_> {
    fn bound_args(&mut self, bound: &BoundTarget, capture: usize) -> Vec<NodeId> {
        let alias = self.text(&bound.alias);
        let table = u32::try_from(bound.table).expect("a query reads fewer than 2^32 tables");
        let table = self.b.expr(Expr::Number(f64::from(table)));
        let via = self.via_lookup(bound.table);
        let cap = self.name(&format!("c{capture}"));
        let erased = self.apply("Sql.Derive.erase", vec![cap]);
        vec![alias, table, via, erased]
    }

    fn concat_lists(&mut self, lists: Vec<NodeId>) -> NodeId {
        match lists[..] {
            [] => self.b.expr(Expr::Items(vec![])),
            [one] => one,
            _ => self.b.expr(Expr::Concat(lists)),
        }
    }

    /// Build a `List (List Part)` from predicates (regular conditions and spliced scopes).
    pub(super) fn predicate_lists(&mut self, conditions: &[Sql]) -> NodeId {
        let mut chunks: Vec<NodeId> = Vec::new();
        for cond in conditions {
            if let [Piece::ScopePreds { capture, bound }] = &cond.0[..] {
                let expr = self.scope_or_order_call(
                    bound.as_ref(),
                    *capture,
                    "Sql.Derive.scope_predicates_bound",
                    "Sql.Derive.scope_predicates",
                );
                chunks.push(expr);
            } else {
                let parts = self.parts(cond);
                chunks.push(self.b.expr(Expr::Items(vec![parts])));
            }
        }
        self.concat_lists(chunks)
    }

    /// Build a `List (List Part)` from order items (static items and spliced
    /// `Sql.Order` or `Sql.Expr` captures).
    pub(super) fn order_lists(&mut self, items: &[Sql]) -> NodeId {
        let mut chunks: Vec<NodeId> = Vec::new();
        for item in items {
            if let [Piece::OrderItems { capture, bound }] = &item.0[..] {
                let expr = self.order_splice_call(*capture, bound.as_ref());
                chunks.push(expr);
            } else {
                let parts = self.parts(item);
                chunks.push(self.b.expr(Expr::Items(vec![parts])));
            }
        }
        self.concat_lists(chunks)
    }

    fn order_splice_call(&mut self, capture: usize, bound: Option<&BoundTarget>) -> NodeId {
        let on_order = self.raw_fragment_lambda(
            bound,
            "Sql.Derive.order_items_bound",
            "Sql.Derive.order_items",
        );
        let on_expr = self.raw_fragment_lambda(
            bound,
            "Sql.Derive.Ext.expr_parts_bound",
            "Sql.Derive.Ext.expr_parts",
        );
        let handlers = self.b.expr(Expr::Tuple(vec![on_order, on_expr]));
        self.b.at(self.cx.captures[capture].span);
        let cap_flag = self.name(&format!("c{capture}"));
        let flag = self.apply("Sql.Derive.Ext.is_order_of", vec![cap_flag]);
        let cap = self.name(&format!("c{capture}"));
        let res = self.apply(
            "Sql.Derive.Ext.render_order_splice",
            vec![flag, handlers, cap],
        );
        self.b.at(self.cx.block.whole());
        res
    }

    fn raw_fragment_lambda(
        &mut self,
        bound: Option<&BoundTarget>,
        bound_fn: &str,
        plain_fn: &str,
    ) -> NodeId {
        let raw_pat = self.b.pat(Pat::Var("raw".into()));
        let body = if let Some(b) = bound {
            let alias = self.text(&b.alias);
            let table = u32::try_from(b.table).expect("a query reads fewer than 2^32 tables");
            let table = self.b.expr(Expr::Number(f64::from(table)));
            let via = self.via_lookup(b.table);
            let raw = self.name("raw");
            self.apply(bound_fn, vec![alias, table, via, raw])
        } else {
            let raw = self.name("raw");
            self.apply(plain_fn, vec![raw])
        };
        self.b.expr(Expr::Lambda {
            params: vec![raw_pat],
            body,
        })
    }

    fn scope_or_order_call(
        &mut self,
        bound: Option<&BoundTarget>,
        capture: usize,
        bound_fn: &str,
        plain_fn: &str,
    ) -> NodeId {
        if let Some(b) = bound {
            let args = self.bound_args(b, capture);
            self.apply(bound_fn, args)
        } else {
            let cap = self.name(&format!("c{capture}"));
            let erased = self.apply("Sql.Derive.erase", vec![cap]);
            self.apply(plain_fn, vec![erased])
        }
    }

    /// Build a single `Values slot (fun ctx -> [slot_value(v)])` node.
    fn unwrapped_slot_part(&mut self, slot: usize, var_name: &str) -> NodeId {
        let at = self.cx.slots[slot];
        let val = self.slot_value(at, true, Some(var_name));
        let list = self.b.expr(Expr::Items(vec![val]));
        let ctx_pat = self.b.pat(Pat::Var("ctx".into()));
        let make = self.b.expr(Expr::Lambda {
            params: vec![ctx_pat],
            body: list,
        });
        let idx = u32::try_from(slot).expect("a query has fewer than 2^32 slots");
        let index = self.b.expr(Expr::Number(f64::from(idx)));
        self.apply("Sql.Derive.Values", vec![index, make])
    }

    /// Keep a slot together with its values until the active clauses are
    /// known. No SQL string is parsed or searched for placeholder markers.
    pub(super) fn parts(&mut self, sql: &Sql) -> NodeId {
        let parts: Vec<NodeId> = sql.0.iter().map(|piece| self.piece_parts(piece)).collect();
        self.concat_lists(parts)
    }

    fn piece_parts(&mut self, piece: &Piece) -> NodeId {
        match piece {
            Piece::When(k, body) => {
                let body = self.parts(body);
                self.b.at(self.cx.captures[*k].span);
                let guard = self.name(&format!("c{k}"));
                let included = self.apply("Sql.Derive.optional", vec![guard, body]);
                self.b.at(self.cx.block.whole());
                included
            }
            Piece::WhenBool(k, body) => {
                let body = self.parts(body);
                self.b.at(self.cx.captures[*k].span);
                let guard = self.name(&format!("c{k}"));
                let included = self.apply("Sql.Derive.when_true", vec![guard, body]);
                self.b.at(self.cx.block.whole());
                included
            }
            Piece::FilterThree {
                capture,
                column,
                slot,
            } => self.filter_three_part(*capture, column, *slot),
            Piece::SetOpt {
                capture,
                column,
                slot,
            } => self.set_opt_part(*capture, column, *slot),
            Piece::SetPatch {
                capture,
                column,
                slot,
            } => self.set_patch_part(*capture, column, *slot),
            Piece::ScopeJoins { capture, bound } => self.scope_or_order_call(
                bound.as_ref(),
                *capture,
                "Sql.Derive.scope_joins_bound",
                "Sql.Derive.scope_joins",
            ),
            Piece::ScopePreds { .. } | Piece::OrderItems { .. } => {
                unreachable!("scope preds and order items live inside Where/OrderBy")
            }
            Piece::FnCall { capture, args } => self.fn_call_parts(*capture, args),
            Piece::SpliceExpr {
                capture,
                slot,
                bound,
            } => self.splice_expr_parts(*capture, *slot, bound.as_ref()),
            Piece::ExprOnly { capture, bound } => self.scope_or_order_call(
                bound.as_ref(),
                *capture,
                "Sql.Derive.Ext.expr_parts_bound",
                "Sql.Derive.Ext.expr_parts",
            ),
            Piece::WindowSpec {
                partition,
                order,
                frame,
            } => self.window_spec_parts(partition, order, frame),
            Piece::Where(conditions) => {
                let items = self.predicate_lists(conditions);
                self.apply("Sql.Derive.filters", vec![items])
            }
            Piece::WhereSafe(conditions) => {
                let items = self.predicate_lists(conditions);
                self.apply("Sql.Derive.filters_safe", vec![items])
            }
            Piece::OrderBy(entries) => {
                let items = self.order_lists(entries);
                self.apply("Sql.Derive.orders", vec![items])
            }
            Piece::Sets(entries) => {
                let list: Vec<NodeId> = entries.iter().map(|s| self.parts(s)).collect();
                let items = self.b.expr(Expr::Items(list));
                self.apply("Sql.Derive.sets", vec![items])
            }
            Piece::TargetAlias => {
                let alias = self.name("Sql.Derive.TargetAlias");
                self.b.expr(Expr::Items(vec![alias]))
            }
            Piece::Slot(n) => self.slot_parts(*n),
            Piece::Text(s) => self.words_part(s),
            Piece::Cast(method, proxy) => {
                let cast = self.method(method, *proxy);
                let words = self.apply("Sql.Derive.Words", vec![cast]);
                self.b.expr(Expr::Items(vec![words]))
            }
            Piece::ExtCast(method, proxy) => {
                let px = self.name(&format!("px{proxy}"));
                let cast = self.apply(&format!("Sql.Derive.Ext.{method}"), vec![px]);
                let words = self.apply("Sql.Derive.Words", vec![cast]);
                self.b.expr(Expr::Items(vec![words]))
            }
        }
    }

    fn fn_call_parts(&mut self, capture: usize, args: &[Sql]) -> NodeId {
        let arg_parts: Vec<NodeId> = args.iter().map(|a| self.parts(a)).collect();
        let arg_list = self.b.expr(Expr::Items(arg_parts));
        let cap = self.name(&format!("c{capture}"));
        let erased = self.apply("Sql.Derive.erase", vec![cap]);
        self.apply("Sql.Derive.Ext.apply_fn", vec![erased, arg_list])
    }

    fn window_spec_parts(&mut self, partition: &Sql, order: &[Sql], frame: &str) -> NodeId {
        let part_nodes = self.parts(partition);
        let order_items = self.order_lists(order);
        let order_nodes = self.apply("Sql.Derive.Ext.window_order", vec![order_items]);
        let frame_text = self.text(frame);
        self.apply(
            "Sql.Derive.Ext.window_spec",
            vec![part_nodes, order_nodes, frame_text],
        )
    }

    fn filter_three_part(&mut self, capture: usize, column: &Sql, slot: usize) -> NodeId {
        let col_parts_null = self.parts(column);
        let open1 = self.words_part("(");
        let is_null = self.words_part(" IS NULL)");
        let when_null = self.concat_lists(vec![open1, col_parts_null, is_null]);
        let col_parts_eq = self.parts(column);
        let open2 = self.words_part("(");
        let eq = self.words_part(" = ");
        let val_part = self.unwrapped_slot_part(slot, "v");
        let val_list = self.b.expr(Expr::Items(vec![val_part]));
        let close = self.words_part(")");
        let eq_body = self.concat_lists(vec![open2, col_parts_eq, eq, val_list, close]);
        let v_pat = self.b.pat(Pat::Var("v".into()));
        let when_eq = self.b.expr(Expr::Lambda {
            params: vec![v_pat],
            body: eq_body,
        });
        self.b.at(self.cx.captures[capture].span);
        let cap = self.name(&format!("c{capture}"));
        let expr = self.apply("Sql.Derive.filter_three", vec![cap, when_null, when_eq]);
        self.b.at(self.cx.block.whole());
        expr
    }

    fn set_opt_part(&mut self, capture: usize, column: &str, slot: usize) -> NodeId {
        let lhs = self.text(&format!("{} = ", quote(column)));
        let lhs_word = self.apply("Sql.Derive.Words", vec![lhs]);
        let val_part = self.unwrapped_slot_part(slot, "v");
        let body = self.b.expr(Expr::Items(vec![lhs_word, val_part]));
        let v_pat = self.b.pat(Pat::Var("v".into()));
        let lam = self.b.expr(Expr::Lambda {
            params: vec![v_pat],
            body,
        });
        self.b.at(self.cx.captures[capture].span);
        let cap = self.name(&format!("c{capture}"));
        let expr = self.apply("Sql.Derive.set_opt", vec![cap, lam]);
        self.b.at(self.cx.block.whole());
        expr
    }

    fn set_patch_part(&mut self, capture: usize, column: &str, slot: usize) -> NodeId {
        let null_text = self.text(&format!("{} = NULL", quote(column)));
        let null_word = self.apply("Sql.Derive.Words", vec![null_text]);
        let when_null = self.b.expr(Expr::Items(vec![null_word]));
        let lhs = self.text(&format!("{} = ", quote(column)));
        let lhs_word = self.apply("Sql.Derive.Words", vec![lhs]);
        let val_part = self.unwrapped_slot_part(slot, "v");
        let body = self.b.expr(Expr::Items(vec![lhs_word, val_part]));
        let v_pat = self.b.pat(Pat::Var("v".into()));
        let when_set = self.b.expr(Expr::Lambda {
            params: vec![v_pat],
            body,
        });
        self.b.at(self.cx.captures[capture].span);
        let cap = self.name(&format!("c{capture}"));
        let expr = self.apply("Sql.Derive.set_patch", vec![cap, when_null, when_set]);
        self.b.at(self.cx.block.whole());
        expr
    }

    fn splice_expr_parts(
        &mut self,
        capture: usize,
        slot: usize,
        bound: Option<&BoundTarget>,
    ) -> NodeId {
        let on_expr = self.raw_fragment_lambda(
            bound,
            "Sql.Derive.Ext.expr_parts_bound",
            "Sql.Derive.Ext.expr_parts",
        );
        let value_parts = self.splice_slot_parts(capture, slot);
        let unused_pat = self.b.pat(Pat::Var("unused".into()));
        let on_value = self.b.expr(Expr::Lambda {
            params: vec![unused_pat],
            body: value_parts,
        });
        let handlers = self.b.expr(Expr::Tuple(vec![on_expr, on_value]));
        self.b.at(self.cx.captures[capture].span);
        let cap_flag = self.name(&format!("c{capture}"));
        let flag = self.apply("Sql.Derive.Ext.is_expr_of", vec![cap_flag]);
        let cap = self.name(&format!("c{capture}"));
        let res = self.apply(
            "Sql.Derive.Ext.render_splice_expr",
            vec![flag, handlers, cap],
        );
        self.b.at(self.cx.block.whole());
        res
    }

    fn splice_slot_parts(&mut self, capture: usize, slot: usize) -> NodeId {
        let value = self.slot_value(At::Capture(capture), true, None);
        let body = self.b.expr(Expr::Items(vec![value]));
        let ctx_pat = self.b.pat(Pat::Var("ctx".into()));
        let make = self.b.expr(Expr::Lambda {
            params: vec![ctx_pat],
            body,
        });
        let idx = u32::try_from(slot).expect("a query has fewer than 2^32 slots");
        let index = self.b.expr(Expr::Number(f64::from(idx)));
        let bind = self.apply("Sql.Derive.Values", vec![index, make]);
        if self.cx.captures[capture].form.is_some() || self.cx.dialect != Dialect::Postgres {
            return self.b.expr(Expr::Items(vec![bind]));
        }
        let span = self.cx.captures[capture].span;
        self.b.at(span);
        let cap_flag1 = self.name(&format!("c{capture}"));
        let flag1 = self.apply("Sql.Derive.Ext.is_expr_of", vec![cap_flag1]);
        let d1 = self.dialect_proxy();
        let cap1 = self.name(&format!("c{capture}"));
        let open = self.apply("Sql.Derive.Ext.splice_cast_open", vec![flag1, d1, cap1]);
        let cap_flag2 = self.name(&format!("c{capture}"));
        let flag2 = self.apply("Sql.Derive.Ext.is_expr_of", vec![cap_flag2]);
        let d2 = self.dialect_proxy();
        let cap2 = self.name(&format!("c{capture}"));
        let close = self.apply("Sql.Derive.Ext.splice_cast_close", vec![flag2, d2, cap2]);
        self.b.at(self.cx.block.whole());
        let before = self.apply("Sql.Derive.Words", vec![open]);
        let after = self.apply("Sql.Derive.Words", vec![close]);
        self.b.expr(Expr::Items(vec![before, bind, after]))
    }

    fn words_part(&mut self, s: &str) -> NodeId {
        let text = self.text(s);
        let words = self.apply("Sql.Derive.Words", vec![text]);
        self.b.expr(Expr::Items(vec![words]))
    }

    fn slot_parts(&mut self, n: usize) -> NodeId {
        let body = match self.cx.slots[n] {
            At::Capture(k)
                if self.cx.captures[k].role == CaptureRole::List
                    && self.cx.dialect == Dialect::Sqlite =>
            {
                self.sqlite_list(k, true)
            }
            at => {
                let value = self.slot_value(at, true, None);
                self.b.expr(Expr::Items(vec![value]))
            }
        };
        let ctx_pat = self.b.pat(Pat::Var("ctx".into()));
        let make = self.b.expr(Expr::Lambda {
            params: vec![ctx_pat],
            body,
        });
        let slot = u32::try_from(n).expect("a query has fewer than 2^32 slots");
        let index = self.b.expr(Expr::Number(f64::from(slot)));
        let bind = self.apply("Sql.Derive.Values", vec![index, make]);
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
}
