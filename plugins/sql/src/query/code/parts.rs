//! Dynamic `Sql.Derive.Part` list builders for optional clauses, scopes,
//! dynamic `ORDER BY`, three-state filters, and partial `UPDATE` setters.

use flick_plugin::{Expr, NodeId};

use super::super::text::{BoundTarget, Piece, quote};
use super::super::{At, CaptureRole, Sql};
use super::Emit;
use crate::dialect::Dialect;

impl Emit<'_, '_, '_> {
    fn bound_args(&mut self, bound: &BoundTarget, capture: usize) -> [NodeId; 4] {
        let alias = self.text(&bound.alias);
        let table = u32::try_from(bound.table).expect("a query reads fewer than 2^32 tables");
        let table = self.b.expr(Expr::Number(f64::from(table)));
        let via = self.via_lookup(bound.table);
        let cap = self.numbered("c", capture);
        let erased = self.erase(cap);
        [alias, table, via, erased]
    }

    #[inline(never)]
    fn concat_lists(&mut self, lists: Vec<NodeId>) -> NodeId {
        match lists[..] {
            [] => self.items(&[]),
            [one] => one,
            _ => self.b.expr(Expr::Concat(lists)),
        }
    }

    /// Build a `List (List Part)` from predicates (regular conditions and spliced scopes).
    #[inline(never)]
    pub(super) fn predicate_lists(&mut self, conditions: &[Sql]) -> NodeId {
        let mut chunks: Vec<NodeId> = Vec::with_capacity(conditions.len());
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
                chunks.push(self.items(&[parts]));
            }
        }
        self.concat_lists(chunks)
    }

    /// Build a `List (List Part)` from order items (static items and spliced
    /// `Sql.Order` or `Sql.Expr` captures).
    #[inline(never)]
    pub(super) fn order_lists(&mut self, items: &[Sql]) -> NodeId {
        let mut chunks: Vec<NodeId> = Vec::with_capacity(items.len());
        for item in items {
            if let [Piece::OrderItems { capture, bound }] = &item.0[..] {
                chunks.push(self.order_splice_call(*capture, bound.as_ref()));
            } else {
                let parts = self.parts(item);
                chunks.push(self.items(&[parts]));
            }
        }
        self.concat_lists(chunks)
    }

    #[inline(never)]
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
        let handlers = self.tuple2(on_order, on_expr);
        self.b.at(self.cx.captures[capture].span);
        let cap_flag = self.numbered("c", capture);
        let flag = self.ext("is_order_of", &[cap_flag]);
        let cap = self.numbered("c", capture);
        let res = self.ext("render_order_splice", &[flag, handlers, cap]);
        self.b.at(self.cx.block.whole());
        res
    }

    #[inline(never)]
    fn raw_fragment_lambda(
        &mut self,
        bound: Option<&BoundTarget>,
        bound_fn: &str,
        plain_fn: &str,
    ) -> NodeId {
        let body = if let Some(b) = bound {
            let alias = self.text(&b.alias);
            let table = u32::try_from(b.table).expect("a query reads fewer than 2^32 tables");
            let table = self.b.expr(Expr::Number(f64::from(table)));
            let via = self.via_lookup(b.table);
            let raw = self.name("raw");
            self.apply(bound_fn, &[alias, table, via, raw])
        } else {
            let raw = self.name("raw");
            self.apply(plain_fn, &[raw])
        };
        self.lambda1("raw", body)
    }

    #[inline(never)]
    fn scope_or_order_call(
        &mut self,
        bound: Option<&BoundTarget>,
        capture: usize,
        bound_fn: &str,
        plain_fn: &str,
    ) -> NodeId {
        if let Some(b) = bound {
            let args = self.bound_args(b, capture);
            self.apply(bound_fn, &args)
        } else {
            let cap = self.numbered("c", capture);
            let erased = self.erase(cap);
            self.apply(plain_fn, &[erased])
        }
    }

    /// Build a single `Values slot (fun ctx -> [slot_value(v)])` node.
    #[inline(never)]
    fn unwrapped_slot_part(&mut self, slot: usize, var_name: &str) -> NodeId {
        let at = self.cx.slots[slot];
        let val = self.slot_value(at, true, Some(var_name));
        let list = self.items(&[val]);
        let make = self.lambda1("ctx", list);
        let idx = u32::try_from(slot).expect("a query has fewer than 2^32 slots");
        let index = self.b.expr(Expr::Number(f64::from(idx)));
        self.derive("Values", &[index, make])
    }

    /// Keep a slot together with its values until the active clauses are
    /// known. No SQL string is parsed or searched for placeholder markers.
    #[inline(never)]
    pub(super) fn parts(&mut self, sql: &Sql) -> NodeId {
        let mut parts = Vec::with_capacity(sql.0.len());
        for piece in &sql.0 {
            parts.push(self.piece_parts(piece));
        }
        self.concat_lists(parts)
    }

    fn piece_parts(&mut self, piece: &Piece) -> NodeId {
        match piece {
            Piece::When(k, body) => {
                let body = self.parts(body);
                self.b.at(self.cx.captures[*k].span);
                let guard = self.numbered("c", *k);
                let included = self.derive("optional", &[guard, body]);
                self.b.at(self.cx.block.whole());
                included
            }
            Piece::WhenBool(k, body) => {
                let body = self.parts(body);
                self.b.at(self.cx.captures[*k].span);
                let guard = self.numbered("c", *k);
                let included = self.derive("when_true", &[guard, body]);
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
                self.derive("filters", &[items])
            }
            Piece::WhereSafe(conditions) => {
                let items = self.predicate_lists(conditions);
                self.derive("filters_safe", &[items])
            }
            Piece::OrderBy(entries) => {
                let items = self.order_lists(entries);
                self.derive("orders", &[items])
            }
            Piece::Sets(entries) => {
                let mut list = Vec::with_capacity(entries.len());
                for s in entries {
                    list.push(self.parts(s));
                }
                let items = self.b.expr(Expr::Items(list));
                self.derive("sets", &[items])
            }
            Piece::TargetAlias => {
                let alias = self.name("Sql.Derive.TargetAlias");
                self.items(&[alias])
            }
            Piece::Slot(n) => self.slot_parts(*n),
            Piece::Text(s) => self.words_part(s),
            Piece::Cast(method, proxy) => {
                let cast = self.method(method, *proxy);
                let words = self.derive("Words", &[cast]);
                self.items(&[words])
            }
            Piece::ExtCast(method, proxy) => {
                let px = self.numbered("px", *proxy);
                let cast = self.ext(method, &[px]);
                let words = self.derive("Words", &[cast]);
                self.items(&[words])
            }
        }
    }

    #[inline(never)]
    fn fn_call_parts(&mut self, capture: usize, args: &[Sql]) -> NodeId {
        let mut arg_parts = Vec::with_capacity(args.len());
        for a in args {
            arg_parts.push(self.parts(a));
        }
        let arg_list = self.b.expr(Expr::Items(arg_parts));
        let cap = self.numbered("c", capture);
        let erased = self.erase(cap);
        self.ext("apply_fn", &[erased, arg_list])
    }

    #[inline(never)]
    fn window_spec_parts(&mut self, partition: &Sql, order: &[Sql], frame: &str) -> NodeId {
        let part_nodes = self.parts(partition);
        let order_items = self.order_lists(order);
        let order_nodes = self.ext("window_order", &[order_items]);
        let frame_text = self.text(frame);
        self.ext("window_spec", &[part_nodes, order_nodes, frame_text])
    }

    #[inline(never)]
    fn filter_three_part(&mut self, capture: usize, column: &Sql, slot: usize) -> NodeId {
        let col_parts_null = self.parts(column);
        let open1 = self.words_part("(");
        let is_null = self.words_part(" IS NULL)");
        let when_null = self.concat_lists(vec![open1, col_parts_null, is_null]);
        let col_parts_eq = self.parts(column);
        let open2 = self.words_part("(");
        let eq = self.words_part(" = ");
        let val_part = self.unwrapped_slot_part(slot, "v");
        let val_list = self.items(&[val_part]);
        let close = self.words_part(")");
        let eq_body = self.concat_lists(vec![open2, col_parts_eq, eq, val_list, close]);
        let when_eq = self.lambda1("v", eq_body);
        self.b.at(self.cx.captures[capture].span);
        let cap = self.numbered("c", capture);
        let expr = self.derive("filter_three", &[cap, when_null, when_eq]);
        self.b.at(self.cx.block.whole());
        expr
    }

    #[inline(never)]
    fn set_opt_part(&mut self, capture: usize, column: &str, slot: usize) -> NodeId {
        let lhs = self.text(&format!("{} = ", quote(column)));
        let lhs_word = self.derive("Words", &[lhs]);
        let val_part = self.unwrapped_slot_part(slot, "v");
        let body = self.items(&[lhs_word, val_part]);
        let lam = self.lambda1("v", body);
        self.b.at(self.cx.captures[capture].span);
        let cap = self.numbered("c", capture);
        let expr = self.derive("set_opt", &[cap, lam]);
        self.b.at(self.cx.block.whole());
        expr
    }

    #[inline(never)]
    fn set_patch_part(&mut self, capture: usize, column: &str, slot: usize) -> NodeId {
        let null_text = self.text(&format!("{} = NULL", quote(column)));
        let null_word = self.derive("Words", &[null_text]);
        let when_null = self.items(&[null_word]);
        let lhs = self.text(&format!("{} = ", quote(column)));
        let lhs_word = self.derive("Words", &[lhs]);
        let val_part = self.unwrapped_slot_part(slot, "v");
        let body = self.items(&[lhs_word, val_part]);
        let when_set = self.lambda1("v", body);
        self.b.at(self.cx.captures[capture].span);
        let cap = self.numbered("c", capture);
        let expr = self.derive("set_patch", &[cap, when_null, when_set]);
        self.b.at(self.cx.block.whole());
        expr
    }

    #[inline(never)]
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
        let on_value = self.lambda1("unused", value_parts);
        let handlers = self.tuple2(on_expr, on_value);
        self.b.at(self.cx.captures[capture].span);
        let cap_flag = self.numbered("c", capture);
        let flag = self.ext("is_expr_of", &[cap_flag]);
        let cap = self.numbered("c", capture);
        let res = self.ext("render_splice_expr", &[flag, handlers, cap]);
        self.b.at(self.cx.block.whole());
        res
    }

    #[inline(never)]
    fn splice_slot_parts(&mut self, capture: usize, slot: usize) -> NodeId {
        let value = self.slot_value(At::Capture(capture), true, None);
        let body = self.items(&[value]);
        let make = self.lambda1("ctx", body);
        let idx = u32::try_from(slot).expect("a query has fewer than 2^32 slots");
        let index = self.b.expr(Expr::Number(f64::from(idx)));
        let bind = self.derive("Values", &[index, make]);
        if self.cx.captures[capture].form.is_some() || self.cx.dialect != Dialect::Postgres {
            return self.items(&[bind]);
        }
        let span = self.cx.captures[capture].span;
        self.b.at(span);
        let cap_flag1 = self.numbered("c", capture);
        let flag1 = self.ext("is_expr_of", &[cap_flag1]);
        let d1 = self.dialect_proxy();
        let cap1 = self.numbered("c", capture);
        let open = self.ext("splice_cast_open", &[flag1, d1, cap1]);
        let cap_flag2 = self.numbered("c", capture);
        let flag2 = self.ext("is_expr_of", &[cap_flag2]);
        let d2 = self.dialect_proxy();
        let cap2 = self.numbered("c", capture);
        let close = self.ext("splice_cast_close", &[flag2, d2, cap2]);
        self.b.at(self.cx.block.whole());
        let before = self.derive("Words", &[open]);
        let after = self.derive("Words", &[close]);
        self.items(&[before, bind, after])
    }

    #[inline(never)]
    fn words_part(&mut self, s: &str) -> NodeId {
        let text = self.text(s);
        let words = self.derive("Words", &[text]);
        self.items(&[words])
    }

    #[inline(never)]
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
                self.items(&[value])
            }
        };
        let make = self.lambda1("ctx", body);
        let slot = u32::try_from(n).expect("a query has fewer than 2^32 slots");
        let index = self.b.expr(Expr::Number(f64::from(slot)));
        let bind = self.derive("Values", &[index, make]);
        let Some((proxy, span)) = self.cast(n) else {
            return self.items(&[bind]);
        };
        self.b.at(span);
        let open = self.method("cast_open", proxy);
        let close = self.method("cast_close", proxy);
        self.b.at(self.cx.block.whole());
        let before = self.derive("Words", &[open]);
        let after = self.derive("Words", &[close]);
        self.items(&[before, bind, after])
    }
}
