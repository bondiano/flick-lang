//! Non-escaping local `List (Option Prim)` unboxing in release `--runtime rt` builds.
//!
//! When a block binds `let xs = List.map (fun ... -> ... None / Some ...) ...`
//! of IR type `List (Option Prim)` (for non-null JS primitives) and every use
//! of `xs` in the block is a direct consumer (`List.fold_left`, `List.find`,
//! `Option.all`, `Option.all (List.map ...)`, `List.length`), `xs` is stored as
//! a flat array of `Prim | null` instead of allocating `{ _tag: "Some", value }`
//! objects on the heap.

use std::collections::HashMap;

use flick_pretty::docvec;

use super::call::{list_range_call, pure_call_parts, uncurriable_lambda};
use super::doc::{After, Before, Head, Js, Stmt};
use super::inline_loops::can_inline_loop_body;
use super::unbox_option_check::{ends_in_option, is_list_of_option_prim, only_unboxed_list_uses};
use super::{Gen, names};
use crate::codegen::Known;
use crate::ir::{Expr, ExprKind, Item, ItemKind, Param, Pat, Stmt as IrStmt};
use flick_ir::Lang;

/// Collects module-local hoisted `Some <lit>` constants (`$c_*`) so unboxed
/// `List (Option Prim)` producers and mappers can unwrap them back to `<lit>`.
pub(super) fn collect_hoisted_somes(items: &[Item], lang: &Known<'_>) -> HashMap<String, Expr> {
    let mut out = HashMap::new();
    for item in items {
        if let ItemKind::Value {
            name, dicts, body, ..
        } = &item.kind
            && dicts.is_empty()
            && name.starts_with("$c_")
            && let ExprKind::App { func, arg, .. } = &body.kind
            && matches!(&func.kind, ExprKind::Con(c) if names::native(lang, c) == Some(names::Native::Some))
            && matches!(arg.kind, ExprKind::Lit(_))
        {
            out.insert(name.clone(), (**arg).clone());
        }
    }
    out
}

pub(super) struct BlockScopes {
    option_lists: Vec<String>,
    uncurried: Vec<String>,
}

impl<'d> Gen<'_, 'd> {
    /// Emits statements of a block, unboxing any non-escaping local
    /// `List (Option Prim)` bindings and uncurrying non-escaping local
    /// `Stmt::Fun` bindings, returning the names added so the caller pops
    /// them after `result`.
    pub(super) fn emit_block_stmts(&mut self, stmts: &[IrStmt], result: &Expr) -> BlockScopes {
        self.emit_block_stmts_until(stmts, stmts.len(), result)
    }

    pub(super) fn emit_block_stmts_until(
        &mut self,
        stmts: &[IrStmt],
        count: usize,
        result: &Expr,
    ) -> BlockScopes {
        let mut scopes = BlockScopes {
            option_lists: Vec::new(),
            uncurried: Vec::new(),
        };
        for (idx, stmt) in stmts[..count].iter().enumerate() {
            if let Some(name) =
                self.try_emit_unboxed_option_list_let(stmt, &stmts[idx + 1..], result)
            {
                self.unboxed_option_lists.insert(name.clone());
                scopes.option_lists.push(name);
            } else if let Some(name) = self.try_emit_uncurried_local_fun(stmt, stmts, idx, result) {
                scopes.uncurried.push(name);
            } else {
                self.stmt(stmt);
            }
        }
        scopes
    }

    pub(super) fn pop_block_scopes(&mut self, scopes: &BlockScopes) {
        for name in &scopes.option_lists {
            self.unboxed_option_lists.remove(name);
        }
        for name in &scopes.uncurried {
            self.local_uncurried.remove(name);
        }
    }

    fn try_emit_unboxed_option_list_let(
        &mut self,
        stmt: &IrStmt,
        rest: &[IrStmt],
        result: &Expr,
    ) -> Option<String> {
        if !self.kernel || !self.options.release || self.options.typescript() {
            return None;
        }
        let IrStmt::Let {
            pat: Pat::Bind(name),
            value,
            ..
        } = stmt
        else {
            return None;
        };
        if !is_list_of_option_prim(value.ty.as_deref()?, self.options.lang) {
            return None;
        }
        let (head, args, _) = pure_call_parts(value, self.options.lang)?;
        let (
            ExprKind::Global {
                module,
                name: fn_name,
                ..
            },
            [f, xs],
        ) = (&head.kind, args.as_slice())
        else {
            return None;
        };
        if !matches!(module.as_str(), "List.Core" | "List")
            || !matches!(fn_name.as_str(), "map" | "map_pure")
        {
            return None;
        }
        let (params, body) = uncurriable_lambda(f, 1)?;
        if !can_inline_loop_body(body)
            || !ends_in_option(
                body,
                self.options.lang,
                None,
                self.module,
                &self.hoisted_somes,
            )
        {
            return None;
        }
        if !only_unboxed_list_uses(
            rest,
            result,
            name,
            self.options.lang,
            self.module,
            &self.hoisted_somes,
        ) {
            return None;
        }
        let js_name = names::ident(name);
        let out = self.emit_unboxed_list_map(&params[0], body, xs);
        let let_stmt = self.constant(&js_name, out);
        self.buf.push(let_stmt);
        Some(name.clone())
    }

    fn emit_unboxed_list_map(&mut self, param: &Param, body: &Expr, xs: &Expr) -> Js<'d> {
        let a = self.a;
        if let Some((from, until, range_piped)) = list_range_call(xs, self.options.lang) {
            let (raw_lo, raw_hi) = self.ordered_pair(from, until, range_piped);
            let lo = self.spill(raw_lo);
            let hi = self.spill(raw_hi);
            let len = self.temp();
            let len_doc = docvec![
                a,
                lo.at(a, Before::Other, After::Other),
                " < ",
                hi.at(a, Before::Other, After::Other),
                " ? ",
                hi.at(a, Before::Other, After::Other),
                " - ",
                lo.at(a, Before::Other, After::Other),
                " : 0"
            ];
            self.buf
                .push(self.constant(&len, Js::code(len_doc, Head::Other, &[lo, hi])));
            let out = self.temp();
            let arr = self.js_global("Array");
            self.buf.push(self.constant(
                &out,
                Js::code(
                    docvec![a, "new ", a.alloc_str(&arr), "(", a.alloc_str(&len), ")"],
                    Head::Ident,
                    &[],
                ),
            ));
            let idx = self.temp();
            let loop_body = self.pure_loop_block(|g| {
                let elem = Js::code(
                    docvec![
                        a,
                        lo.at(a, Before::Other, After::Other),
                        " + ",
                        a.alloc_str(&idx),
                        " | 0"
                    ],
                    Head::Other,
                    &[lo],
                );
                g.bind_loop_param(param, elem);
                let val = g.emit_unboxed_option_expr(body, None);
                let store = docvec![
                    a,
                    a.alloc_str(&out),
                    "[",
                    a.alloc_str(&idx),
                    "] = ",
                    val.at(a, Before::Assign, After::Semicolon),
                    ";"
                ];
                g.buf.push(Stmt::new(store, val.flags));
            });
            self.push_indexed_for(&idx, &len, &loop_body);
            return self.leaf(&out);
        }
        let src = self.expr(xs);
        let src = self.spill(src);
        let len = self.push_len(src);
        let out = self.temp();
        let arr = self.js_global("Array");
        self.buf.push(self.constant(
            &out,
            Js::code(
                docvec![a, "new ", a.alloc_str(&arr), "(", a.alloc_str(&len), ")"],
                Head::Ident,
                &[],
            ),
        ));
        let idx = self.temp();
        let loop_body = self.pure_loop_block(|g| {
            let elem = g.index_expr(src, &idx);
            g.bind_loop_param(param, elem);
            let val = g.emit_unboxed_option_expr(body, None);
            let store = docvec![
                a,
                a.alloc_str(&out),
                "[",
                a.alloc_str(&idx),
                "] = ",
                val.at(a, Before::Assign, After::Semicolon),
                ";"
            ];
            g.buf.push(Stmt::new(store, val.flags));
        });
        self.push_indexed_for(&idx, &len, &loop_body);
        self.leaf(&out)
    }

    /// Emits a consumer of an unboxed local `List (Option Prim)`.
    pub(super) fn emit_unboxed_list_consumer(
        &mut self,
        module: &str,
        name: &str,
        args: &[&Expr],
        piped: bool,
    ) -> Option<Js<'d>> {
        if self.unboxed_option_lists.is_empty() {
            return None;
        }
        if matches!(module, "List.Core" | "List") {
            match (name, args) {
                ("fold_left" | "fold_left_pure", [f, init, xs]) if self.is_unboxed_list(xs) => {
                    return self.emit_unboxed_fold(f, init, xs, piped);
                }
                ("find", [pred, xs]) if self.is_unboxed_list(xs) => {
                    return self.emit_unboxed_find(pred, xs);
                }
                _ => {}
            }
        }
        if name == "all"
            && self.is_lang_module(Lang::OptionBind, module)
            && let [xs] = args
        {
            if self.is_unboxed_list(xs) {
                return Some(self.emit_unboxed_option_all(xs));
            }
            return self.emit_unboxed_option_all_map(xs);
        }
        None
    }

    fn is_unboxed_list(&self, e: &Expr) -> bool {
        matches!(&e.kind, ExprKind::Local(l) if self.unboxed_option_lists.contains(l))
    }

    fn emit_unboxed_fold(
        &mut self,
        f: &Expr,
        init: &Expr,
        xs: &Expr,
        outer_piped: bool,
    ) -> Option<Js<'d>> {
        let (params, body) = uncurriable_lambda(f, 2)?;
        let Pat::Bind(elem_name) = &params[1].pat else {
            return None;
        };
        let (init_js, src_js) = self.ordered_pair(init, xs, outer_piped);
        let acc = self.temp();
        self.buf.push(self.variable(&acc, init_js));
        let src = self.spill(src_js);
        let len = self.push_len(src);
        let idx = self.temp();
        let elem_js_name = names::ident(elem_name);
        let loop_body = self.pure_loop_block(|g| {
            g.bind_loop_param(&params[0], g.leaf(&acc));
            let elem = g.index_expr(src, &idx);
            g.buf.push(g.constant(&elem_js_name, elem));
            let inserted = g.unboxed_options.insert(elem_js_name.clone());
            let next = g.expr(body);
            if inserted {
                g.unboxed_options.remove(&elem_js_name);
            }
            g.buf.push(g.assign(&acc, next));
        });
        self.push_indexed_for(&idx, &len, &loop_body);
        Some(self.leaf(&acc))
    }

    fn emit_unboxed_find(&mut self, pred: &Expr, xs: &Expr) -> Option<Js<'d>> {
        let is_some = match &pred.kind {
            ExprKind::Global { module, name, .. }
                if self.is_lang_module(Lang::OptionBind, module) =>
            {
                if name == "is_some" {
                    true
                } else if name == "is_none" {
                    false
                } else {
                    return None;
                }
            }
            _ => return None,
        };
        let a = self.a;
        let src = self.expr(xs);
        let src = self.spill(src);
        let len = self.push_len(src);
        let none_ref = self.rt("none");
        let res = self.temp();
        self.buf.push(self.variable(&res, none_ref));
        let idx = self.temp();
        let val = self.temp();
        let loop_body = self.pure_loop_block(|g| {
            let elem = g.index_expr(src, &idx);
            g.buf.push(g.constant(&val, elem));
            let stmt = if is_some {
                docvec![
                    a,
                    "if (",
                    a.alloc_str(&val),
                    " !== null) { ",
                    a.alloc_str(&res),
                    " = { _tag: \"Some\", value: { _tag: \"Some\", value: ",
                    a.alloc_str(&val),
                    " } }; break; }"
                ]
            } else {
                docvec![
                    a,
                    "if (",
                    a.alloc_str(&val),
                    " === null) { ",
                    a.alloc_str(&res),
                    " = { _tag: \"Some\", value: ",
                    none_ref.at(a, Before::Delimiter, After::Delimiter),
                    " }; break; }"
                ]
            };
            g.buf
                .push(Stmt::new(stmt, if is_some { 0 } else { none_ref.flags }));
        });
        self.push_indexed_for(&idx, &len, &loop_body);
        Some(self.leaf(&res))
    }

    fn emit_unboxed_option_all(&mut self, xs: &Expr) -> Js<'d> {
        let a = self.a;
        let src = self.expr(xs);
        let src = self.spill(src);
        let len = self.push_len(src);
        let none_ref = self.rt("none");
        let res = self.temp();
        self.buf.push(self.variable(&res, self.leaf("null")));
        let idx = self.temp();
        let loop_body = self.pure_loop_block(|g| {
            let stmt = docvec![
                a,
                "if (",
                src.at(a, Before::Other, After::Other),
                "[",
                a.alloc_str(&idx),
                "] === null) { ",
                a.alloc_str(&res),
                " = ",
                none_ref.at(a, Before::Assign, After::Semicolon),
                "; break; }"
            ];
            g.buf.push(Stmt::new(stmt, src.flags | none_ref.flags));
        });
        self.push_indexed_for(&idx, &len, &loop_body);
        let finish = docvec![
            a,
            "if (",
            a.alloc_str(&res),
            " === null) ",
            a.alloc_str(&res),
            " = { _tag: \"Some\", value: ",
            src.at(a, Before::Other, After::Other),
            ".slice() };"
        ];
        self.buf.push(Stmt::new(finish, src.flags));
        self.leaf(&res)
    }

    fn emit_unboxed_option_all_map(&mut self, xs: &Expr) -> Option<Js<'d>> {
        let (head, map_args, _) = pure_call_parts(xs, self.options.lang)?;
        let (ExprKind::Global { module, name, .. }, [f, inner_xs]) =
            (&head.kind, map_args.as_slice())
        else {
            return None;
        };
        if !matches!(module.as_str(), "List.Core" | "List")
            || !matches!(name.as_str(), "map" | "map_pure")
            || !self.is_unboxed_list(inner_xs)
        {
            return None;
        }
        let (params, body) = uncurriable_lambda(f, 1)?;
        let Pat::Bind(elem_name) = &params[0].pat else {
            return None;
        };
        let a = self.a;
        let src = self.expr(inner_xs);
        let src = self.spill(src);
        let len = self.push_len(src);
        let out = self.temp();
        let arr = self.js_global("Array");
        self.buf.push(self.constant(
            &out,
            Js::code(
                docvec![a, "new ", a.alloc_str(&arr), "(", a.alloc_str(&len), ")"],
                Head::Ident,
                &[],
            ),
        ));
        let res = self.temp();
        let some_out = Js::code(
            docvec![a, "{ _tag: \"Some\", value: ", a.alloc_str(&out), " }"],
            Head::Brace,
            &[],
        );
        self.buf.push(self.variable(&res, some_out));
        let none_ref = self.rt("none");
        let idx = self.temp();
        let val_t = self.temp();
        let elem_js_name = names::ident(elem_name);
        let loop_body = self.pure_loop_block(|g| {
            let elem = g.index_expr(src, &idx);
            g.buf.push(g.constant(&elem_js_name, elem));
            let inserted = g.unboxed_options.insert(elem_js_name.clone());
            let mapped = g.emit_unboxed_option_expr(body, Some(elem_name.as_str()));
            if inserted {
                g.unboxed_options.remove(&elem_js_name);
            }
            g.buf.push(g.constant(&val_t, mapped));
            let check = docvec![
                a,
                "if (",
                a.alloc_str(&val_t),
                " === null) { ",
                a.alloc_str(&res),
                " = ",
                none_ref.at(a, Before::Assign, After::Semicolon),
                "; break; }"
            ];
            g.buf.push(Stmt::new(check, none_ref.flags));
            let store = docvec![
                a,
                a.alloc_str(&out),
                "[",
                a.alloc_str(&idx),
                "] = ",
                a.alloc_str(&val_t),
                ";"
            ];
            g.buf.push(Stmt::new(store, 0));
        });
        self.push_indexed_for(&idx, &len, &loop_body);
        Some(self.leaf(&res))
    }
}
