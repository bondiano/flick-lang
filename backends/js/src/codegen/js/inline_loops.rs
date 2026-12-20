//! Release-mode inline `for`-loop lowerings for `List.{map,map_accum,fold_left}`
//! and shared pure-loop emission helpers (#1071).

use std::mem;

use flick_pretty::docvec;

use super::call::{list_range_call, list_zip_call, uncurriable_lambda};
use super::doc::{After, Before, Head, Js, Stmt, block_js};
pub(super) use super::inline_loops_search::{can_inline_loop_body, is_total_expr};
use super::{Gen, names};
use crate::ir::{Expr, Lit, Param, Pat};

impl<'d> Gen<'_, 'd> {
    /// Release (`--runtime rt`): inlines pure-lambda `List.{map,fold_left,filter,filter_map,any}`
    /// (including fused `List.range` sources) and `Option.all (List.map ...)` into direct `for`
    /// loops so V8 avoids per-element closure dispatch and intermediate arrays.
    pub(super) fn inline_list_or_option_loop(
        &mut self,
        module: &str,
        name: &str,
        args: &[&Expr],
        piped: bool,
    ) -> Option<Js<'d>> {
        if !self.kernel || !self.options.release || self.options.typescript() {
            return None;
        }
        if let Some(unboxed) = self.emit_unboxed_list_consumer(module, name, args, piped) {
            return Some(unboxed);
        }
        if matches!(module, "List.Core" | "List") {
            return match (name, args) {
                ("map" | "map_pure", [f, xs]) => self.emit_inline_list_map(f, xs, piped),
                ("fold_left" | "fold_left_pure", [f, init, xs]) => {
                    self.emit_inline_list_fold(f, init, xs, piped)
                }
                ("filter" | "filter_pure", [p, xs]) => self.emit_inline_list_filter(p, xs),
                ("filter_map" | "filter_map_pure", [f, xs]) => {
                    self.emit_inline_list_filter_map(f, xs)
                }
                ("any", [p, xs]) => self.emit_inline_list_any(p, xs),
                ("all", [p, xs]) => self.emit_inline_list_all(p, xs),
                ("find", [p, xs]) => self.emit_inline_list_find(p, xs),
                _ => None,
            };
        }
        if matches!(module, "List.Transform" | "List")
            && name == "map_accum"
            && let [init, f, xs] = args
        {
            return self.emit_inline_list_map_accum(init, f, xs, piped);
        }
        if name == "all"
            && self.is_lang_module(flick_ir::Lang::OptionBind, module)
            && let [xs] = args
        {
            return self.emit_fused_option_all_map(xs);
        }
        None
    }

    fn emit_inline_list_map_accum(
        &mut self,
        init: &Expr,
        f: &Expr,
        xs: &Expr,
        piped: bool,
    ) -> Option<Js<'d>> {
        let (params, body) = uncurriable_lambda(f, 2)?;
        if !can_inline_loop_body(body) {
            return None;
        }
        let a = self.a;
        let (init_js, src_raw) = self.ordered_pair(init, xs, piped);
        let state_var = self.temp();
        self.buf.push(self.variable(&state_var, init_js));
        let src = self.spill(src_raw);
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
        let pair_var = self.temp();
        let loop_body = self.pure_loop_block(|g| {
            let state_leaf = g.leaf(&state_var);
            g.bind_loop_param(&params[0], state_leaf);
            let elem = g.index_expr(src, &idx);
            g.bind_loop_param(&params[1], elem);
            let step = g.expr(body);
            g.buf.push(g.constant(&pair_var, step));
            g.buf.push(Stmt::new(
                docvec![
                    a,
                    a.alloc_str(&state_var),
                    " = ",
                    a.alloc_str(&pair_var),
                    "[0];"
                ],
                0,
            ));
            g.buf.push(Stmt::new(
                docvec![
                    a,
                    a.alloc_str(&out),
                    "[",
                    a.alloc_str(&idx),
                    "] = ",
                    a.alloc_str(&pair_var),
                    "[1];"
                ],
                0,
            ));
        });
        self.push_indexed_for(&idx, &len, &loop_body);
        let res = Js::code(
            docvec![
                a,
                "[",
                a.alloc_str(&state_var),
                ", ",
                a.alloc_str(&out),
                "]"
            ],
            Head::Other,
            &[],
        );
        Some(res)
    }

    fn emit_inline_list_map(&mut self, f: &Expr, xs: &Expr, outer_piped: bool) -> Option<Js<'d>> {
        let (params, body) = uncurriable_lambda(f, 1)?;
        if !can_inline_loop_body(body) {
            return None;
        }
        if let Some((from, until, range_piped)) = list_range_call(xs, self.options.lang) {
            let _ = outer_piped;
            return Some(self.emit_inline_list_map_range(
                &params[0],
                body,
                from,
                until,
                range_piped,
            ));
        }
        if let Some((left, right, zip_piped)) = list_zip_call(xs, self.options.lang)
            && let Pat::Tuple(pats) = &params[0].pat
            && let [pa, pb] = pats.as_slice()
        {
            let _ = outer_piped;
            return Some(self.emit_inline_list_map_zip(pa, pb, body, left, right, zip_piped));
        }
        let a = self.a;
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
            g.bind_loop_param(&params[0], elem);
            let val = g.expr(body);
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
        Some(self.leaf(&out))
    }

    fn emit_inline_list_map_range(
        &mut self,
        param: &Param,
        body: &Expr,
        from: &Expr,
        until: &Expr,
        range_piped: bool,
    ) -> Js<'d> {
        let a = self.a;
        let (raw_lo, raw_hi) = self.ordered_pair(from, until, range_piped);
        let lo = self.spill(raw_lo);
        let hi = self.spill(raw_hi);
        let len = self.temp();
        let zero_lo = lo.atom() == Some("0");
        let len_doc = if zero_lo {
            docvec![
                a,
                hi.at(a, Before::Other, After::Other),
                " > 0 ? ",
                hi.at(a, Before::Other, After::Other),
                " : 0"
            ]
        } else {
            docvec![
                a,
                lo.at(a, Before::Other, After::Other),
                " < ",
                hi.at(a, Before::Other, After::Other),
                " ? ",
                hi.at(a, Before::Other, After::Other),
                " - ",
                lo.at(a, Before::Other, After::Other),
                " : 0"
            ]
        };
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
            let elem = if zero_lo {
                g.leaf(&idx)
            } else {
                Js::code(
                    docvec![
                        a,
                        lo.at(a, Before::Other, After::Other),
                        " + ",
                        a.alloc_str(&idx),
                        " | 0"
                    ],
                    Head::Other,
                    &[lo],
                )
            };
            g.bind_loop_param(param, elem);
            let val = g.expr(body);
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

    fn emit_inline_list_map_zip(
        &mut self,
        pa: &Pat,
        pb: &Pat,
        body: &Expr,
        left: &Expr,
        right: &Expr,
        zip_piped: bool,
    ) -> Js<'d> {
        let a = self.a;
        let (raw_left, raw_right) = self.ordered_pair(left, right, zip_piped);
        let sa = self.spill(raw_left);
        let sb = self.spill(raw_right);
        let len_a = self.push_len(sa);
        let len_b = self.push_len(sb);
        let len = self.temp();
        let len_doc = docvec![
            a,
            a.alloc_str(&len_a),
            " < ",
            a.alloc_str(&len_b),
            " ? ",
            a.alloc_str(&len_a),
            " : ",
            a.alloc_str(&len_b)
        ];
        self.buf
            .push(self.constant(&len, Js::code(len_doc, Head::Other, &[])));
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
            let ea = g.index_expr(sa, &idx);
            let eb = g.index_expr(sb, &idx);
            g.bind_loop_pat(pa, ea);
            g.bind_loop_pat(pb, eb);
            let val = g.expr(body);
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

    fn emit_inline_list_fold(
        &mut self,
        f: &Expr,
        init: &Expr,
        xs: &Expr,
        outer_piped: bool,
    ) -> Option<Js<'d>> {
        let (params, body) = uncurriable_lambda(f, 2)?;
        if !can_inline_loop_body(body) {
            return None;
        }
        let a = self.a;
        if let Some((from, until, range_piped)) = list_range_call(xs, self.options.lang) {
            let (init_js, raw_lo, raw_hi) = match (outer_piped, range_piped) {
                (false, false) => {
                    let v = self.ordered(&[init, from, until]);
                    (v[0], v[1], v[2])
                }
                (false, true) => {
                    let v = self.ordered(&[init, until, from]);
                    let init_js = self.spill(v[0]);
                    let hi = self.spill(v[1]);
                    let lo = self.spill(v[2]);
                    (init_js, lo, hi)
                }
                (true, false) => {
                    let v = self.ordered(&[from, until, init]);
                    let lo = self.spill(v[0]);
                    let hi = self.spill(v[1]);
                    let init_js = self.spill(v[2]);
                    (init_js, lo, hi)
                }
                (true, true) => {
                    let v = self.ordered(&[until, from, init]);
                    let hi = self.spill(v[0]);
                    let lo = self.spill(v[1]);
                    let init_js = self.spill(v[2]);
                    (init_js, lo, hi)
                }
            };
            let acc = self.temp();
            self.buf.push(self.variable(&acc, init_js));
            let lo = self.spill(raw_lo);
            let hi = self.spill(raw_hi);
            let idx = self.temp();
            let loop_body = self.pure_loop_block(|g| {
                g.bind_loop_param(&params[0], g.leaf(&acc));
                g.bind_loop_param(&params[1], g.leaf(&idx));
                let next = g.expr(body);
                g.buf.push(g.assign(&acc, next));
            });
            let block = block_js(a, &loop_body);
            let doc = docvec![
                a,
                "for (let ",
                a.alloc_str(&idx),
                " = ",
                lo.at(a, Before::Assign, After::Semicolon),
                "; ",
                a.alloc_str(&idx),
                " < ",
                hi.at(a, Before::Other, After::Semicolon),
                "; ",
                a.alloc_str(&idx),
                "++) ",
                block.doc
            ];
            self.buf
                .push(Stmt::new(doc, lo.flags | hi.flags | block.flags));
            return Some(self.leaf(&acc));
        }
        let (init_js, src_js) = self.ordered_pair(init, xs, outer_piped);
        let acc = self.temp();
        self.buf.push(self.variable(&acc, init_js));
        let src = self.spill(src_js);
        let idx = self.temp();
        let loop_body = self.pure_loop_block(|g| {
            g.bind_loop_param(&params[0], g.leaf(&acc));
            let elem = g.index_expr(src, &idx);
            g.bind_loop_param(&params[1], elem);
            let next = g.expr(body);
            g.buf.push(g.assign(&acc, next));
        });
        self.push_indexed_for_src(&idx, src, &loop_body);
        Some(self.leaf(&acc))
    }

    pub(super) fn ordered_pair(
        &mut self,
        first: &Expr,
        second: &Expr,
        reverse: bool,
    ) -> (Js<'d>, Js<'d>) {
        if reverse {
            let v = self.ordered(&[second, first]);
            let s = self.spill(v[0]);
            let f = self.spill(v[1]);
            (f, s)
        } else {
            let v = self.ordered(&[first, second]);
            (v[0], v[1])
        }
    }

    pub(super) fn pure_loop_block(&mut self, f: impl FnOnce(&mut Self)) -> Vec<Stmt<'d>> {
        let saved = (
            mem::take(&mut self.buf),
            self.generator,
            self.sync,
            self.tail.take(),
        );
        self.generator = false;
        self.sync = false;
        f(self);
        let stmts = mem::replace(&mut self.buf, saved.0);
        self.generator = saved.1;
        self.sync = saved.2;
        self.tail = saved.3;
        stmts
    }

    pub(super) fn bind_loop_param(&mut self, param: &Param, val: Js<'d>) {
        self.bind_loop_pat(&param.pat, val);
    }

    pub(super) fn bind_loop_pat(&mut self, pat: &Pat, val: Js<'d>) {
        match pat {
            Pat::Bind(n) => {
                let id = names::ident(n);
                self.buf.push(self.constant(&id, val));
            }
            Pat::Wild | Pat::Lit(Lit::Unit) => {}
            pat => {
                if let Some(atom) = val.atom() {
                    self.destructure(pat, atom);
                } else {
                    let t = self.temp();
                    self.buf.push(self.constant(&t, val));
                    self.destructure(pat, &t);
                }
            }
        }
    }

    pub(super) fn index_expr(&self, src: Js<'d>, idx: &str) -> Js<'d> {
        let a = self.a;
        Js::code(
            docvec![
                a,
                src.at(a, Before::Other, After::Other),
                "[",
                a.alloc_str(idx),
                "]"
            ],
            Head::Other,
            &[src],
        )
    }

    pub(super) fn push_len(&mut self, src: Js<'d>) -> String {
        let len = self.temp();
        let len_expr = self.field(src, "length");
        let stmt = self.constant(&len, len_expr);
        self.buf.push(stmt);
        len
    }

    pub(super) fn push_indexed_for_src(&mut self, idx: &str, src: Js<'d>, loop_body: &[Stmt<'d>]) {
        let a = self.a;
        let len = self.temp();
        let len_expr = self.field(src, "length");
        let block = block_js(a, loop_body);
        let doc = docvec![
            a,
            "for (let ",
            a.alloc_str(idx),
            " = 0, ",
            a.alloc_str(&len),
            " = ",
            len_expr.at(a, Before::Assign, After::Semicolon),
            "; ",
            a.alloc_str(idx),
            " < ",
            a.alloc_str(&len),
            "; ",
            a.alloc_str(idx),
            "++) ",
            block.doc
        ];
        self.buf.push(Stmt::new(doc, len_expr.flags | block.flags));
    }

    pub(super) fn push_indexed_for(&mut self, idx: &str, len: &str, loop_body: &[Stmt<'d>]) {
        let a = self.a;
        let block = block_js(a, loop_body);
        let doc = docvec![
            a,
            "for (let ",
            a.alloc_str(idx),
            " = 0; ",
            a.alloc_str(idx),
            " < ",
            a.alloc_str(len),
            "; ",
            a.alloc_str(idx),
            "++) ",
            block.doc
        ];
        self.buf.push(Stmt::new(doc, block.flags));
    }
}
