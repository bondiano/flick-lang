//! Zero-allocation Go loop fusion when `List.all`, `List.any`, `List.count_by`,
//! `List.fold_left`, or `for` directly consumes `String.chars s`.
//!
//! Each iteration yields the exact same WTF-8 single-code-point slice as
//! `flickrt.Chars`: an inline `< 0x80` byte fast path for ASCII, and
//! `flickrt.DecodeCharLen` for multi-byte UTF-8, WTF-8 lone surrogates, and
//! malformed bytes.

use flick_ir::{Expr, ExprKind, Lit, Pat, Stage};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, Typed};
use super::layout::{StmtItem, block, if_else, single, statement};
use super::list_cb_emit::cb_is_pure;

impl<'a> Gen<'a> {
    /// Returns the string operand `s` when `e` is a direct pure call
    /// `String.chars s` (either normal or piped `s |> String.chars`).
    pub(super) fn match_string_chars<'e>(&self, e: &'e Expr) -> Option<&'e Expr> {
        let ExprKind::App {
            func,
            arg,
            stage: Stage::Pure,
            ..
        } = &e.kind
        else {
            return None;
        };
        let head = match &func.kind {
            ExprKind::Dicts(inner, dicts) if dicts.is_empty() => inner.as_ref(),
            _ => func.as_ref(),
        };
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        (self.builtin_list_foreign(module, name, 0) == Some(("flick:rt", "stringChars")))
            .then_some(arg.as_ref())
    }

    /// Fuses piped `String.chars s |> List.{all,any,count_by,fold_left} ...`
    /// before `call.rs` evaluates the piped `String.chars s` argument.
    pub(super) fn try_fused_piped_chars(
        &mut self,
        e: &Expr,
        func: &Expr,
        arg: &Expr,
    ) -> Option<Typed<'a>> {
        if !self.expand_loops() || self.generator {
            return None;
        }
        let s_expr = self.match_string_chars(arg)?;
        let (head, args) = func.spine();
        if args.iter().any(|(_, s)| *s != Stage::Pure) {
            return None;
        }
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        let (from, export) = self.builtin_list_foreign(module, name, 0)?;
        match (from, export, args.as_slice()) {
            ("flick:rt", "listAny" | "listAll", [(cb_expr, _)])
            | ("flick:Array", "countBy", [(cb_expr, _)])
                if cb_is_pure(cb_expr, 1) =>
            {
                self.try_inline_chars_pred(export, cb_expr, s_expr)
            }
            ("flick:rt", "listFold", [(cb_expr, _), (init_expr, _)]) if cb_is_pure(cb_expr, 2) => {
                let acc_ty = self
                    .go_type_of(e.ty.as_deref())
                    .or_else(|| self.go_type_of(init_expr.ty.as_deref()));
                self.try_inline_chars_fold(cb_expr, init_expr, s_expr, true, acc_ty)
            }
            _ => None,
        }
    }

    /// Builds a `for` loop stepping through every WTF-8 code point of `t_str`,
    /// binding each code-point substring to `t_el` when `Some`.
    fn chars_loop_doc(
        &mut self,
        t_str: &'a str,
        t_el: Option<&'a str>,
        body_stmts: Vec<StmtItem<'a>>,
    ) -> Document<'a> {
        let a = self.a;
        let t_i = self.temp();
        let t_n = self.temp();
        let mut stmts: Vec<StmtItem<'a>> = Vec::with_capacity(body_stmts.len() + 2);
        let (ascii_branch, non_ascii_branch) = if let Some(el) = t_el {
            stmts.push(statement(a, docvec![a, "var ", el, " string"]).into());
            (
                vec![
                    statement(a, docvec![a, el, " = ", t_str, "[", t_i, " : ", t_i, "+1]"]),
                    statement(a, docvec![a, t_i, "++"]),
                ],
                vec![
                    statement(
                        a,
                        docvec![a, t_n, " := flickrt.DecodeCharLen(", t_str, "[", t_i, ":])"],
                    ),
                    statement(
                        a,
                        docvec![a, el, " = ", t_str, "[", t_i, " : ", t_i, "+", t_n, "]"],
                    ),
                    statement(a, docvec![a, t_i, " += ", t_n]),
                ],
            )
        } else {
            (
                vec![statement(a, docvec![a, t_i, "++"])],
                vec![statement(
                    a,
                    docvec![a, t_i, " += flickrt.DecodeCharLen(", t_str, "[", t_i, ":])"],
                )],
            )
        };
        let cond = docvec![a, t_str, "[", t_i, "] < 0x80"];
        stmts.push(statement(a, if_else(a, cond, ascii_branch, non_ascii_branch)).into());
        stmts.extend(body_stmts);
        docvec![
            a,
            "for ",
            t_i,
            " := 0; ",
            t_i,
            " < len(",
            t_str,
            "); ",
            block(a, stmts)
        ]
    }

    pub(super) fn try_inline_chars_pred(
        &mut self,
        export: &str,
        cb_expr: &Expr,
        s_expr: &Expr,
    ) -> Option<Typed<'a>> {
        if !self.expand_loops() || self.generator {
            return None;
        }
        let str_gt = GoType::Scalar(Native::String);
        let bool_gt = GoType::Scalar(Native::Bool);
        let cb = self.classify_typed_unary(cb_expr, &str_gt, &bool_gt)?;
        let s_doc = self.expr_into(s_expr, Some(&str_gt)).doc;
        let a = self.a;
        let (t_str, t_res, t_el) = (self.temp(), self.temp(), self.temp());
        self.emit(docvec![a, "var ", t_str, " string = ", s_doc]);
        let (stmts, res_scalar) = if export == "countBy" {
            self.emit(docvec![a, "var ", t_res, " int32 = int32(0)"]);
            self.emit_guard(t_res);
            let (mut stmts, cond) = self.in_loop_scope(Some(t_el), |g| {
                g.emit_typed_unary_step(&cb, t_el, &str_gt, &bool_gt).doc
            });
            let inc = statement(a, docvec![a, t_res, "++"]);
            stmts.push(statement(a, docvec![a, "if ", cond, " ", block(a, [inc])]).into());
            (stmts, Native::Int)
        } else {
            let is_any = export == "listAny";
            let (init_lit, hit_lit) = if is_any {
                ("false", "true")
            } else {
                ("true", "false")
            };
            self.emit(docvec![a, "var ", t_res, " bool = ", init_lit]);
            self.emit_guard(t_res);
            let (mut stmts, cond) = self.in_loop_scope(Some(t_el), |g| {
                g.emit_typed_unary_step(&cb, t_el, &str_gt, &bool_gt).doc
            });
            let test: Document<'a> = if is_any { cond } else { docvec![a, "!", cond] };
            let hit = [
                statement(a, docvec![a, t_res, " = ", hit_lit]),
                statement(a, "break"),
            ];
            stmts.push(statement(a, docvec![a, "if ", test, " ", block(a, hit)]).into());
            (stmts, Native::Bool)
        };
        let loop_doc = self.chars_loop_doc(t_str, Some(t_el), stmts);
        self.emit(loop_doc);
        Some(Typed {
            code: self.code(t_res),
            ty: Some(GoType::Scalar(res_scalar)),
        })
    }

    pub(super) fn try_inline_chars_fold(
        &mut self,
        cb_expr: &Expr,
        init_expr: &Expr,
        s_expr: &Expr,
        piped: bool,
        acc_ty: Option<GoType>,
    ) -> Option<Typed<'a>> {
        if !self.expand_loops() || self.generator {
            return None;
        }
        let str_gt = GoType::Scalar(Native::String);
        let cb = self.classify_typed_binary(cb_expr, acc_ty.as_ref(), &str_gt)?;
        if let Some(ref at) = acc_ty {
            self.register_go_type(at);
        }
        let a = self.a;
        let (t_str, t_acc, t_el) = (self.temp(), self.temp(), self.temp());
        let acc_ty_name = self.go_type_name(acc_ty.as_ref());
        if piped {
            let s_code = self.expr_into(s_expr, Some(&str_gt));
            self.emit(docvec![a, "var ", t_str, " string = ", s_code.doc]);
            let init_code = self.expr_into(init_expr, acc_ty.as_ref());
            self.emit(docvec![
                a,
                "var ",
                t_acc,
                " ",
                acc_ty_name,
                " = ",
                init_code.doc
            ]);
        } else {
            let pair = self.ordered_into(
                &[init_expr, s_expr],
                &[acc_ty.clone(), Some(str_gt.clone())],
            );
            self.emit(docvec![
                a,
                "var ",
                t_acc,
                " ",
                acc_ty_name,
                " = ",
                pair[0].doc
            ]);
            self.emit(docvec![a, "var ", t_str, " string = ", pair[1].doc]);
        }
        self.emit_guard(t_acc);
        let (mut stmts, next_acc) = self.in_loop_scope(Some(t_el), |g| {
            g.emit_typed_fold_step(&cb, t_acc, t_el, acc_ty.as_ref(), &str_gt)
        });
        stmts.push(statement(a, docvec![a, t_acc, " = ", next_acc.doc]).into());
        let loop_doc = self.chars_loop_doc(t_str, Some(t_el), stmts);
        self.emit(loop_doc);
        Some(Typed {
            code: self.code(t_acc),
            ty: acc_ty,
        })
    }

    /// Emits an `Each` (`for`) loop directly over the WTF-8 code points of
    /// `s_expr`, avoiding any intermediate `[]string` allocation.
    pub(super) fn each_chars(
        &mut self,
        pat: &Pat,
        s_expr: &Expr,
        body: &Expr,
        stop: Option<&Expr>,
    ) {
        let a = self.a;
        let str_gt = GoType::Scalar(Native::String);
        let s_doc = self.expr_into(s_expr, Some(&str_gt)).doc;
        let t_str = self.temp();
        self.emit(docvec![a, "var ", t_str, " string = ", s_doc]);
        let wild = matches!(pat, Pat::Wild | Pat::Lit(Lit::Unit));
        let var = (!wild).then(|| self.temp());
        let saved = (
            self.go_types.clone(),
            self.local_funcs.clone(),
            self.raw_origins.clone(),
        );
        let (inner, ()) = self.block(|g| {
            if let Some(v) = var {
                g.emit_guard(v);
            }
            match pat {
                Pat::Wild | Pat::Lit(Lit::Unit) => g.discard(body),
                Pat::Bind(name) => {
                    let v = var.expect("non-wild pattern allocates a loop variable");
                    g.bind_typed(name, g.code(v), Some(str_gt.clone()));
                    g.discard(body);
                }
                _ => {
                    let v = var.expect("non-wild pattern allocates a loop variable");
                    g.arm(
                        a.text(v),
                        Some(str_gt.clone()),
                        pat,
                        &[],
                        None,
                        body,
                        Self::discard,
                    );
                }
            }
            if let Some(stop) = stop {
                let stop = g.expr_bool(stop).doc;
                g.emit(docvec![a, "if ", stop, " ", single(a, "break")]);
            }
        });
        (self.go_types, self.local_funcs, self.raw_origins) = saved;
        let loop_doc = self.chars_loop_doc(t_str, var, inner);
        if let Some(stop) = stop {
            let stop = self.expr_bool(stop).doc;
            self.emit(docvec![
                a,
                "if !",
                stop,
                " ",
                block(a, [statement(a, loop_doc)])
            ]);
        } else {
            self.emit(loop_doc);
        }
    }
}
