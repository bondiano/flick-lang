//! Dynamic multi-argument function application (`flickrt.Apply` / `Apply2` /
//! `Apply3`) with exact left-to-right evaluation order.
//!
//! Trailing `quiet` arguments batch directly into `flickrt.Apply2` / `Apply3`.
//! In release (`specialized`) mode, 2-arg and 3-arg calls with non-quiet
//! arguments test `flickrt.Fn2` / `flickrt.Fn3` before evaluating later
//! arguments so multi-arg closures avoid allocating partial-application closures
//! while 1-arg closures still execute their earlier stage before later
//! arguments are evaluated.

use std::{mem, slice};

use flick_ir::{Expr, Stage};
use flick_pretty::docvec;

use super::Gen;
use super::chains::LEFT_SPINE_SPILL_DEPTH;
use super::closures::quiet;
use super::layout::{Code, StmtItem, block, call, if_else, statement};
use super::list_cb_emit::has_var_assign;
use super::stmt::reads_variable;

/// One trailing argument to a dynamic call: either an unevaluated expression
/// (evaluated lazily at the exact semantic point) or an already-evaluated piped
/// value.
#[derive(Clone, Copy)]
pub(super) enum DynArg<'e, 'a> {
    Expr(&'e Expr, Stage),
    Ready(Code<'a>, Stage),
}

impl DynArg<'_, '_> {
    fn is_quiet(self) -> bool {
        match self {
            DynArg::Expr(e, _) => quiet(e),
            DynArg::Ready(_, _) => true,
        }
    }

    fn stage(self) -> Stage {
        match self {
            DynArg::Expr(_, s) | DynArg::Ready(_, s) => s,
        }
    }
}

impl<'a> Gen<'a> {
    /// Applies dynamic function value `v` to `rest` in strict left-to-right
    /// order, running effectful stages with `flickrt.Run`.
    pub(super) fn applied_exprs(&mut self, mut v: Code<'a>, rest: &[DynArg<'_, 'a>]) -> Code<'a> {
        let a = self.a;
        let n = rest.len();
        let saved_depth =
            (n > LEFT_SPINE_SPILL_DEPTH).then(|| mem::replace(&mut self.expr_depth, 0));
        let acc = (n > LEFT_SPINE_SPILL_DEPTH).then(|| {
            let t = self.temp();
            self.emit(docvec![a, "var ", t, " flickrt.Value = ", v]);
            v = self.code(t);
            t
        });
        let mut i = 0;
        while i < n {
            let arg0 = rest[i];
            let stage0 = arg0.stage();
            let mut stepped = false;
            if stage0 == Stage::Pure && i + 1 < n {
                let arg1 = rest[i + 1];
                let stage1 = arg1.stage();
                if arg1.is_quiet() {
                    if stage1 == Stage::Pure && i + 2 < n {
                        let arg2 = rest[i + 2];
                        if arg2.is_quiet() {
                            v = self.apply_quiet_3(v, arg0, arg1, arg2);
                            i += 3;
                            stepped = true;
                        } else if self.specialized {
                            v = self.apply_3_last_non_quiet(v, arg0, arg1, arg2);
                            i += 3;
                            stepped = true;
                        }
                    }
                    if !stepped {
                        v = self.apply_quiet_2(v, arg0, arg1);
                        i += 2;
                        stepped = true;
                    }
                } else if self.specialized {
                    if stage1 == Stage::Pure && i + 2 < n {
                        v = self.apply_3_mid_non_quiet(v, arg0, arg1, rest[i + 2]);
                        i += 3;
                    } else {
                        v = self.apply_2_non_quiet(v, arg0, arg1);
                        i += 2;
                    }
                    stepped = true;
                }
            }
            if !stepped {
                let arg_code = self.eval_after(slice::from_mut(&mut v), arg0);
                v = Code::call(call(
                    a,
                    "flickrt.Apply",
                    [self.context(), v.doc, arg_code.doc],
                ));
                if stage0 != Stage::Pure {
                    v = self.run(v);
                }
                i += 1;
            }
            if let Some(t) = acc {
                self.emit(docvec![a, t, " = ", v]);
                v = self.code(t);
            }
        }
        if let Some(d) = saved_depth {
            self.expr_depth = d;
        }
        v
    }

    fn eval_dyn(&mut self, arg: DynArg<'_, 'a>) -> Code<'a> {
        match arg {
            DynArg::Expr(e, _) => self.expr(e),
            DynArg::Ready(c, _) => c,
        }
    }

    fn eval_after(&mut self, prev: &mut [Code<'a>], arg: DynArg<'_, 'a>) -> Code<'a> {
        match arg {
            DynArg::Ready(code, _) => code,
            DynArg::Expr(e, _) => {
                let a = self.a;
                let mark = self.buf.len();
                let code = self.expr(e);
                let needs_spill = self.buf.len() > mark || reads_variable(e) || has_var_assign(e);
                if needs_spill {
                    let mut spills: Vec<StmtItem<'a>> = Vec::new();
                    for p in prev.iter_mut() {
                        if !p.atomic {
                            let t = self.temp();
                            spills.push(
                                statement(a, docvec![a, "var ", t, " flickrt.Value = ", *p]).into(),
                            );
                            spills.push(StmtItem::Guard(t));
                            *p = self.code(t);
                        }
                    }
                    self.buf.splice(mark..mark, spills);
                }
                code
            }
        }
    }

    /// Always binds `v` to a fresh `flickrt.Value` local so Go interface type
    /// assertions (`t.(flickrt.Fn2)` / `t.(flickrt.Fn3)`) always type-check.
    fn spill_value_var(&mut self, v: Code<'a>) -> &'a str {
        let t = self.temp();
        self.emit(docvec![self.a, "var ", t, " flickrt.Value = ", v]);
        t
    }

    fn apply_quiet_2(
        &mut self,
        v: Code<'a>,
        arg0: DynArg<'_, 'a>,
        arg1: DynArg<'_, 'a>,
    ) -> Code<'a> {
        let mut prev = [v, self.unit()];
        let a0 = self.eval_after(&mut prev[..1], arg0);
        prev[1] = a0;
        let a1 = self.eval_after(&mut prev, arg1);
        let mut res = Code::call(call(
            self.a,
            "flickrt.Apply2",
            [self.context(), prev[0].doc, prev[1].doc, a1.doc],
        ));
        if arg1.stage() != Stage::Pure {
            res = self.run(res);
        }
        res
    }

    fn apply_quiet_3(
        &mut self,
        v: Code<'a>,
        arg0: DynArg<'_, 'a>,
        arg1: DynArg<'_, 'a>,
        arg2: DynArg<'_, 'a>,
    ) -> Code<'a> {
        let mut prev = [v, self.unit(), self.unit()];
        let a0 = self.eval_after(&mut prev[..1], arg0);
        prev[1] = a0;
        let a1 = self.eval_after(&mut prev[..2], arg1);
        prev[2] = a1;
        let a2 = self.eval_after(&mut prev, arg2);
        let mut res = Code::call(call(
            self.a,
            "flickrt.Apply3",
            [
                self.context(),
                prev[0].doc,
                prev[1].doc,
                prev[2].doc,
                a2.doc,
            ],
        ));
        if arg2.stage() != Stage::Pure {
            res = self.run(res);
        }
        res
    }

    fn apply_2_non_quiet(
        &mut self,
        v: Code<'a>,
        arg0: DynArg<'_, 'a>,
        arg1: DynArg<'_, 'a>,
    ) -> Code<'a> {
        let a = self.a;
        let t_f = self.spill_value_var(v);
        let a0 = self.eval_dyn(arg0);
        let t_a = self.spill(a0);
        let t_fn = self.temp();
        let t_ok = self.temp();
        let t_part = self.temp();
        let fb = self.context();
        self.emit(docvec![a, t_fn, ", ", t_ok, " := ", t_f, ".(flickrt.Fn2)"]);
        self.emit(docvec![a, "var ", t_part, " flickrt.Value"]);
        let fallback = statement(
            a,
            docvec![
                a,
                t_part,
                " = ",
                call(a, "flickrt.Apply", [fb, a.text(t_f), t_a.doc])
            ],
        );
        self.emit(docvec![a, "if !", t_ok, " ", block(a, [fallback])]);
        let a1 = self.eval_dyn(arg1);
        let t_b = self.spill(a1);
        let t_res = self.temp();
        self.emit(docvec![a, "var ", t_res, " flickrt.Value"]);
        self.emit_guard(t_res);
        let fast = statement(
            a,
            docvec![a, t_res, " = ", call(a, t_fn, [fb, t_a.doc, t_b.doc])],
        );
        let slow = statement(
            a,
            docvec![
                a,
                t_res,
                " = ",
                call(a, "flickrt.Apply", [fb, a.text(t_part), t_b.doc])
            ],
        );
        self.emit(if_else(a, a.text(t_ok), [fast], [slow]));
        let mut res = self.code(t_res);
        if arg1.stage() != Stage::Pure {
            res = self.run(res);
        }
        res
    }

    fn apply_3_last_non_quiet(
        &mut self,
        v: Code<'a>,
        arg0: DynArg<'_, 'a>,
        arg1: DynArg<'_, 'a>,
        arg2: DynArg<'_, 'a>,
    ) -> Code<'a> {
        let a = self.a;
        let t_f = self.spill_value_var(v);
        let a0 = self.eval_dyn(arg0);
        let t_a = self.spill(a0);
        let a1 = self.eval_dyn(arg1);
        let t_b = self.spill(a1);
        let t_fn = self.temp();
        let t_ok = self.temp();
        let t_part = self.temp();
        let fb = self.context();
        self.emit(docvec![a, t_fn, ", ", t_ok, " := ", t_f, ".(flickrt.Fn3)"]);
        self.emit(docvec![a, "var ", t_part, " flickrt.Value"]);
        let fallback = statement(
            a,
            docvec![
                a,
                t_part,
                " = ",
                call(a, "flickrt.Apply2", [fb, a.text(t_f), t_a.doc, t_b.doc])
            ],
        );
        self.emit(docvec![a, "if !", t_ok, " ", block(a, [fallback])]);
        let a2 = self.eval_dyn(arg2);
        let t_c = self.spill(a2);
        let t_res = self.temp();
        self.emit(docvec![a, "var ", t_res, " flickrt.Value"]);
        self.emit_guard(t_res);
        let fast = statement(
            a,
            docvec![
                a,
                t_res,
                " = ",
                call(a, t_fn, [fb, t_a.doc, t_b.doc, t_c.doc])
            ],
        );
        let slow = statement(
            a,
            docvec![
                a,
                t_res,
                " = ",
                call(a, "flickrt.Apply", [fb, a.text(t_part), t_c.doc])
            ],
        );
        self.emit(if_else(a, a.text(t_ok), [fast], [slow]));
        let mut res = self.code(t_res);
        if arg2.stage() != Stage::Pure {
            res = self.run(res);
        }
        res
    }

    fn apply_3_mid_non_quiet(
        &mut self,
        v: Code<'a>,
        arg0: DynArg<'_, 'a>,
        arg1: DynArg<'_, 'a>,
        arg2: DynArg<'_, 'a>,
    ) -> Code<'a> {
        let a = self.a;
        let t_f = self.spill_value_var(v);
        let a0 = self.eval_dyn(arg0);
        let t_a = self.spill(a0);
        let t_fn3 = self.temp();
        let t_ok3 = self.temp();
        let t_part1 = self.temp();
        let fb = self.context();
        self.emit(docvec![
            a,
            t_fn3,
            ", ",
            t_ok3,
            " := ",
            t_f,
            ".(flickrt.Fn3)"
        ]);
        self.emit(docvec![a, "var ", t_part1, " flickrt.Value"]);
        let step1 = statement(
            a,
            docvec![
                a,
                t_part1,
                " = ",
                call(a, "flickrt.Apply", [fb, a.text(t_f), t_a.doc])
            ],
        );
        self.emit(docvec![a, "if !", t_ok3, " ", block(a, [step1])]);
        let a1 = self.eval_dyn(arg1);
        let t_b = self.spill(a1);
        if arg2.is_quiet() {
            let a2 = self.eval_dyn(arg2);
            let t_c = self.spill(a2);
            let t_res = self.temp();
            self.emit(docvec![a, "var ", t_res, " flickrt.Value"]);
            self.emit_guard(t_res);
            let fast = statement(
                a,
                docvec![
                    a,
                    t_res,
                    " = ",
                    call(a, t_fn3, [fb, t_a.doc, t_b.doc, t_c.doc])
                ],
            );
            let slow = statement(
                a,
                docvec![
                    a,
                    t_res,
                    " = ",
                    call(a, "flickrt.Apply2", [fb, a.text(t_part1), t_b.doc, t_c.doc])
                ],
            );
            self.emit(if_else(a, a.text(t_ok3), [fast], [slow]));
            let mut res = self.code(t_res);
            if arg2.stage() != Stage::Pure {
                res = self.run(res);
            }
            return res;
        }
        self.apply_3_tail_non_quiet(t_fn3, t_ok3, t_part1, t_a, t_b, arg2)
    }

    fn apply_3_tail_non_quiet(
        &mut self,
        t_fn3: &'a str,
        t_ok3: &'a str,
        t_part1: &'a str,
        t_a: Code<'a>,
        t_b: Code<'a>,
        arg2: DynArg<'_, 'a>,
    ) -> Code<'a> {
        let a = self.a;
        let fb = self.context();
        let t_fn2 = self.temp();
        let t_ok2 = self.temp();
        let t_part2 = self.temp();
        self.emit(docvec![a, "var ", t_fn2, " flickrt.Fn2"]);
        self.emit(docvec![a, "var ", t_ok2, " bool"]);
        self.emit(docvec![a, "var ", t_part2, " flickrt.Value"]);
        let step2_inner = statement(
            a,
            docvec![
                a,
                t_part2,
                " = ",
                call(a, "flickrt.Apply", [fb, a.text(t_part1), t_b.doc])
            ],
        );
        let step2_stmts = [
            statement(
                a,
                docvec![a, t_fn2, ", ", t_ok2, " = ", t_part1, ".(flickrt.Fn2)"],
            ),
            statement(a, docvec![a, "if !", t_ok2, " ", block(a, [step2_inner])]),
        ];
        self.emit(docvec![a, "if !", t_ok3, " ", block(a, step2_stmts)]);
        let a2 = self.eval_dyn(arg2);
        let t_c = self.spill(a2);
        let t_res = self.temp();
        self.emit(docvec![a, "var ", t_res, " flickrt.Value"]);
        self.emit_guard(t_res);
        let fast3 = statement(
            a,
            docvec![
                a,
                t_res,
                " = ",
                call(a, t_fn3, [fb, t_a.doc, t_b.doc, t_c.doc])
            ],
        );
        let fast2 = statement(
            a,
            docvec![a, t_res, " = ", call(a, t_fn2, [fb, t_b.doc, t_c.doc])],
        );
        let slow = statement(
            a,
            docvec![
                a,
                t_res,
                " = ",
                call(a, "flickrt.Apply", [fb, a.text(t_part2), t_c.doc])
            ],
        );
        self.emit(docvec![
            a,
            "if ",
            t_ok3,
            " ",
            block(a, [fast3]),
            " else if ",
            t_ok2,
            " ",
            block(a, [fast2]),
            " else ",
            block(a, [slow])
        ]);
        let mut res = self.code(t_res);
        if arg2.stage() != Stage::Pure {
            res = self.run(res);
        }
        res
    }
}
