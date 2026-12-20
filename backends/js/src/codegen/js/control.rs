//! Local loop control: direct native `while`/`break`/`continue` for structured
//! single-level loops (`#2249`), falling back to completion flags (`loops::lower`)
//! for expression-position, multi-level, or handler-crossing exits.

use super::{
    Gen,
    doc::{After, Before, Js, MULTILINE, Stmt, block, stmt_flags},
};
use crate::codegen::loops;
use crate::ir::{Expr, ExprKind};
use flick_pretty::docvec;

pub(super) struct DirectLoopFrame {
    id: String,
    result: Option<String>,
    switch_depth: usize,
    label: Option<String>,
    used_label: bool,
}

impl<'d> Gen<'_, 'd> {
    pub(super) fn loop_expr(&mut self, e: &Expr) -> Js<'d> {
        match &e.kind {
            ExprKind::ControlLoop {
                id,
                condition,
                body,
                iterable,
            } => {
                if let Some(info) = loops::direct_loop(id, condition.as_deref(), body, *iterable) {
                    if info.has_value_break {
                        let r = self.temp();
                        self.buf.push(self.declare(&r));
                        self.emit_direct_loop(id, condition.as_deref(), body, Some(r.clone()));
                        return self.leaf(&r);
                    }
                    self.emit_direct_loop(id, condition.as_deref(), body, None);
                    return self.leaf("undefined");
                }
                let lowered = loops::lower(
                    self.options.lang,
                    id,
                    condition.as_deref(),
                    body,
                    *iterable,
                    e.span,
                );
                self.expr(&lowered)
            }
            ExprKind::LoopExit { .. } => unreachable!("loop exits are lowered with their loop"),
            ExprKind::Loop { condition, body } => {
                let a = self.a;
                let (stmts, ()) = self.block(|g| {
                    let condition = g.expr(condition);
                    g.buf.push(Stmt::new(
                        docvec![
                            a,
                            "if (!(",
                            condition.at(a, Before::Delimiter, After::Delimiter),
                            ")) break;"
                        ],
                        condition.flags,
                    ));
                    g.discard(body);
                });
                self.buf.push(Stmt::new(
                    docvec![a, "while (true) ", block(a, &stmts)],
                    stmt_flags(&stmts) | MULTILINE,
                ));
                self.leaf("undefined")
            }
            _ => unreachable!("loop expression"),
        }
    }

    pub(super) fn control_loop_discard(&mut self, e: &Expr) {
        let ExprKind::ControlLoop {
            id,
            condition,
            body,
            iterable,
        } = &e.kind
        else {
            unreachable!("control_loop_discard called on non-ControlLoop");
        };
        if loops::direct_loop(id, condition.as_deref(), body, *iterable).is_some() {
            self.emit_direct_loop(id, condition.as_deref(), body, None);
        } else {
            let lowered = loops::lower(
                self.options.lang,
                id,
                condition.as_deref(),
                body,
                *iterable,
                e.span,
            );
            self.discard(&lowered);
        }
    }

    fn emit_direct_loop(
        &mut self,
        id: &str,
        condition: Option<&Expr>,
        body: &Expr,
        result: Option<String>,
    ) {
        let a = self.a;
        self.direct_loops.push(DirectLoopFrame {
            id: id.to_owned(),
            result,
            switch_depth: self.switch_depth,
            label: None,
            used_label: false,
        });
        let (stmts, ()) = self.block(|g| {
            if let Some(condition) = condition {
                let condition = g.expr(condition);
                g.buf.push(Stmt::new(
                    docvec![
                        a,
                        "if (!(",
                        condition.at(a, Before::Delimiter, After::Delimiter),
                        ")) break;"
                    ],
                    condition.flags,
                ));
            }
            g.discard(body);
        });
        let frame = self.direct_loops.pop().expect("matched direct loop frame");
        let loop_doc = if let Some(label) = frame.label.filter(|_| frame.used_label) {
            docvec![a, a.alloc_str(&label), ": while (true) ", block(a, &stmts)]
        } else {
            docvec![a, "while (true) ", block(a, &stmts)]
        };
        self.buf
            .push(Stmt::new(loop_doc, stmt_flags(&stmts) | MULTILINE));
    }

    pub(super) fn emit_direct_loop_exit(&mut self, id: &str, value: Option<&Expr>) {
        let idx = self
            .direct_loops
            .iter()
            .rposition(|f| f.id == id)
            .expect("direct loop exit must match an enclosing direct loop");
        let result = self.direct_loops[idx].result.clone();
        if let Some(val) = value {
            if let Some(r) = result {
                let v = self.expr(val);
                self.buf.push(self.assign(&r, v));
            } else {
                self.discard(val);
            }
            if self.switch_depth > self.direct_loops[idx].switch_depth {
                let label = if let Some(existing) = &self.direct_loops[idx].label {
                    existing.clone()
                } else {
                    self.temps += 1;
                    let fresh = format!("$l{}", self.temps);
                    self.direct_loops[idx].label = Some(fresh.clone());
                    fresh
                };
                self.direct_loops[idx].used_label = true;
                self.buf.push(self.line(&format!("break {label};")));
            } else {
                self.buf.push(self.line("break;"));
            }
        } else {
            self.buf.push(self.line("continue;"));
        }
    }
}
