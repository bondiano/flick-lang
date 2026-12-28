//! Loop control (`loop`, `while`, `break`, `continue`, labeled exits).

use super::{Checker, LoopFrame};
use crate::diagnostics::{Diagnostic, codes};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::lang::Lang;
use crate::types::proofs::{ExitKind, LoopKind};
use crate::types::ty::Type;

impl Checker<'_> {
    pub fn enter_loop_node(&mut self, node: &Node, result: Type, value: bool) {
        let label_token = node.child_tokens().find(|t| t.kind == K::Label);
        let label = label_token.map(|t| {
            let text = t.text(self.text);
            text.strip_prefix('\'').unwrap_or(text).to_owned()
        });
        if let Some(ref name) = label {
            let current_apart = self.cx.mutation.apart.len();
            let current_settled = self.cx.mutation.settled.len();
            if self.cx.mutation.loops.iter().any(|f| {
                f.apart_depth == current_apart
                    && f.settled_depth == current_settled
                    && f.label.as_ref() == Some(name)
            }) {
                let span = label_token.map_or_else(|| self.span(node), |t| self.token_span(t));
                self.error(
                    codes::T071,
                    span,
                    format!("duplicate loop label `'{name}` in the same scope"),
                );
            }
        }
        self.cx.mutation.loops.push(LoopFrame {
            label,
            apart_depth: self.cx.mutation.apart.len(),
            settled_depth: self.cx.mutation.settled.len(),
            result,
            accepts_value: value,
        });
        self.proof_enter_loop(node);
    }

    pub fn leave_loop(&mut self) {
        if let Some(frame) = self.cx.mutation.loops.pop() {
            let kind = if frame.accepts_value {
                LoopKind::Infinite
            } else {
                LoopKind::Conditional
            };
            self.proof_leave_loop(kind);
        }
    }

    pub fn control_loop(&mut self, node: &Node, expected: Option<&Type>) -> Type {
        let result = if node.kind == K::WhileExpr {
            Type::lang(Lang::Unit)
        } else {
            expected.cloned().unwrap_or_else(|| self.fresh())
        };
        let mut children = node.nodes();
        let loop_mark = self.cx.locals.len();
        self.enter_loop_node(node, result.clone(), node.kind == K::LoopExpr);
        self.ownership_enter_loop(loop_mark);
        let cond_fact = if node.kind == K::WhileExpr
            && let Some(c) = children.next()
        {
            self.check(c, &Type::lang(Lang::Bool));
            self.proof_condition(c)
        } else {
            None
        };
        if let Some(body) = children.next() {
            self.proof_push_fact(cond_fact.as_ref(), true);
            self.check(body, &Type::lang(Lang::Unit));
            self.proof_finish_loop_body();
        }
        self.ownership_leave_loop(node.kind == K::LoopExpr, self.span(node));
        self.leave_loop();
        if let Some(expected) = expected {
            self.expect(&result, expected, self.span(node));
        }
        result
    }

    pub fn loop_exit(&mut self, node: &Node) -> Type {
        let label_token = node.child_tokens().find(|t| t.kind == K::Label);
        let label = label_token.map(|t| {
            t.text(self.text)
                .strip_prefix('\'')
                .unwrap_or_else(|| t.text(self.text))
        });
        let target = if let Some(target_label) = label {
            let found = self
                .cx
                .mutation
                .loops
                .iter()
                .rposition(|f| f.label.as_deref() == Some(target_label));
            if let Some(idx) = found {
                let frame = &self.cx.mutation.loops[idx];
                if frame.apart_depth != self.cx.mutation.apart.len()
                    || frame.settled_depth != self.cx.mutation.settled.len()
                {
                    let message = "`break` and `continue` cannot cross function, task, or comprehension boundaries";
                    let d = Diagnostic::error(codes::T071, message, self.span(node));
                    let d = self.use_note(d, frame.apart_depth);
                    self.diagnostics.push(d);
                    None
                } else {
                    Some((idx, frame.clone()))
                }
            } else {
                self.error(
                    codes::T071,
                    self.span(node),
                    format!("no enclosing loop labeled `'{target_label}`"),
                );
                None
            }
        } else {
            let idx = self.cx.mutation.loops.len().checked_sub(1);
            let target = idx.and_then(|i| {
                let frame = &self.cx.mutation.loops[i];
                (frame.apart_depth == self.cx.mutation.apart.len()
                    && frame.settled_depth == self.cx.mutation.settled.len())
                .then(|| (i, frame.clone()))
            });
            if target.is_none() {
                let message = "`break` and `continue` need an enclosing loop in the same function";
                let d = Diagnostic::error(codes::T071, message, self.span(node));
                let d = match self.cx.mutation.loops.last() {
                    Some(frame) => self.use_note(d, frame.apart_depth),
                    None => d,
                };
                self.diagnostics.push(d);
            }
            target
        };

        if let Some((target_idx, frame)) = target {
            let is_break = node.kind == K::BreakExpr;
            if is_break {
                if let Some(e) = node.nodes().next() {
                    if !frame.accepts_value {
                        self.error(
                            codes::T071,
                            self.span(node),
                            "only `loop` accepts `break value`",
                        );
                    }
                    self.check(e, &frame.result);
                } else {
                    self.expect(&Type::lang(Lang::Unit), &frame.result, self.span(node));
                }
            }
            let kind = if is_break {
                ExitKind::Break
            } else {
                ExitKind::Continue
            };
            self.proof_on_loop_exit(target_idx, kind);
            self.ownership_on_loop_exit(is_break, self.span(node));
        }
        self.fresh()
    }
}
