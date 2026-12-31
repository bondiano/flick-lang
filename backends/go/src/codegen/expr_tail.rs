use flick_ir::{BinOp, Expr, ExprKind};
use flick_pretty::{Document, docvec};

use super::Gen;
use super::decide::ArmOut;
use super::layout::{Code, if_else, single};

impl<'a> Gen<'a> {
    /// Emits `e` in tail position: its value is returned.
    pub(super) fn tail_expr(&mut self, e: &Expr) {
        if self.try_exit_tail_session(e) || self.try_exit_tail_list_append(e) {
            return;
        }
        match &e.kind {
            ExprKind::Block(stmts, result) => {
                self.tail_block_expr(e, stmts, result);
            }
            ExprKind::If(cond, then, other) => {
                let test = self.expr_bool(cond).doc;
                let saved_funcs = self.local_funcs.clone();
                let (then, ()) = self.block(|g| g.tail_expr(then));
                self.local_funcs = saved_funcs.clone();
                let (other, ()) = self.block(|g| g.tail_expr(other));
                self.local_funcs = saved_funcs;
                self.emit(if_else(self.a, test, then, other));
            }
            ExprKind::Match(scrutinee, arms) => {
                if self.try_special_match_tail(scrutinee, arms) {
                    return;
                }
                let s = self.expr_typed(scrutinee);
                let s = self.spill_typed(s);
                self.arms(s.code.doc, s.ty.as_ref(), arms, &ArmOut::Return);
            }
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or), lhs, rhs) if self.jumps_in(rhs) => {
                self.tail_logic(*op, lhs, rhs);
            }
            _ if self.jump(e) => {}
            _ => {
                self.line(e.span);
                let ret = self.returns.clone();
                let v = self.expr_into(e, ret.as_ref());
                self.emit(docvec![self.a, "return ", v]);
            }
        }
    }

    /// `lhs && rhs` or `lhs || rhs` in tail position, its right operand a
    /// jump: the left one decides first.
    fn tail_logic(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr) {
        let a = self.a;
        let l = self.expr_bool(lhs);
        let (not, value) = if op == BinOp::And {
            ("!", "false")
        } else {
            ("", "true")
        };
        let test = docvec![a, not, l.doc];
        self.emit(docvec![
            a,
            "if ",
            test,
            " ",
            single(a, docvec![a, "return ", value])
        ]);
        self.tail_expr(rhs);
    }

    /// Each label, then its value, as one item of a list.
    pub(super) fn entries(
        &self,
        fields: &[(String, Expr)],
        values: Vec<Code<'a>>,
    ) -> Vec<Document<'a>> {
        fields
            .iter()
            .zip(values)
            .map(|((label, _), v)| docvec![self.a, self.string(label), ", ", v])
            .collect()
    }
}
