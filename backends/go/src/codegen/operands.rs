//! Operands compiled in the order they are written. An operand whose code
//! needs statements spills the operands before it into temporaries.

use flick_backend_support::operands::movable;
use flick_ir::Expr;
use flick_pretty::docvec;

use super::Gen;
use super::go_type::{GoType, Typed, Want};
use super::layout::{Code, StmtItem, statement};
use super::stmt::{plain, reads_variable};

/// Maximum inline expression nesting depth before spilling operands to
/// temporaries so nested calls produce linear Go output (#2382).
const NEST_SPILL_DEPTH: u16 = 8;

impl<'a> Gen<'a> {
    /// Compiles expressions in order for erased `flickrt.Value` positions.
    pub(super) fn ordered(&mut self, exprs: &[&Expr]) -> Vec<Code<'a>> {
        let wants = vec![None; exprs.len()];
        self.ordered_into(exprs, &wants)
    }

    /// Compiles expressions in order, each into its requested `GoType` (`None`
    /// means erased `flickrt.Value`). An operand whose code needs statements
    /// spills earlier non-atomic operands into temporaries of their exact Go type.
    pub(super) fn ordered_into(
        &mut self,
        exprs: &[&Expr],
        wants: &[Option<GoType>],
    ) -> Vec<Code<'a>> {
        let typed = self.ordered_typed(None, exprs, wants);
        typed.into_iter().map(|t| t.code).collect()
    }

    /// [`ordered_into`](Self::ordered_into) for code that reads the operands
    /// in another order than written: an operand is spilled unless it, or
    /// every operand after it, is [`movable`], so effects and defects keep
    /// the written order.
    pub(super) fn ordered_into_spilled(
        &mut self,
        exprs: &[&Expr],
        wants: &[Option<GoType>],
    ) -> Vec<Code<'a>> {
        let mut typed = self.ordered_typed(None, exprs, wants);
        for i in 0..exprs.len().saturating_sub(1) {
            if !movable(exprs[i]) && !exprs[i + 1..].iter().all(|e| movable(e)) {
                typed[i] = self.spill_typed(typed[i].clone());
            }
        }
        typed.into_iter().map(|t| t.code).collect()
    }

    /// [`ordered`](Self::ordered) for code that reads the operands in another
    /// order than written, as [`ordered_into_spilled`](Self::ordered_into_spilled).
    pub(super) fn ordered_spilled(&mut self, exprs: &[&Expr]) -> Vec<Code<'a>> {
        let wants = vec![None; exprs.len()];
        self.ordered_into_spilled(exprs, &wants)
    }

    /// [`ordered_into`](Self::ordered_into) keeping the Go types, with the
    /// first operand compiled to `first` already when it is given.
    pub(super) fn ordered_typed(
        &mut self,
        mut first: Option<Typed<'a>>,
        exprs: &[&Expr],
        wants: &[Option<GoType>],
    ) -> Vec<Typed<'a>> {
        let a = self.a;
        let mut out: Vec<Typed<'a>> = Vec::new();
        let reads: Vec<bool> = exprs.iter().map(|e| reads_variable(e)).collect();
        for (i, e) in exprs.iter().enumerate() {
            let mark = self.buf.len();
            let want = wants.get(i).and_then(Option::as_ref);
            let mut go = match first.take() {
                Some(go) => go,
                None => self.eval(e, Want::of(want)),
            };
            let later = (i + 1..exprs.len())
                .any(|j| (!plain(e) && reads[j]) || (reads[i] && !plain(exprs[j])));
            if (later || self.expr_depth >= NEST_SPILL_DEPTH) && !go.code.atomic {
                let t = self.temp();
                if let Some(gt) = &go.ty {
                    self.register_go_type(gt);
                }
                let ty = self.go_type_name(go.ty.as_ref());
                self.emit(docvec![a, "var ", t, " ", ty, " = ", go.code]);
                self.emit_guard(t);
                go.code = self.code(t);
            }
            if self.buf.len() > mark {
                let mut spills: Vec<StmtItem<'a>> = Vec::new();
                for prev in &mut out {
                    if !prev.code.atomic {
                        let t = self.temp();
                        if let Some(gt) = &prev.ty {
                            self.register_go_type(gt);
                        }
                        let ty = self.go_type_name(prev.ty.as_ref());
                        spills.push(
                            statement(a, docvec![a, "var ", t, " ", ty, " = ", prev.code]).into(),
                        );
                        spills.push(StmtItem::Guard(t));
                        prev.code = self.code(t);
                    }
                }
                self.buf.splice(mark..mark, spills);
            }
            out.push(go);
        }
        out
    }
}
