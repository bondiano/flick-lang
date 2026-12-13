//! Iterative [`SpecExpr`] node counting and constant-stack [`Drop`] teardown
//! so deep expression spines (e.g. multi-thousand-term `Binary` chains) never
//! overflow a WebAssembly guest's call stack.

use std::mem;

use super::ir::{SpecExpr, SpecExprKind, SpecStmt};

/// Structural counts accumulated over a lowered [`SpecExpr`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct ExprCounts {
    pub box_count: usize,
    pub unbox_count: usize,
    pub runtime_dict_calls: usize,
    pub offset_field_reads: usize,
    pub label_field_reads: usize,
    pub node_count: usize,
}

impl ExprCounts {
    /// Deterministic byte estimate of the emitted IR (used for budget checks
    /// and [`super::SpecializeStats::estimated_output_bytes`]).
    pub(crate) fn estimated_bytes(&self) -> usize {
        self.node_count.saturating_mul(32)
    }

    pub(crate) fn add_assign(&mut self, other: &Self) {
        self.box_count += other.box_count;
        self.unbox_count += other.unbox_count;
        self.runtime_dict_calls += other.runtime_dict_calls;
        self.offset_field_reads += other.offset_field_reads;
        self.label_field_reads += other.label_field_reads;
        self.node_count += other.node_count;
    }
}

/// Iteratively counts nodes, boxing coercions, runtime dictionary calls, and
/// record field access modes in `root`.
pub(crate) fn count_expr(root: &SpecExpr, out: &mut ExprCounts) {
    let mut stack = vec![root];
    while let Some(expr) = stack.pop() {
        out.node_count += 1;
        push_count_children(expr, out, &mut stack);
    }
}

fn push_count_children<'a>(
    expr: &'a SpecExpr,
    out: &mut ExprCounts,
    stack: &mut Vec<&'a SpecExpr>,
) {
    match &expr.kind {
        SpecExprKind::Box { expr: inner, .. } => {
            out.box_count += 1;
            stack.push(inner);
        }
        SpecExprKind::Unbox { expr: inner, .. } => {
            out.unbox_count += 1;
            stack.push(inner);
        }
        SpecExprKind::MethodCall { .. } => {
            out.runtime_dict_calls += 1;
        }
        SpecExprKind::FieldOffset { record, .. } => {
            out.offset_field_reads += 1;
            stack.push(record);
        }
        SpecExprKind::FieldByLabel { record, .. } => {
            out.label_field_reads += 1;
            stack.push(record);
        }
        SpecExprKind::UpdateOffset { record, fields } => {
            out.offset_field_reads += fields.len();
            stack.push(record);
            for (_, _, _, v) in fields {
                stack.push(v);
            }
        }
        SpecExprKind::UpdateByLabel { record, fields } => {
            out.label_field_reads += fields.len();
            stack.push(record);
            for (_, v) in fields {
                stack.push(v);
            }
        }
        SpecExprKind::RecordOverlay(l, r)
        | SpecExprKind::App {
            func: l, arg: r, ..
        }
        | SpecExprKind::Binary(_, l, r)
        | SpecExprKind::WithOwnerEvidence(l, r) => {
            stack.push(l);
            stack.push(r);
        }
        SpecExprKind::Lambda { body, .. }
        | SpecExprKind::Abstract(_, body)
        | SpecExprKind::Dicts(body, _)
        | SpecExprKind::Not(body)
        | SpecExprKind::Unwrap(body)
        | SpecExprKind::Neg(_, body)
        | SpecExprKind::Ignore(body)
        | SpecExprKind::Await(body)
        | SpecExprKind::Task(body)
        | SpecExprKind::Within(_, body)
        | SpecExprKind::Lift(body, _)
        | SpecExprKind::Yield(body) => stack.push(body),
        SpecExprKind::Tuple(items)
        | SpecExprKind::List(items)
        | SpecExprKind::Storage(_, items, _) => {
            stack.extend(items.iter());
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            for (_, v) in fields {
                stack.push(v);
            }
        }
        other => push_count_control(other, stack),
    }
}

fn push_count_control<'a>(kind: &'a SpecExprKind, stack: &mut Vec<&'a SpecExpr>) {
    match kind {
        SpecExprKind::Block(stmts, tail) => {
            for stmt in stmts {
                match stmt {
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Var { value, .. }
                    | SpecStmt::Assign(_, value)
                    | SpecStmt::Fun { value, .. }
                    | SpecStmt::Expr(value) => stack.push(value),
                }
            }
            stack.push(tail);
        }
        SpecExprKind::If(c, t, e) => {
            stack.push(c);
            stack.push(t);
            stack.push(e);
        }
        SpecExprKind::Match(s, arms) => {
            stack.push(s);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    stack.push(g);
                }
                stack.push(&arm.body);
            }
        }
        SpecExprKind::Generate { body, limit, .. }
        | SpecExprKind::ControlLoop {
            body,
            condition: limit,
            ..
        } => {
            if let Some(l) = limit {
                stack.push(l);
            }
            stack.push(body);
        }
        SpecExprKind::Each {
            stop, source, body, ..
        } => {
            if let Some(s) = stop {
                stack.push(s);
            }
            stack.push(source);
            stack.push(body);
        }
        SpecExprKind::Loop { condition, body } => {
            stack.push(condition);
            stack.push(body);
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => stack.push(v),
        SpecExprKind::Handle(h) => {
            for eff in &h.effects {
                for op in &eff.operations {
                    stack.push(&op.function);
                }
            }
            stack.push(&h.body);
            if let Some(ret) = &h.ret {
                stack.push(ret);
            }
            for arm in &h.errors {
                if let Some(g) = &arm.guard {
                    stack.push(g);
                }
                stack.push(&arm.body);
            }
        }
        _ => {}
    }
}

fn is_leaf_kind(kind: &SpecExprKind) -> bool {
    matches!(
        kind,
        SpecExprKind::CallDirect { .. }
            | SpecExprKind::CallFallback { .. }
            | SpecExprKind::CallForeign { .. }
            | SpecExprKind::MethodCall { .. }
            | SpecExprKind::Construct { .. }
            | SpecExprKind::Lit(_)
            | SpecExprKind::Local(_)
            | SpecExprKind::Var(_)
            | SpecExprKind::Perform { .. }
            | SpecExprKind::ServiceTag(_)
            | SpecExprKind::Label(_)
            | SpecExprKind::ReadOwnerEvidence
    )
}

impl Drop for SpecExpr {
    fn drop(&mut self) {
        if is_leaf_kind(&self.kind) {
            return;
        }
        let mut stack = Vec::new();
        let first = mem::replace(&mut self.kind, SpecExprKind::ReadOwnerEvidence);
        drain_children(first, &mut stack);
        while let Some(mut child) = stack.pop() {
            if !is_leaf_kind(&child.kind) {
                let kind = mem::replace(&mut child.kind, SpecExprKind::ReadOwnerEvidence);
                drain_children(kind, &mut stack);
            }
        }
    }
}

fn drain_children(kind: SpecExprKind, stack: &mut Vec<SpecExpr>) {
    match kind {
        SpecExprKind::Box { expr, .. }
        | SpecExprKind::Unbox { expr, .. }
        | SpecExprKind::FieldOffset { record: expr, .. }
        | SpecExprKind::FieldByLabel { record: expr, .. }
        | SpecExprKind::Lambda { body: expr, .. }
        | SpecExprKind::Abstract(_, expr)
        | SpecExprKind::Dicts(expr, _)
        | SpecExprKind::Not(expr)
        | SpecExprKind::Unwrap(expr)
        | SpecExprKind::Neg(_, expr)
        | SpecExprKind::Ignore(expr)
        | SpecExprKind::Await(expr)
        | SpecExprKind::Task(expr)
        | SpecExprKind::Within(_, expr)
        | SpecExprKind::Lift(expr, _)
        | SpecExprKind::Yield(expr) => stack.push(*expr),
        SpecExprKind::UpdateOffset { record, fields } => {
            stack.push(*record);
            for (_, _, _, v) in fields {
                stack.push(v);
            }
        }
        SpecExprKind::UpdateByLabel { record, fields } => {
            stack.push(*record);
            for (_, v) in fields {
                stack.push(v);
            }
        }
        SpecExprKind::RecordOverlay(l, r)
        | SpecExprKind::App {
            func: l, arg: r, ..
        }
        | SpecExprKind::Binary(_, l, r)
        | SpecExprKind::WithOwnerEvidence(l, r) => {
            stack.push(*l);
            stack.push(*r);
        }
        SpecExprKind::Tuple(items)
        | SpecExprKind::List(items)
        | SpecExprKind::Storage(_, items, _) => {
            stack.extend(items);
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            for (_, v) in fields {
                stack.push(v);
            }
        }
        other => drain_control_children(other, stack),
    }
}

fn drain_control_children(kind: SpecExprKind, stack: &mut Vec<SpecExpr>) {
    match kind {
        SpecExprKind::Block(stmts, tail) => {
            for stmt in stmts {
                match stmt {
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Var { value, .. }
                    | SpecStmt::Assign(_, value)
                    | SpecStmt::Fun { value, .. }
                    | SpecStmt::Expr(value) => stack.push(value),
                }
            }
            stack.push(*tail);
        }
        SpecExprKind::If(c, t, e) => {
            stack.push(*c);
            stack.push(*t);
            stack.push(*e);
        }
        SpecExprKind::Match(s, arms) => {
            stack.push(*s);
            for arm in arms {
                if let Some(g) = arm.guard {
                    stack.push(g);
                }
                stack.push(arm.body);
            }
        }
        SpecExprKind::Generate { body, limit, .. }
        | SpecExprKind::ControlLoop {
            body,
            condition: limit,
            ..
        } => {
            if let Some(l) = limit {
                stack.push(*l);
            }
            stack.push(*body);
        }
        SpecExprKind::Each {
            stop, source, body, ..
        } => {
            if let Some(s) = stop {
                stack.push(*s);
            }
            stack.push(*source);
            stack.push(*body);
        }
        SpecExprKind::Loop { condition, body } => {
            stack.push(*condition);
            stack.push(*body);
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => stack.push(*v),
        SpecExprKind::Handle(h) => {
            let h = *h;
            for eff in h.effects {
                for op in eff.operations {
                    stack.push(op.function);
                }
            }
            stack.push(h.body);
            if let Some(ret) = h.ret {
                stack.push(ret);
            }
            for arm in h.errors {
                if let Some(g) = arm.guard {
                    stack.push(g);
                }
                stack.push(arm.body);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use std::thread::Builder;

    use flick_ir::{Arith, BinOp, FileId, Lit, Num, Span};

    use super::{ExprCounts, SpecExpr, SpecExprKind, count_expr};

    #[test]
    fn deep_binary_count_and_drop_run_in_small_stack() {
        let handle = Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let span = Span::new(FileId::default(), 0, 0);
                let mut cur = SpecExpr::boxed(SpecExprKind::Lit(Lit::Int(0)), span, None);
                let depth: usize = 5_000;
                for i in 1..=5_000_i32 {
                    let rhs = SpecExpr::boxed(SpecExprKind::Lit(Lit::Int(i)), span, None);
                    cur = SpecExpr::boxed(
                        SpecExprKind::Binary(
                            BinOp::Arith(Arith::Add, Num::Int),
                            Box::new(cur),
                            Box::new(rhs),
                        ),
                        span,
                        None,
                    );
                }
                let mut counts = ExprCounts::default();
                count_expr(&cur, &mut counts);
                assert_eq!(counts.node_count, 2 * depth + 1);
                drop(cur);
            })
            .expect("spawn thread");
        handle.join().expect("thread must not overflow stack");
    }
}
