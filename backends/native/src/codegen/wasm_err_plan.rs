//! Static fixed-point reachability analysis for freestanding `wasm32` typed errors.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecStmt, SpecializedProgram, SymbolId,
};
use flick_ir::{ItemKind, Program};

/// Runtime functions that call a closure of the program.
const CLOSURE_CALLERS: [&str; 3] = ["listInitialize", "scopeRun", "borrowOwned"];

/// Static fixed-point set of specialized definitions that may raise a
/// synchronous typed error (`from_result` / `Fail.fail` or indirect call).
#[derive(Debug, Default)]
pub struct WasmFailPlan {
    may_fail: BTreeSet<SymbolId>,
}

impl WasmFailPlan {
    #[must_use]
    pub fn build(program: &Program, specialized: &SpecializedProgram) -> Self {
        let mut may_fail = BTreeSet::new();
        let mut direct_edges: Vec<(SymbolId, BTreeSet<SymbolId>)> =
            Vec::with_capacity(specialized.definitions.len());

        for (sym, def) in &specialized.definitions {
            let mut callees = BTreeSet::new();
            let direct_fail = scan_expr_fail(
                program,
                super::emit::unwrap_lambda_body(&def.body),
                &mut callees,
            );
            if direct_fail {
                may_fail.insert(sym.clone());
            }
            direct_edges.push((sym.clone(), callees));
        }

        loop {
            let mut changed = false;
            for (sym, callees) in &direct_edges {
                if may_fail.contains(sym) {
                    continue;
                }
                if callees.iter().any(|c| may_fail.contains(c)) {
                    may_fail.insert(sym.clone());
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        Self { may_fail }
    }

    #[must_use]
    pub fn fn_may_fail(&self, sym: &SymbolId) -> bool {
        self.may_fail.contains(sym)
    }

    #[must_use]
    pub fn expr_may_fail(&self, program: &Program, expr: &SpecExpr) -> bool {
        let mut callees = BTreeSet::new();
        if scan_expr_fail(program, expr, &mut callees) {
            return true;
        }
        callees.iter().any(|c| self.may_fail.contains(c))
    }
}

fn is_from_result_foreign(program: &Program, module: &str, name: &str) -> bool {
    if module == "flick:rt" && name == "fromResult" {
        return true;
    }
    program.modules.iter().any(|m| {
        m.name == module
            && m.items.iter().any(|item| match &item.kind {
                ItemKind::Foreign(f) if f.name == name => {
                    matches!(f.binding.module_export(), Some(("flick:rt", "fromResult")))
                }
                _ => false,
            })
    })
}

fn scan_stmt_fail(program: &Program, stmt: &SpecStmt, callees: &mut BTreeSet<SymbolId>) -> bool {
    match stmt {
        SpecStmt::Let { value, .. }
        | SpecStmt::Var { value, .. }
        | SpecStmt::Assign(_, value)
        | SpecStmt::Expr(value)
        | SpecStmt::Fun { value, .. } => scan_expr_fail(program, value, callees),
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "AST scan collecting direct callees and synchronous error sources"
)]
fn scan_expr_fail(program: &Program, expr: &SpecExpr, callees: &mut BTreeSet<SymbolId>) -> bool {
    match &expr.kind {
        SpecExprKind::CallDirect { target, .. } | SpecExprKind::CallFallback { target, .. } => {
            callees.insert(target.clone());
            false
        }
        SpecExprKind::CallForeign { module, name, .. } => {
            is_from_result_foreign(program, module, name)
        }
        SpecExprKind::App { .. } => {
            let mut args = Vec::new();
            let mut head = expr;
            while let SpecExprKind::App { func, arg, .. } = &head.kind {
                args.push(arg.as_ref());
                head = func.as_ref();
                loop {
                    match &head.kind {
                        SpecExprKind::Lift(inner, _)
                        | SpecExprKind::Box { expr: inner, .. }
                        | SpecExprKind::Unbox { expr: inner, .. } => head = inner.as_ref(),
                        SpecExprKind::Dicts(inner, dicts) if dicts.is_empty() => {
                            head = inner.as_ref();
                        }
                        _ => break,
                    }
                }
            }
            let mut fails = false;
            for a in args {
                fails |= scan_expr_fail(program, a, callees);
            }
            match &head.kind {
                SpecExprKind::CallDirect { target, .. }
                | SpecExprKind::CallFallback { target, .. } => {
                    callees.insert(target.clone());
                }
                SpecExprKind::CallForeign { module, name, .. } => {
                    if is_from_result_foreign(program, module, name) {
                        fails = true;
                    }
                    // These call a closure that may raise.
                    if CLOSURE_CALLERS.iter().any(|caller| {
                        (module == "flick:rt" && name == caller)
                            || program.modules.iter().any(|m| {
                                m.name == *module
                                    && m.items.iter().any(|it| match &it.kind {
                                        ItemKind::Foreign(f) if f.name == *name => {
                                            f.binding.module_export() == Some(("flick:rt", *caller))
                                        }
                                        _ => false,
                                    })
                            })
                    }) {
                        fails = true;
                    }
                }
                SpecExprKind::Construct { .. } | SpecExprKind::Perform { .. } => {}
                SpecExprKind::Lambda { body, .. } => {
                    fails |= scan_expr_fail(program, body, callees);
                }
                _ => {
                    // Indirect closure call or local closure application may raise.
                    fails = true;
                    fails |= scan_expr_fail(program, head, callees);
                }
            }
            fails
        }
        SpecExprKind::Block(stmts, tail) => {
            let mut fails = false;
            for s in stmts {
                fails |= scan_stmt_fail(program, s, callees);
            }
            fails | scan_expr_fail(program, tail, callees)
        }
        SpecExprKind::If(c, t, e) => {
            scan_expr_fail(program, c, callees)
                | scan_expr_fail(program, t, callees)
                | scan_expr_fail(program, e, callees)
        }
        SpecExprKind::Match(s, arms) => {
            let mut fails = scan_expr_fail(program, s, callees);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    fails |= scan_expr_fail(program, g, callees);
                }
                fails |= scan_expr_fail(program, &arm.body, callees);
            }
            fails
        }
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::RecordOverlay(l, r)
        | SpecExprKind::WithOwnerEvidence(l, r) => {
            scan_expr_fail(program, l, callees) | scan_expr_fail(program, r, callees)
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Dicts(e, _)
        | SpecExprKind::Within(_, e)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. }
        | SpecExprKind::Generate { body: e, .. } => scan_expr_fail(program, e, callees),
        SpecExprKind::Await(e) => {
            let _ = scan_expr_fail(program, e, callees);
            true
        }
        SpecExprKind::Loop { condition, body } => {
            scan_expr_fail(program, condition, callees) | scan_expr_fail(program, body, callees)
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            let cf = condition
                .as_ref()
                .is_some_and(|c| scan_expr_fail(program, c, callees));
            cf | scan_expr_fail(program, body, callees)
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => scan_expr_fail(program, v, callees),
        SpecExprKind::Each {
            stop, source, body, ..
        } => {
            let sf = stop
                .as_ref()
                .is_some_and(|s| scan_expr_fail(program, s, callees));
            sf | scan_expr_fail(program, source, callees) | scan_expr_fail(program, body, callees)
        }
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) | SpecExprKind::Storage(_, es, _) => {
            let mut fails = false;
            for e in es {
                fails |= scan_expr_fail(program, e, callees);
            }
            fails
        }
        SpecExprKind::Record { fields, .. }
        | SpecExprKind::Dictionary(fields)
        | SpecExprKind::UpdateByLabel { fields, .. } => {
            let mut fails = false;
            if let SpecExprKind::UpdateByLabel { record, .. } = &expr.kind {
                fails |= scan_expr_fail(program, record, callees);
            }
            for (_, e) in fields {
                fails |= scan_expr_fail(program, e, callees);
            }
            fails
        }
        SpecExprKind::UpdateOffset { record, fields } => {
            let mut fails = scan_expr_fail(program, record, callees);
            for (_, _, _, e) in fields {
                fails |= scan_expr_fail(program, e, callees);
            }
            fails
        }
        SpecExprKind::Handle(h) => {
            let mut fails = scan_expr_fail(program, &h.body, callees);
            if let Some(r) = &h.ret {
                fails |= scan_expr_fail(program, r, callees);
            }
            for ef in &h.effects {
                for op in &ef.operations {
                    fails |= scan_expr_fail(program, &op.function, callees);
                }
            }
            for arm in &h.errors {
                if let Some(g) = &arm.guard {
                    fails |= scan_expr_fail(program, g, callees);
                }
                fails |= scan_expr_fail(program, &arm.body, callees);
            }
            fails
        }
        _ => false,
    }
}
