//! Collects external `SymbolId` references from lowered [`SpecExpr`] bodies so
//! each CGU declares only the cross-CGU prototypes it actually calls (`#2556`).

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecDict, SpecExpr, SpecExprKind, SpecStmt, SymbolId};

use super::ir_writer::ModuleWriter;
use super::tail_trampoline::FnSig;

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive SpecExprKind traversal collecting cross-CGU symbol references"
)]
pub(super) fn collect_referenced_symbols(expr: &SpecExpr, out: &mut BTreeSet<SymbolId>) {
    match &expr.kind {
        SpecExprKind::CallDirect { target, dicts }
        | SpecExprKind::CallFallback { target, dicts } => {
            out.insert(target.clone());
            for d in dicts {
                collect_dict_symbols(d, out);
            }
        }
        SpecExprKind::CallForeign { dicts, .. }
        | SpecExprKind::Perform { dicts, .. }
        | SpecExprKind::Construct { dicts, .. } => {
            for d in dicts {
                collect_dict_symbols(d, out);
            }
        }
        SpecExprKind::MethodCall { dict, .. } => collect_dict_symbols(dict, out),
        SpecExprKind::Dicts(inner, dicts) => {
            collect_referenced_symbols(inner, out);
            for d in dicts {
                collect_dict_symbols(d, out);
            }
        }
        SpecExprKind::Box { expr: inner, .. }
        | SpecExprKind::Unbox { expr: inner, .. }
        | SpecExprKind::FieldOffset { record: inner, .. }
        | SpecExprKind::FieldByLabel { record: inner, .. }
        | SpecExprKind::Yield(inner)
        | SpecExprKind::Abstract(_, inner)
        | SpecExprKind::Lambda { body: inner, .. }
        | SpecExprKind::Not(inner)
        | SpecExprKind::Unwrap(inner)
        | SpecExprKind::Neg(_, inner)
        | SpecExprKind::Ignore(inner)
        | SpecExprKind::Await(inner)
        | SpecExprKind::Task(inner)
        | SpecExprKind::Within(_, inner)
        | SpecExprKind::Lift(inner, _) => collect_referenced_symbols(inner, out),
        SpecExprKind::UpdateOffset { record, fields } => {
            collect_referenced_symbols(record, out);
            for (_, _, _, e) in fields {
                collect_referenced_symbols(e, out);
            }
        }
        SpecExprKind::UpdateByLabel { record, fields } => {
            collect_referenced_symbols(record, out);
            for (_, e) in fields {
                collect_referenced_symbols(e, out);
            }
        }
        SpecExprKind::RecordOverlay(a, b)
        | SpecExprKind::Loop {
            condition: a,
            body: b,
        }
        | SpecExprKind::App {
            func: a, arg: b, ..
        }
        | SpecExprKind::Binary(_, a, b)
        | SpecExprKind::WithOwnerEvidence(a, b) => {
            collect_referenced_symbols(a, out);
            collect_referenced_symbols(b, out);
        }
        SpecExprKind::Generate { body, limit, .. } => {
            collect_referenced_symbols(body, out);
            if let Some(l) = limit {
                collect_referenced_symbols(l, out);
            }
        }
        SpecExprKind::Each {
            stop, source, body, ..
        } => {
            if let Some(s) = stop {
                collect_referenced_symbols(s, out);
            }
            collect_referenced_symbols(source, out);
            collect_referenced_symbols(body, out);
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            if let Some(c) = condition {
                collect_referenced_symbols(c, out);
            }
            collect_referenced_symbols(body, out);
        }
        SpecExprKind::LoopExit { value, .. } => {
            if let Some(v) = value {
                collect_referenced_symbols(v, out);
            }
        }
        SpecExprKind::Block(stmts, tail) => {
            for stmt in stmts {
                match stmt {
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Var { value, .. }
                    | SpecStmt::Assign(_, value)
                    | SpecStmt::Fun { value, .. }
                    | SpecStmt::Expr(value) => collect_referenced_symbols(value, out),
                }
            }
            collect_referenced_symbols(tail, out);
        }
        SpecExprKind::If(c, t, e) => {
            collect_referenced_symbols(c, out);
            collect_referenced_symbols(t, out);
            collect_referenced_symbols(e, out);
        }
        SpecExprKind::Match(scrut, arms) => {
            collect_referenced_symbols(scrut, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_referenced_symbols(g, out);
                }
                collect_referenced_symbols(&arm.body, out);
            }
        }
        SpecExprKind::Tuple(items)
        | SpecExprKind::List(items)
        | SpecExprKind::Storage(_, items, _) => {
            for item in items {
                collect_referenced_symbols(item, out);
            }
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            for (_, e) in fields {
                collect_referenced_symbols(e, out);
            }
        }
        SpecExprKind::Handle(h) => {
            collect_referenced_symbols(&h.body, out);
            if let Some(r) = &h.ret {
                collect_referenced_symbols(r, out);
            }
            for eff in &h.effects {
                for op in &eff.operations {
                    collect_referenced_symbols(&op.function, out);
                }
            }
            for arm in &h.errors {
                if let Some(g) = &arm.guard {
                    collect_referenced_symbols(g, out);
                }
                collect_referenced_symbols(&arm.body, out);
            }
        }
        SpecExprKind::Lit(_)
        | SpecExprKind::Local(_)
        | SpecExprKind::Var(_)
        | SpecExprKind::ServiceTag(_)
        | SpecExprKind::Label(_)
        | SpecExprKind::ReadOwnerEvidence => {}
    }
}

fn collect_dict_symbols(dict: &SpecDict, out: &mut BTreeSet<SymbolId>) {
    match dict {
        SpecDict::Instance { target, args, .. } => {
            out.insert(target.clone());
            for a in args {
                collect_dict_symbols(a, out);
            }
        }
        SpecDict::Value { target } => {
            out.insert(target.clone());
        }
        SpecDict::Super { dict: inner, .. } | SpecDict::Lambda { body: inner, .. } => {
            collect_dict_symbols(inner, out);
        }
        SpecDict::Apply { func, args } => {
            collect_dict_symbols(func, out);
            for a in args {
                collect_dict_symbols(a, out);
            }
        }
        SpecDict::Structural { fields, .. } => {
            for f in fields {
                collect_dict_symbols(f, out);
            }
        }
        SpecDict::Given(_)
        | SpecDict::Opened { .. }
        | SpecDict::Field(_)
        | SpecDict::Primitive { .. }
        | SpecDict::Site { .. }
        | SpecDict::Error => {}
    }
}

pub(super) fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

pub(super) fn uf_union(parent: &mut [usize], a: usize, b: usize) {
    let ra = uf_find(parent, a);
    let rb = uf_find(parent, b);
    if ra != rb {
        if ra < rb {
            parent[rb] = ra;
        } else {
            parent[ra] = rb;
        }
    }
}

pub(super) fn sanitize_stem(module: &str) -> String {
    let mut out = String::with_capacity(module.len().min(32));
    for ch in module.chars() {
        if out.len() >= 32 {
            break;
        }
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else if !out.ends_with('_') {
            out.push('_');
        }
    }
    let trimmed = out.trim_matches('_');
    if trimmed.is_empty() {
        "unit".into()
    } else {
        trimmed.to_owned()
    }
}

pub(super) fn declare_external_symbol(mw: &mut ModuleWriter, sig: &FnSig, may_suspend: bool) {
    let mut params = String::new();
    for (idx, (_, pty)) in sig.params.iter().enumerate() {
        if idx > 0 {
            params.push_str(", ");
        }
        params.push_str(&pty.ir_name());
    }
    mw.declare_extern(
        &sig.llvm_name,
        &format!("declare {} @{}({params})", sig.ret.ir_name(), sig.llvm_name),
    );
    if may_suspend {
        let cps_name = format!("__flick_cps_{}", sig.llvm_name);
        let mut cps_params = params;
        if !cps_params.is_empty() {
            cps_params.push_str(", ");
        }
        cps_params.push_str("ptr");
        mw.declare_extern(&cps_name, &format!("declare i32 @{cps_name}({cps_params})"));
    }
}
