//! Coercion, formatting, and expression-shape utilities shared across `FnLower` modules.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use flick_backend_support::specialize::{
    SpecDict, SpecExpr, SpecExprKind, SpecStmt, SpecializedProgram,
};
use flick_ir::{ItemKind, Program};

use super::escape::DirectClosure;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::pattern::collect_pat_binders;
use super::types::LlvmType;
use super::unboxed::{emit_box_value, emit_coerce_agg, emit_unbox_value};

impl FnLower<'_> {
    pub(super) fn coerce(&mut self, val: LlvmVal, target: LlvmType) -> LlvmVal {
        if val.ty == target {
            return val;
        }
        match (val.ty, target) {
            (a, LlvmType::I1) if a.int_bits().is_some() => {
                let reg = self.fw.fresh_reg("tobool");
                self.fw
                    .emit(&format!("{reg} = icmp ne {} {}, 0", a.ir_name(), val.repr));
                LlvmVal::new(LlvmType::I1, reg)
            }
            (a, b) if a.int_bits().is_some() && b.int_bits().is_some() => {
                let ab = a.int_bits().unwrap_or(32);
                let bb = b.int_bits().unwrap_or(32);
                let reg = self.fw.fresh_reg("cast");
                let op = if ab < bb { "sext" } else { "trunc" };
                self.fw.emit(&format!(
                    "{reg} = {op} {} {} to {}",
                    a.ir_name(),
                    val.repr,
                    b.ir_name()
                ));
                LlvmVal::new(b, reg)
            }
            (LlvmType::Agg(from_id), LlvmType::Agg(to_id)) => emit_coerce_agg(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &val,
                from_id,
                to_id,
            ),
            (_, LlvmType::Ptr) => {
                emit_box_value(self.catalog, self.mw, self.rt, &mut self.fw, &val)
            }
            (LlvmType::F32, LlvmType::F64) => {
                let reg = self.fw.fresh_reg("fext");
                self.fw
                    .emit(&format!("{reg} = fpext float {} to double", val.repr));
                LlvmVal::new(LlvmType::F64, reg)
            }
            (LlvmType::F64, LlvmType::F32) => {
                let reg = self.fw.fresh_reg("ftrunc");
                self.fw
                    .emit(&format!("{reg} = fptrunc double {} to float", val.repr));
                LlvmVal::new(LlvmType::F32, reg)
            }
            (LlvmType::Ptr, target) => emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &val,
                target,
                true,
            ),
            // Impossible dead-branch GADT type mismatch (e.g. scalar `i32` where
            // this specialization expects `%flick_agg_*`): keep LLVM IR type-valid.
            _ => LlvmVal::new(target, target.zero_lit()),
        }
    }
}

pub(super) fn strip_noop_lift(mut expr: &SpecExpr) -> &SpecExpr {
    while let SpecExprKind::Lift(inner, _) = &expr.kind {
        expr = inner;
    }
    expr
}

pub(super) fn expand_direct_closure_captures(
    live: &mut BTreeSet<String>,
    direct_closures: &BTreeMap<String, DirectClosure>,
) {
    let extras: Vec<String> = live
        .iter()
        .filter_map(|name| direct_closures.get(name))
        .flat_map(|dc| dc.captures.iter().map(|(c, _)| c.clone()))
        .collect();
    live.extend(extras);
}

pub fn format_call_args(args: &[LlvmVal]) -> String {
    let mut s = String::new();
    for (i, a) in args.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        let _ = write!(s, "{} {}", a.ty.ir_name(), a.repr);
    }
    s
}

pub(super) fn expr_kind_name(kind: &SpecExprKind) -> &'static str {
    match kind {
        SpecExprKind::Box { .. } => "Box",
        SpecExprKind::Unbox { .. } => "Unbox",
        SpecExprKind::CallFallback { .. } => "CallFallback",
        SpecExprKind::MethodCall { .. } => "MethodCall",
        SpecExprKind::FieldByLabel { .. } => "FieldByLabel",
        SpecExprKind::UpdateOffset { .. } => "UpdateOffset",
        SpecExprKind::UpdateByLabel { .. } => "UpdateByLabel",
        SpecExprKind::RecordOverlay(..) => "RecordOverlay",
        SpecExprKind::Perform { .. } => "Perform",
        SpecExprKind::ServiceTag(_) => "ServiceTag",
        SpecExprKind::Label(_) => "Label",
        SpecExprKind::Generate { .. } => "Generate",
        SpecExprKind::Each { .. } => "Each",
        SpecExprKind::Yield(_) => "Yield",
        SpecExprKind::Dicts(..) => "Dicts",
        SpecExprKind::Abstract(..) => "Abstract",
        SpecExprKind::List(_) => "List",
        SpecExprKind::Dictionary(_) => "Dictionary",
        SpecExprKind::Unwrap(_) => "Unwrap",
        SpecExprKind::Await(_) => "Await",
        SpecExprKind::Task(_) => "Task",
        SpecExprKind::Within(..) => "Within",
        SpecExprKind::Storage(..) => "Storage",
        SpecExprKind::ReadOwnerEvidence => "ReadOwnerEvidence",
        SpecExprKind::WithOwnerEvidence(..) => "WithOwnerEvidence",
        _ => "Expr",
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "AST walk across SpecExprKind variants collecting free outer locals"
)]
pub(super) fn collect_free_locals(
    expr: &SpecExpr,
    bound: &BTreeSet<String>,
    available: &BTreeMap<String, LlvmVal>,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        SpecExprKind::Local(name) | SpecExprKind::Var(name) => {
            if !bound.contains(name) && available.contains_key(name) {
                out.insert(name.clone());
            }
        }
        SpecExprKind::Within(owner, inner) => {
            if !bound.contains(owner) && available.contains_key(owner) {
                out.insert(owner.clone());
            }
            collect_free_locals(inner, bound, available, out);
        }
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::RecordOverlay(l, r)
        | SpecExprKind::WithOwnerEvidence(l, r) => {
            collect_free_locals(l, bound, available, out);
            collect_free_locals(r, bound, available, out);
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Task(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. } => {
            collect_free_locals(e, bound, available, out);
        }
        SpecExprKind::App { func, arg, .. } => {
            collect_free_locals(func, bound, available, out);
            collect_free_locals(arg, bound, available, out);
        }
        SpecExprKind::If(c, t, e) => {
            collect_free_locals(c, bound, available, out);
            collect_free_locals(t, bound, available, out);
            collect_free_locals(e, bound, available, out);
        }
        SpecExprKind::Block(stmts, tail) => {
            let mut inner = bound.clone();
            for s in stmts {
                match s {
                    SpecStmt::Let { pat, value, .. } => {
                        collect_free_locals(value, &inner, available, out);
                        let mut names = Vec::new();
                        collect_pat_binders(pat, &mut names);
                        for n in names {
                            inner.insert(n.to_owned());
                        }
                    }
                    SpecStmt::Var { name, value, .. } | SpecStmt::Fun { name, value, .. } => {
                        collect_free_locals(value, &inner, available, out);
                        inner.insert(name.clone());
                    }
                    SpecStmt::Assign(name, value) => {
                        if !inner.contains(name) && available.contains_key(name) {
                            out.insert(name.clone());
                        }
                        collect_free_locals(value, &inner, available, out);
                    }
                    SpecStmt::Expr(value) => {
                        collect_free_locals(value, &inner, available, out);
                    }
                }
            }
            collect_free_locals(tail, &inner, available, out);
        }
        SpecExprKind::Match(scrut, arms) => {
            collect_free_locals(scrut, bound, available, out);
            for arm in arms {
                let mut inner = bound.clone();
                let mut names = Vec::new();
                collect_pat_binders(&arm.pat, &mut names);
                for n in names {
                    inner.insert(n.to_owned());
                }
                if let Some(g) = &arm.guard {
                    collect_free_locals(g, &inner, available, out);
                }
                collect_free_locals(&arm.body, &inner, available, out);
            }
        }
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) | SpecExprKind::Storage(_, es, _) => {
            for e in es {
                collect_free_locals(e, bound, available, out);
            }
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            for (_, e) in fields {
                collect_free_locals(e, bound, available, out);
            }
        }
        SpecExprKind::UpdateOffset { record, fields } => {
            collect_free_locals(record, bound, available, out);
            for (_, _, _, e) in fields {
                collect_free_locals(e, bound, available, out);
            }
        }
        SpecExprKind::UpdateByLabel { record, fields } => {
            collect_free_locals(record, bound, available, out);
            for (_, e) in fields {
                collect_free_locals(e, bound, available, out);
            }
        }
        SpecExprKind::Generate { body, limit, .. } => {
            collect_free_locals(body, bound, available, out);
            if let Some(lim) = limit {
                collect_free_locals(lim, bound, available, out);
            }
        }
        SpecExprKind::Each {
            stop,
            source,
            pat,
            body,
            ..
        } => {
            if let Some(st) = stop {
                collect_free_locals(st, bound, available, out);
            }
            collect_free_locals(source, bound, available, out);
            let mut inner = bound.clone();
            let mut names = Vec::new();
            collect_pat_binders(pat, &mut names);
            for n in names {
                inner.insert(n.to_owned());
            }
            collect_free_locals(body, &inner, available, out);
        }
        SpecExprKind::Lambda { params, body } => {
            let mut inner = bound.clone();
            for p in params {
                let mut names = Vec::new();
                collect_pat_binders(&p.pat, &mut names);
                for n in names {
                    inner.insert(n.to_owned());
                }
            }
            collect_free_locals(body, &inner, available, out);
        }
        SpecExprKind::Loop { condition, body } => {
            collect_free_locals(condition, bound, available, out);
            collect_free_locals(body, bound, available, out);
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            if let Some(c) = condition {
                collect_free_locals(c, bound, available, out);
            }
            collect_free_locals(body, bound, available, out);
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => {
            collect_free_locals(v, bound, available, out);
        }
        SpecExprKind::Handle(h) => {
            collect_free_locals(&h.body, bound, available, out);
            if let Some(r) = &h.ret {
                collect_free_locals(r, bound, available, out);
            }
            for eff in &h.effects {
                for op in &eff.operations {
                    collect_free_locals(&op.function, bound, available, out);
                }
            }
            for arm in &h.errors {
                let mut inner = bound.clone();
                let mut names = Vec::new();
                collect_pat_binders(&arm.pat, &mut names);
                for n in names {
                    inner.insert(n.to_owned());
                }
                if let Some(g) = &arm.guard {
                    collect_free_locals(g, &inner, available, out);
                }
                collect_free_locals(&arm.body, &inner, available, out);
            }
        }
        SpecExprKind::MethodCall { dict, .. } => {
            collect_free_dict(dict, bound, available, out);
        }
        SpecExprKind::Dicts(inner, dicts) => {
            collect_free_locals(inner, bound, available, out);
            for d in dicts {
                collect_free_dict(d, bound, available, out);
            }
        }
        SpecExprKind::Abstract(names, inner) => {
            let mut sub = bound.clone();
            for n in names {
                sub.insert(n.clone());
            }
            collect_free_locals(inner, &sub, available, out);
        }
        SpecExprKind::CallDirect { dicts, .. }
        | SpecExprKind::CallFallback { dicts, .. }
        | SpecExprKind::CallForeign { dicts, .. }
        | SpecExprKind::Perform { dicts, .. }
        | SpecExprKind::Construct { dicts, .. } => {
            for d in dicts {
                collect_free_dict(d, bound, available, out);
            }
        }
        _ => {}
    }
}

fn collect_free_dict(
    dict: &SpecDict,
    bound: &BTreeSet<String>,
    available: &BTreeMap<String, LlvmVal>,
    out: &mut BTreeSet<String>,
) {
    match dict {
        SpecDict::Given(n) | SpecDict::Field(n) | SpecDict::Opened { binder: n, .. } => {
            if !bound.contains(n) && available.contains_key(n) {
                out.insert(n.clone());
            }
        }
        SpecDict::Instance { args, .. } | SpecDict::Structural { fields: args, .. } => {
            for a in args {
                collect_free_dict(a, bound, available, out);
            }
        }
        SpecDict::Super { dict: inner, .. } => collect_free_dict(inner, bound, available, out),
        SpecDict::Lambda { params, body } => {
            let mut sub = bound.clone();
            for p in params {
                sub.insert(p.clone());
            }
            collect_free_dict(body, &sub, available, out);
        }
        SpecDict::Apply { func, args } => {
            collect_free_dict(func, bound, available, out);
            for a in args {
                collect_free_dict(a, bound, available, out);
            }
        }
        SpecDict::Value { .. }
        | SpecDict::Primitive { .. }
        | SpecDict::Site { .. }
        | SpecDict::Error => {}
    }
}

/// Returns `true` when any specialized definition invokes parallel streams,
/// so every CGU emits thread-safe RC retain/release helpers.
#[must_use]
pub(super) fn program_uses_par_stream(program: &Program, specialized: &SpecializedProgram) -> bool {
    specialized
        .definitions
        .values()
        .any(|def| expr_uses_par_stream(program, &def.body))
}

fn is_mt_foreign(module: &str, name: &str) -> bool {
    matches!(
        (module, name),
        ("flick:Stream", "flickMapEffectPar")
            | ("flick:rt", "fiberSpawn")
            | ("flick:http/HttpServer", "flickServe")
    )
}

fn expr_uses_par_stream(program: &Program, expr: &SpecExpr) -> bool {
    match &expr.kind {
        SpecExprKind::CallForeign { module, name, .. } => {
            if is_mt_foreign(module, name) {
                return true;
            }
            program.modules.iter().any(|m| {
                m.name == *module
                    && m.items.iter().any(|item| match &item.kind {
                        ItemKind::Foreign(f) if f.name == *name => f
                            .binding
                            .module_export()
                            .is_some_and(|(bm, bn)| is_mt_foreign(bm, bn)),
                        _ => false,
                    })
            })
        }
        SpecExprKind::App { func, arg, .. }
        | SpecExprKind::Binary(_, func, arg)
        | SpecExprKind::RecordOverlay(func, arg)
        | SpecExprKind::WithOwnerEvidence(func, arg) => {
            expr_uses_par_stream(program, func) || expr_uses_par_stream(program, arg)
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Task(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Within(_, e)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. }
        | SpecExprKind::Lambda { body: e, .. }
        | SpecExprKind::Generate { body: e, .. } => expr_uses_par_stream(program, e),
        SpecExprKind::If(c, t, e) => {
            expr_uses_par_stream(program, c)
                || expr_uses_par_stream(program, t)
                || expr_uses_par_stream(program, e)
        }
        SpecExprKind::Block(stmts, tail) => {
            stmts.iter().any(|s| match s {
                SpecStmt::Let { value, .. }
                | SpecStmt::Var { value, .. }
                | SpecStmt::Assign(_, value)
                | SpecStmt::Expr(value)
                | SpecStmt::Fun { value, .. } => expr_uses_par_stream(program, value),
            }) || expr_uses_par_stream(program, tail)
        }
        SpecExprKind::Match(s, arms) => {
            expr_uses_par_stream(program, s)
                || arms.iter().any(|a| {
                    a.guard
                        .as_ref()
                        .is_some_and(|g| expr_uses_par_stream(program, g))
                        || expr_uses_par_stream(program, &a.body)
                })
        }
        SpecExprKind::Loop { condition, body } => {
            expr_uses_par_stream(program, condition) || expr_uses_par_stream(program, body)
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            condition
                .as_ref()
                .is_some_and(|c| expr_uses_par_stream(program, c))
                || expr_uses_par_stream(program, body)
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => expr_uses_par_stream(program, v),
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) => {
            es.iter().any(|e| expr_uses_par_stream(program, e))
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            fields.iter().any(|(_, e)| expr_uses_par_stream(program, e))
        }
        SpecExprKind::Handle(h) => {
            expr_uses_par_stream(program, &h.body)
                || h.ret
                    .as_ref()
                    .is_some_and(|r| expr_uses_par_stream(program, r))
                || h.effects.iter().any(|ef| {
                    ef.operations
                        .iter()
                        .any(|op| expr_uses_par_stream(program, &op.function))
                })
                || h.errors
                    .iter()
                    .any(|a| expr_uses_par_stream(program, &a.body))
        }
        _ => false,
    }
}
