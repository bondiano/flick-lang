//! Perceus ownership liveness, `retain`/`release` emission, last-use move elision,
//! and in-place `DropReuse`/`Reuse` detection for the LLVM native backend (`#2534`).

use std::collections::{BTreeMap, BTreeSet, HashSet};

use flick_backend_support::specialize::{SpecDict, SpecExpr, SpecExprKind, SpecStmt};

use super::escape::DirectClosure;
use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::pattern::collect_pat_binders;
use super::runtime_calls::RuntimeEmitter;
use super::types::LlvmType;
use super::unboxed::UnboxedCatalog;

/// Emits `flick_rc_retain` for `val` if it is a heap pointer or an unboxed aggregate
/// containing heap-managed pointer fields. Pure scalars emit zero instructions.
pub fn emit_retain_val(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    val: &LlvmVal,
) {
    match val.ty {
        LlvmType::Ptr => {
            rt.require_rc(mw);
            fw.emit_str3("call void @__flick_rc_retain_fast(ptr ", &val.repr, ")");
        }
        LlvmType::Agg(agg_id) => {
            let layout = catalog.get(agg_id);
            if !layout.has_ptr {
                return;
            }
            let agg_name = val.ty.ir_name();
            for (idx, &fty) in layout.fields.iter().enumerate() {
                if catalog.is_managed(fty) {
                    let fld = fw.fresh_reg("retf");
                    fw.emit(&format!(
                        "{fld} = extractvalue {agg_name} {}, {idx}",
                        val.repr
                    ));
                    let fval = LlvmVal::new(fty, fld);
                    emit_retain_val(catalog, mw, rt, fw, &fval);
                }
            }
        }
        _ => {}
    }
}

/// Emits `flick_rc_release` for `val` if it is a heap pointer or an unboxed aggregate
/// containing heap-managed pointer fields. Pure scalars emit zero instructions.
///
/// Unused pointer slots inside unboxed sum aggregates are guaranteed to be `null`
/// (initialized from `zeroinitializer`), which `flick_rc_release(NULL)` ignores.
pub fn emit_release_val(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    val: &LlvmVal,
) {
    match val.ty {
        LlvmType::Ptr => {
            rt.require_rc(mw);
            fw.emit_str3("call void @__flick_rc_release_fast(ptr ", &val.repr, ")");
        }
        LlvmType::Agg(agg_id) => {
            let layout = catalog.get(agg_id);
            if !layout.has_ptr {
                return;
            }
            let agg_name = val.ty.ir_name();
            for (idx, &fty) in layout.fields.iter().enumerate() {
                if catalog.is_managed(fty) {
                    let fld = fw.fresh_reg("relf");
                    fw.emit(&format!(
                        "{fld} = extractvalue {agg_name} {}, {idx}",
                        val.repr
                    ));
                    let fval = LlvmVal::new(fty, fld);
                    emit_release_val(catalog, mw, rt, fw, &fval);
                }
            }
        }
        _ => {}
    }
}

/// Emits `flick_rc_drop_reuse` for an owned heap `Ptr` scrutinee, returning the
/// nullable reuse token (`ptr`). Only call when every exit path of the arm consumes
/// the token via `flick_rc_reuse`.
pub fn emit_drop_reuse_ptr(
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    ptr_val: &LlvmVal,
) -> LlvmVal {
    rt.require_rc(mw);
    let tok = fw.fresh_reg("reuse.tok");
    fw.emit(&format!(
        "{tok} = call ptr @flick_rc_drop_reuse(ptr {})",
        ptr_val.repr
    ));
    LlvmVal::new(LlvmType::Ptr, tok)
}

/// Computes `live_after[i]` for every statement `i` in `stmts` (the set of outer
/// locals read after statement `i`, respecting shadowing and expanding direct-closure
/// captures transitively).
#[must_use]
pub fn compute_block_liveness(
    stmts: &[SpecStmt],
    tail: &SpecExpr,
    after_block: &BTreeSet<String>,
    direct_closures: &BTreeMap<String, DirectClosure>,
) -> Vec<BTreeSet<String>> {
    let mut result = vec![BTreeSet::new(); stmts.len()];
    let mut live = after_block.clone();
    collect_used_locals(tail, direct_closures, &mut live);

    for i in (0..stmts.len()).rev() {
        // Binders introduced by statement `i` are live after `i` only if used later,
        // and they shadow any identically named outer variable for earlier statements.
        result[i].clone_from(&live);
        match &stmts[i] {
            SpecStmt::Let { pat, value, .. } => {
                let mut binders = Vec::new();
                collect_pat_binders(pat, &mut binders);
                for b in binders {
                    live.remove(b);
                }
                collect_used_locals(value, direct_closures, &mut live);
            }
            SpecStmt::Var { name, value, .. } | SpecStmt::Fun { name, value, .. } => {
                live.remove(name);
                collect_used_locals(value, direct_closures, &mut live);
            }
            SpecStmt::Assign(name, value) => {
                live.insert(name.clone());
                collect_used_locals(value, direct_closures, &mut live);
            }
            SpecStmt::Expr(value) => {
                collect_used_locals(value, direct_closures, &mut live);
            }
        }
    }
    result
}

/// Collects every free local variable name referenced by `expr` (transitively
/// expanding captures of any called scalar-replaced `DirectClosure`).
pub fn collect_used_locals(
    expr: &SpecExpr,
    direct_closures: &BTreeMap<String, DirectClosure>,
    out: &mut BTreeSet<String>,
) {
    if matches!(
        expr.kind,
        SpecExprKind::Lit(_) | SpecExprKind::ServiceTag(_) | SpecExprKind::Label(_)
    ) {
        return;
    }
    let mut bound: HashSet<&str> = HashSet::new();
    collect_used_inner(expr, &mut bound, direct_closures, out);
}

#[expect(
    clippy::too_many_lines,
    reason = "AST free-variable liveness walk across all SpecExprKind variants"
)]
fn collect_used_inner<'a>(
    expr: &'a SpecExpr,
    bound: &mut HashSet<&'a str>,
    direct_closures: &BTreeMap<String, DirectClosure>,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        SpecExprKind::Local(name) | SpecExprKind::Var(name) => {
            if !bound.contains(name.as_str()) {
                out.insert(name.clone());
                if let Some(dc) = direct_closures.get(name) {
                    for (cap, _) in &dc.captures {
                        if !bound.contains(cap.as_str()) {
                            out.insert(cap.clone());
                        }
                    }
                }
            }
        }
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::App {
            func: l, arg: r, ..
        }
        | SpecExprKind::RecordOverlay(l, r)
        | SpecExprKind::WithOwnerEvidence(l, r) => {
            collect_used_inner(l, bound, direct_closures, out);
            collect_used_inner(r, bound, direct_closures, out);
        }
        SpecExprKind::Within(owner, inner) => {
            if !bound.contains(owner.as_str()) {
                out.insert(owner.clone());
            }
            collect_used_inner(inner, bound, direct_closures, out);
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
            collect_used_inner(e, bound, direct_closures, out);
        }
        SpecExprKind::If(c, t, e) => {
            collect_used_inner(c, bound, direct_closures, out);
            collect_used_inner(t, bound, direct_closures, out);
            collect_used_inner(e, bound, direct_closures, out);
        }
        SpecExprKind::Block(stmts, tail) => {
            let mut added: Vec<&'a str> = Vec::new();
            for s in stmts {
                match s {
                    SpecStmt::Let { pat, value, .. } => {
                        collect_used_inner(value, bound, direct_closures, out);
                        let mut names = Vec::new();
                        collect_pat_binders(pat, &mut names);
                        for n in names {
                            if bound.insert(n) {
                                added.push(n);
                            }
                        }
                    }
                    SpecStmt::Var { name, value, .. } | SpecStmt::Fun { name, value, .. } => {
                        collect_used_inner(value, bound, direct_closures, out);
                        if bound.insert(name.as_str()) {
                            added.push(name.as_str());
                        }
                    }
                    SpecStmt::Assign(name, value) => {
                        if !bound.contains(name.as_str()) {
                            out.insert(name.clone());
                        }
                        collect_used_inner(value, bound, direct_closures, out);
                    }
                    SpecStmt::Expr(value) => {
                        collect_used_inner(value, bound, direct_closures, out);
                    }
                }
            }
            collect_used_inner(tail, bound, direct_closures, out);
            for n in added {
                bound.remove(n);
            }
        }
        SpecExprKind::Match(scrut, arms) => {
            collect_used_inner(scrut, bound, direct_closures, out);
            for arm in arms {
                let mut names = Vec::new();
                collect_pat_binders(&arm.pat, &mut names);
                let mut added: Vec<&'a str> = Vec::new();
                for n in names {
                    if bound.insert(n) {
                        added.push(n);
                    }
                }
                if let Some(g) = &arm.guard {
                    collect_used_inner(g, bound, direct_closures, out);
                }
                collect_used_inner(&arm.body, bound, direct_closures, out);
                for n in added {
                    bound.remove(n);
                }
            }
        }
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) => {
            for e in es {
                collect_used_inner(e, bound, direct_closures, out);
            }
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            for (_, e) in fields {
                collect_used_inner(e, bound, direct_closures, out);
            }
        }
        SpecExprKind::UpdateOffset { record, fields } => {
            collect_used_inner(record, bound, direct_closures, out);
            for (_, _, _, e) in fields {
                collect_used_inner(e, bound, direct_closures, out);
            }
        }
        SpecExprKind::UpdateByLabel { record, fields } => {
            collect_used_inner(record, bound, direct_closures, out);
            for (_, e) in fields {
                collect_used_inner(e, bound, direct_closures, out);
            }
        }
        SpecExprKind::Storage(_, args, _) => {
            for a in args {
                collect_used_inner(a, bound, direct_closures, out);
            }
        }
        SpecExprKind::Lambda { params, body } => {
            let mut added: Vec<&'a str> = Vec::new();
            for p in params {
                let mut names = Vec::new();
                collect_pat_binders(&p.pat, &mut names);
                for n in names {
                    if bound.insert(n) {
                        added.push(n);
                    }
                }
            }
            collect_used_inner(body, bound, direct_closures, out);
            for n in added {
                bound.remove(n);
            }
        }
        SpecExprKind::Loop { condition, body } => {
            collect_used_inner(condition, bound, direct_closures, out);
            collect_used_inner(body, bound, direct_closures, out);
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            if let Some(c) = condition {
                collect_used_inner(c, bound, direct_closures, out);
            }
            collect_used_inner(body, bound, direct_closures, out);
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => {
            collect_used_inner(v, bound, direct_closures, out);
        }
        SpecExprKind::Generate { body, limit, .. } => {
            collect_used_inner(body, bound, direct_closures, out);
            if let Some(lim) = limit {
                collect_used_inner(lim, bound, direct_closures, out);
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
                collect_used_inner(st, bound, direct_closures, out);
            }
            collect_used_inner(source, bound, direct_closures, out);
            let mut names = Vec::new();
            collect_pat_binders(pat, &mut names);
            let mut added: Vec<&'a str> = Vec::new();
            for n in names {
                if bound.insert(n) {
                    added.push(n);
                }
            }
            collect_used_inner(body, bound, direct_closures, out);
            for n in added {
                bound.remove(n);
            }
        }
        SpecExprKind::Handle(h) => {
            collect_used_inner(&h.body, bound, direct_closures, out);
            if let Some(r) = &h.ret {
                collect_used_inner(r, bound, direct_closures, out);
            }
            for eff in &h.effects {
                for op in &eff.operations {
                    collect_used_inner(&op.function, bound, direct_closures, out);
                }
            }
            for err in &h.errors {
                collect_used_inner(&err.body, bound, direct_closures, out);
            }
        }
        SpecExprKind::MethodCall { dict, .. } => {
            collect_used_dict(dict, bound, out);
        }
        SpecExprKind::Dicts(inner, dicts) => {
            collect_used_inner(inner, bound, direct_closures, out);
            for d in dicts {
                collect_used_dict(d, bound, out);
            }
        }
        SpecExprKind::Abstract(names, inner) => {
            let mut added: Vec<&'a str> = Vec::new();
            for n in names {
                if bound.insert(n.as_str()) {
                    added.push(n.as_str());
                }
            }
            collect_used_inner(inner, bound, direct_closures, out);
            for n in added {
                bound.remove(n);
            }
        }
        SpecExprKind::CallDirect { dicts, .. }
        | SpecExprKind::CallFallback { dicts, .. }
        | SpecExprKind::CallForeign { dicts, .. }
        | SpecExprKind::Perform { dicts, .. }
        | SpecExprKind::Construct { dicts, .. } => {
            for d in dicts {
                collect_used_dict(d, bound, out);
            }
        }
        _ => {}
    }
}

fn collect_used_dict<'a>(
    dict: &'a SpecDict,
    bound: &mut HashSet<&'a str>,
    out: &mut BTreeSet<String>,
) {
    match dict {
        SpecDict::Given(n) | SpecDict::Field(n) | SpecDict::Opened { binder: n, .. } => {
            if !bound.contains(n.as_str()) {
                out.insert(n.clone());
            }
        }
        SpecDict::Instance { args, .. } | SpecDict::Structural { fields: args, .. } => {
            for a in args {
                collect_used_dict(a, bound, out);
            }
        }
        SpecDict::Super { dict: inner, .. } => collect_used_dict(inner, bound, out),
        SpecDict::Lambda { params, body } => {
            let mut added: Vec<&'a str> = Vec::new();
            for p in params {
                if bound.insert(p.as_str()) {
                    added.push(p.as_str());
                }
            }
            collect_used_dict(body, bound, out);
            for p in added {
                bound.remove(p);
            }
        }
        SpecDict::Apply { func, args } => {
            collect_used_dict(func, bound, out);
            for a in args {
                collect_used_dict(a, bound, out);
            }
        }
        SpecDict::Value { .. }
        | SpecDict::Primitive { .. }
        | SpecDict::Site { .. }
        | SpecDict::Error => {}
    }
}

/// Checks whether `arm_body` unconditionally constructs a heap-allocated `TAG_ADT`
/// on its straight-line return path so a `DropReuse` token is guaranteed to be
/// consumed (never leaked on any branch).
#[must_use]
pub fn arm_unconditionally_constructs_heap_adt(arm_body: &SpecExpr) -> bool {
    match &arm_body.kind {
        SpecExprKind::Block(_, tail) => arm_unconditionally_constructs_heap_adt(tail),
        SpecExprKind::Box { expr: inner, .. }
        | SpecExprKind::Unbox { expr: inner, .. }
        | SpecExprKind::Lift(inner, _) => arm_unconditionally_constructs_heap_adt(inner),
        SpecExprKind::If(_, then_br, else_br) => {
            arm_unconditionally_constructs_heap_adt(then_br)
                && arm_unconditionally_constructs_heap_adt(else_br)
        }
        SpecExprKind::Construct { .. } | SpecExprKind::Tuple(_) | SpecExprKind::Record { .. } => {
            true
        }
        SpecExprKind::App { .. } => {
            let mut head = arm_body;
            while let SpecExprKind::App { func, .. } = &head.kind {
                head = func.as_ref();
            }
            matches!(head.kind, SpecExprKind::Construct { .. })
        }
        _ => false,
    }
}
