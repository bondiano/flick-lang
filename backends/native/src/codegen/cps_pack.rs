//! Shared CPS slot packing, result struct writers, drop callbacks, and AST helpers (`#2532`).

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecStmt};
use flick_ir::Stage;

use super::escape::DirectClosure;
use super::ir_writer::{FuncWriter, ModuleWriter, SourceMapEntry};
use super::numeric::LlvmVal;
use super::ownership::collect_used_locals;
use super::pattern::collect_pat_binders;
use super::runtime_calls::RuntimeEmitter;
use super::types::LlvmType;
use super::unboxed::{UnboxedCatalog, emit_box_value, emit_unbox_value};

/// Packs any LLVM value into a 64-bit CPS slot / return word (`i64`).
///
/// Unboxed aggregates (`Agg(_)`) are boxed into a heap RC object (`rc = 1`, with
/// their field drop helper attached) so every CPS slot is uniformly 64 bits and
/// safely droppable on continuation cancellation or abort.
pub fn pack_val_to_i64(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    val: &LlvmVal,
) -> String {
    match val.ty {
        LlvmType::I64 => val.repr.clone(),
        LlvmType::I1 | LlvmType::I8 | LlvmType::I16 | LlvmType::I32 => {
            let reg = fw.fresh_reg("cps.zext");
            fw.emit(&format!(
                "{reg} = zext {} {} to i64",
                val.ty.ir_name(),
                val.repr
            ));
            reg
        }
        LlvmType::F64 => {
            let reg = fw.fresh_reg("cps.f64");
            fw.emit(&format!("{reg} = bitcast double {} to i64", val.repr));
            reg
        }
        LlvmType::F32 => {
            let i32_r = fw.fresh_reg("cps.f32");
            let i64_r = fw.fresh_reg("cps.f32ext");
            fw.emit(&format!("{i32_r} = bitcast float {} to i32", val.repr));
            fw.emit(&format!("{i64_r} = zext i32 {i32_r} to i64"));
            i64_r
        }
        LlvmType::Ptr => {
            let reg = fw.fresh_reg("cps.p2i");
            fw.emit(&format!("{reg} = ptrtoint ptr {} to i64", val.repr));
            reg
        }
        LlvmType::Agg(_) => {
            let boxed = emit_box_value(catalog, mw, rt, fw, val);
            let reg = fw.fresh_reg("cps.a2i");
            fw.emit(&format!("{reg} = ptrtoint ptr {} to i64", boxed.repr));
            reg
        }
    }
}

/// Unpacks a 64-bit CPS slot / resume word (`i64`) back to `target`.
pub fn unpack_i64_to_val(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    bits: &str,
    target: LlvmType,
) -> LlvmVal {
    match target {
        LlvmType::I64 => LlvmVal::new(LlvmType::I64, bits),
        LlvmType::I1 | LlvmType::I8 | LlvmType::I16 | LlvmType::I32 => {
            let reg = fw.fresh_reg("cps.trunc");
            fw.emit(&format!("{reg} = trunc i64 {bits} to {}", target.ir_name()));
            LlvmVal::new(target, reg)
        }
        LlvmType::F64 => {
            let reg = fw.fresh_reg("cps.bf64");
            fw.emit(&format!("{reg} = bitcast i64 {bits} to double"));
            LlvmVal::new(LlvmType::F64, reg)
        }
        LlvmType::F32 => {
            let i32_r = fw.fresh_reg("cps.tr32");
            let f32_r = fw.fresh_reg("cps.bf32");
            fw.emit(&format!("{i32_r} = trunc i64 {bits} to i32"));
            fw.emit(&format!("{f32_r} = bitcast i32 {i32_r} to float"));
            LlvmVal::new(LlvmType::F32, f32_r)
        }
        LlvmType::Ptr => {
            let reg = fw.fresh_reg("cps.i2p");
            fw.emit(&format!("{reg} = inttoptr i64 {bits} to ptr"));
            LlvmVal::new(LlvmType::Ptr, reg)
        }
        LlvmType::Agg(_) => {
            let p_reg = fw.fresh_reg("cps.a2p");
            fw.emit(&format!("{p_reg} = inttoptr i64 {bits} to ptr"));
            let p_val = LlvmVal::new(LlvmType::Ptr, p_reg);
            emit_unbox_value(catalog, mw, rt, fw, &p_val, target, true)
        }
    }
}

/// Writes `FLICK_CPS_DONE (0)` into `%out_ptr` and terminates the block with `ret i32 0`.
pub fn emit_cps_ret_done(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    out_ptr: &str,
    val: &LlvmVal,
) {
    let bits = pack_val_to_i64(catalog, mw, rt, fw, val);
    fw.emit(&format!("store i32 0, ptr {out_ptr}"));
    let errp = fw.fresh_reg("cps.ep");
    fw.emit(&format!(
        "{errp} = getelementptr inbounds %flick_cps_res, ptr {out_ptr}, i32 0, i32 1"
    ));
    fw.emit(&format!("store i32 0, ptr {errp}"));
    let valp = fw.fresh_reg("cps.vp");
    fw.emit(&format!(
        "{valp} = getelementptr inbounds %flick_cps_res, ptr {out_ptr}, i32 0, i32 2"
    ));
    fw.emit(&format!("store i64 {bits}, ptr {valp}"));
    let frp = fw.fresh_reg("cps.fp");
    fw.emit(&format!(
        "{frp} = getelementptr inbounds %flick_cps_res, ptr {out_ptr}, i32 0, i32 3"
    ));
    fw.emit(&format!("store ptr null, ptr {frp}"));
    fw.emit_term("ret i32 0");
}

/// Writes `FLICK_CPS_SUSPEND (1)` into `%out_ptr` and terminates with `ret i32 1`.
pub fn emit_cps_ret_suspend(fw: &mut FuncWriter, out_ptr: &str, arg_bits: &str, frame_ptr: &str) {
    fw.emit(&format!("store i32 1, ptr {out_ptr}"));
    let errp = fw.fresh_reg("cps.ep");
    fw.emit(&format!(
        "{errp} = getelementptr inbounds %flick_cps_res, ptr {out_ptr}, i32 0, i32 1"
    ));
    fw.emit(&format!("store i32 0, ptr {errp}"));
    let valp = fw.fresh_reg("cps.vp");
    fw.emit(&format!(
        "{valp} = getelementptr inbounds %flick_cps_res, ptr {out_ptr}, i32 0, i32 2"
    ));
    fw.emit(&format!("store i64 {arg_bits}, ptr {valp}"));
    let frp = fw.fresh_reg("cps.fp");
    fw.emit(&format!(
        "{frp} = getelementptr inbounds %flick_cps_res, ptr {out_ptr}, i32 0, i32 3"
    ));
    fw.emit(&format!("store ptr {frame_ptr}, ptr {frp}"));
    fw.emit_term("ret i32 1");
}

/// Ensures the shared 0-slot identity resume callback `@__flick_cps_id_resume` exists once.
pub fn ensure_identity_resume(mw: &mut ModuleWriter) {
    if mw
        .source_map
        .iter()
        .any(|e| e.symbol == "__flick_cps_id_resume")
    {
        return;
    }
    mw.source_map.push(SourceMapEntry {
        symbol: "__flick_cps_id_resume".into(),
        file: "<cps>".into(),
        line: 0,
        column: 0,
    });
    let helper = "\
define internal i32 @__flick_cps_id_resume(ptr %frame, i64 %resume_bits, ptr %out) {
entry:
  store i32 0, ptr %out
  %ep = getelementptr inbounds %flick_cps_res, ptr %out, i32 0, i32 1
  store i32 0, ptr %ep
  %vp = getelementptr inbounds %flick_cps_res, ptr %out, i32 0, i32 2
  store i64 %resume_bits, ptr %vp
  %fp = getelementptr inbounds %flick_cps_res, ptr %out, i32 0, i32 3
  store ptr null, ptr %fp
  ret i32 0
}";
    mw.push_function(helper);
}

/// Emits a LIFO drop callback releasing every heap-owned slot (`Ptr` or boxed `Agg(_)`)
/// held in a continuation frame when cancelled or aborted.
///
/// Mutable `var` slot pointers (tagged `is_var_ptr = true`) point into an enclosing
/// stack frame and are never released by the continuation frame drop helper.
pub fn emit_cps_drop_slots(
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    cont_id: usize,
    live_slots: &[(String, LlvmType, bool)],
) -> String {
    let needs_drop = live_slots
        .iter()
        .any(|(_, ty, is_var_ptr)| !*is_var_ptr && matches!(ty, LlvmType::Ptr | LlvmType::Agg(_)));
    if !needs_drop {
        return "null".into();
    }
    let name = format!("@__flick_cps_drop_{cont_id}");
    let mut fw = FuncWriter::new();
    fw.start_block("entry");
    for (slot_idx, (_, ty, is_var_ptr)) in live_slots.iter().enumerate().rev() {
        if !*is_var_ptr && matches!(ty, LlvmType::Ptr | LlvmType::Agg(_)) {
            let sp = fw.fresh_reg("dsp");
            let raw = fw.fresh_reg("dval");
            let p = fw.fresh_reg("dptr");
            fw.emit(&format!(
                "{sp} = call ptr @flick_cps_frame_slot_ptr(ptr %frame, i32 {slot_idx})"
            ));
            fw.emit(&format!("{raw} = load i64, ptr {sp}"));
            fw.emit(&format!("{p} = inttoptr i64 {raw} to ptr"));
            rt.require_rc(mw);
            fw.emit(&format!("call void @flick_rc_release(ptr {p})"));
        }
    }
    fw.emit_term("ret void");
    mw.push_function(&format!(
        "define internal void {name}(ptr %frame) {{\n{fw}}}"
    ));
    name
}

/// Uncurries an `App` chain into `(head, [arg0, arg1, ...])`, stripping transparent coercions.
pub fn split_app_chain(expr: &SpecExpr) -> (&SpecExpr, Vec<&SpecExpr>) {
    let mut args = Vec::new();
    let mut head = expr;
    loop {
        match &head.kind {
            SpecExprKind::App { func, arg, .. } => {
                args.push(arg.as_ref());
                head = func.as_ref();
            }
            SpecExprKind::Lift(inner, _)
            | SpecExprKind::Box { expr: inner, .. }
            | SpecExprKind::Unbox { expr: inner, .. } => {
                head = inner.as_ref();
            }
            SpecExprKind::Dicts(inner, dicts) if dicts.is_empty() => {
                head = inner.as_ref();
            }
            _ => break,
        }
    }
    args.reverse();
    (head, args)
}

/// Rebuilds an `App` chain from `head` and owned argument expressions.
pub fn rebuild_app_chain(head: SpecExpr, args: Vec<SpecExpr>, whole: &SpecExpr) -> SpecExpr {
    let mut cur = head;
    for arg in args {
        cur = SpecExpr {
            kind: SpecExprKind::App {
                func: Box::new(cur),
                arg: Box::new(arg),
                stage: Stage::Pure,
                arg_first: false,
            },
            span: whole.span,
            ty: whole.ty.clone(),
            rep: whole.rep.clone(),
        };
    }
    cur
}

/// Collects locals referenced by `stmt` (respecting binders introduced by `stmt`).
pub fn collect_stmt_used(
    stmt: &SpecStmt,
    direct_closures: &BTreeMap<String, DirectClosure>,
    out: &mut BTreeSet<String>,
) {
    match stmt {
        SpecStmt::Let { pat, value, .. } => {
            collect_used_locals(value, direct_closures, out);
            let mut binders = Vec::new();
            collect_pat_binders(pat, &mut binders);
            for b in binders {
                out.remove(b);
            }
        }
        SpecStmt::Var { name, value, .. } | SpecStmt::Fun { name, value, .. } => {
            collect_used_locals(value, direct_closures, out);
            out.remove(name);
        }
        SpecStmt::Assign(_, value) | SpecStmt::Expr(value) => {
            collect_used_locals(value, direct_closures, out);
        }
    }
}

/// Collects mutable `var` names referenced anywhere inside `expr`.
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive structural scan of SpecExprKind for mutable var references"
)]
pub fn collect_used_vars(expr: &SpecExpr, out: &mut BTreeSet<String>) {
    match &expr.kind {
        SpecExprKind::Var(name) => {
            out.insert(name.clone());
        }
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::App {
            func: l, arg: r, ..
        }
        | SpecExprKind::RecordOverlay(l, r)
        | SpecExprKind::WithOwnerEvidence(l, r) => {
            collect_used_vars(l, out);
            collect_used_vars(r, out);
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Task(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Within(_, e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Dicts(e, _)
        | SpecExprKind::Abstract(_, e)
        | SpecExprKind::Generate { body: e, .. }
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. } => collect_used_vars(e, out),
        SpecExprKind::LoopExit { value: Some(v), .. } => collect_used_vars(v, out),
        SpecExprKind::If(c, t, e) => {
            collect_used_vars(c, out);
            collect_used_vars(t, out);
            collect_used_vars(e, out);
        }
        SpecExprKind::Block(stmts, tail) => {
            for s in stmts {
                collect_stmt_vars(s, out);
            }
            collect_used_vars(tail, out);
        }
        SpecExprKind::Match(scrut, arms) => {
            collect_used_vars(scrut, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_used_vars(g, out);
                }
                collect_used_vars(&a.body, out);
            }
        }
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) | SpecExprKind::Storage(_, es, _) => {
            for e in es {
                collect_used_vars(e, out);
            }
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            for (_, e) in fields {
                collect_used_vars(e, out);
            }
        }
        SpecExprKind::UpdateByLabel { record, fields } => {
            collect_used_vars(record, out);
            for (_, e) in fields {
                collect_used_vars(e, out);
            }
        }
        SpecExprKind::UpdateOffset { record, fields } => {
            collect_used_vars(record, out);
            for (_, _, _, e) in fields {
                collect_used_vars(e, out);
            }
        }
        SpecExprKind::Lambda { body, .. } => collect_used_vars(body, out),
        SpecExprKind::Loop { condition, body } => {
            collect_used_vars(condition, out);
            collect_used_vars(body, out);
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            if let Some(c) = condition {
                collect_used_vars(c, out);
            }
            collect_used_vars(body, out);
        }
        SpecExprKind::Each {
            stop, source, body, ..
        } => {
            if let Some(s) = stop {
                collect_used_vars(s, out);
            }
            collect_used_vars(source, out);
            collect_used_vars(body, out);
        }
        SpecExprKind::Handle(h) => {
            collect_used_vars(&h.body, out);
            if let Some(r) = &h.ret {
                collect_used_vars(r, out);
            }
            for eff in &h.effects {
                for op in &eff.operations {
                    collect_used_vars(&op.function, out);
                }
            }
            for arm in &h.errors {
                if let Some(g) = &arm.guard {
                    collect_used_vars(g, out);
                }
                collect_used_vars(&arm.body, out);
            }
        }
        _ => {}
    }
}

/// Collects mutable `var` names read or assigned by `stmt`.
pub fn collect_stmt_vars(stmt: &SpecStmt, out: &mut BTreeSet<String>) {
    match stmt {
        SpecStmt::Let { value, .. }
        | SpecStmt::Var { value, .. }
        | SpecStmt::Expr(value)
        | SpecStmt::Fun { value, .. } => collect_used_vars(value, out),
        SpecStmt::Assign(name, value) => {
            out.insert(name.clone());
            collect_used_vars(value, out);
        }
    }
}
