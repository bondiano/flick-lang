//! C-ABI trampoline and 64-bit value pack/unpack helpers for `kernel_par_stream` (`#2540`).

use std::collections::BTreeSet;
use std::mem;

use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecParam, SpecPat, SpecializedDef, SymbolId, ValueRep,
};
use flick_ir::{IrType, ItemKind, Lit, Stage};

use super::CodegenError;
use super::closure::lower_lambda;
use super::expr::FnLower;
use super::ir_writer::{FuncWriter, ModuleWriter, SourceMapEntry};
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::runtime_calls::RuntimeEmitter;
use super::types::LlvmType;
use super::unboxed::{UnboxedCatalog, emit_box_value, emit_unbox_value};

impl FnLower<'_> {
    pub(super) fn emit_scope_body_tramp(&mut self, ret_ty: LlvmType) -> String {
        let name = self.fresh_tramp_name("scope_tramp", "<scope:tramp>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let entry =
            self.rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &[LlvmType::Ptr], 0);
        let res = fw.fresh_reg("sc.res");
        fw.emit(&format!(
            "{res} = call {} {}(ptr %cl, ptr %scope)",
            ret_ty.ir_name(),
            entry.repr
        ));
        fw.emit(&format!("store {} {res}, ptr %out_slot", ret_ty.ir_name()));
        fw.emit_term("ret void");
        self.mw.push_function(&format!(
            "define internal void @{name}(ptr %cl, ptr %scope, ptr %out_slot) {{\n{}}}",
            fw.buf
        ));
        name
    }

    pub(super) fn emit_close_tramp(&mut self) -> String {
        let name = self.fresh_tramp_name("close_tramp", "<scope:close>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let entry =
            self.rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &[LlvmType::Ptr], 0);
        let res = fw.fresh_reg("cl.ret");
        fw.emit(&format!(
            "{res} = call ptr {}(ptr %cl, ptr %exit)",
            entry.repr
        ));
        emit_release_val(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &LlvmVal::new(LlvmType::Ptr, res),
        );
        fw.emit_term("ret void");
        self.mw.push_function(&format!(
            "define internal void @{name}(ptr %cl, ptr %exit) {{\n{}}}",
            fw.buf
        ));
        name
    }

    pub(super) fn emit_pred_tramp(&mut self, elem_ty: LlvmType) -> String {
        let name = self.fresh_tramp_name("pred_tramp", "<stream:pred>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let entry =
            self.rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &[LlvmType::Ptr], 0);
        let elem = unpack_from_i64(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            "%ebits",
            elem_ty,
            false,
        );
        if self.catalog.is_managed(elem.ty) {
            emit_retain_val(self.catalog, self.mw, self.rt, &mut fw, &elem);
        }
        let b = fw.fresh_reg("pr.b");
        let z = fw.fresh_reg("pr.z");
        fw.emit(&format!(
            "{b} = call i1 {}(ptr %cl, {} {})",
            entry.repr,
            elem.ty.ir_name(),
            elem.repr
        ));
        fw.emit(&format!("{z} = zext i1 {b} to i32"));
        fw.emit_term(&format!("ret i32 {z}"));
        self.mw.push_function(&format!(
            "define internal i32 @{name}(ptr %cl, i64 %ebits) {{\n{}}}",
            fw.buf
        ));
        name
    }

    pub(super) fn emit_map_tramp(&mut self, in_ty: LlvmType, out_ty: LlvmType) -> String {
        let name = self.fresh_tramp_name("map_tramp", "<stream:map>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let entry =
            self.rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &[LlvmType::Ptr], 0);
        let arg = unpack_from_i64(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            "%ebits",
            in_ty,
            true,
        );
        let res = fw.fresh_reg("mp.res");
        fw.emit(&format!(
            "{res} = call {} {}(ptr %cl, {} {})",
            out_ty.ir_name(),
            entry.repr,
            arg.ty.ir_name(),
            arg.repr
        ));
        let (bits, _) = pack_to_i64(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &LlvmVal::new(out_ty, res),
        );
        fw.emit_term(&format!("ret i64 {bits}"));
        self.mw.push_function(&format!(
            "define internal i64 @{name}(ptr %cl, i64 %ebits) {{\n{}}}",
            fw.buf
        ));
        name
    }

    pub(super) fn emit_fold_tramp(
        &mut self,
        acc_ty: LlvmType,
        elem_ty: LlvmType,
        cb_expr: &SpecExpr,
    ) -> String {
        let cl_ret_ty = match &cb_expr.kind {
            SpecExprKind::Lambda { body, .. } => match &body.rep {
                ValueRep::Unboxed(t) => {
                    super::types::llvm_type_of_ref_unboxed(self.program, self.catalog, t)
                }
                ValueRep::Boxed => LlvmType::Ptr,
            },
            _ => acc_ty,
        };
        let name = self.fresh_tramp_name("fold_tramp", "<stream:fold>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let entry =
            self.rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &[LlvmType::Ptr], 0);
        let acc = fw.fresh_reg("fl.acc");
        fw.emit(&format!("{acc} = load {}, ptr %acc_slot", acc_ty.ir_name()));
        let elem = unpack_from_i64(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            "%ebits",
            elem_ty,
            true,
        );
        let nxt_raw = fw.fresh_reg("fl.nxt");
        fw.emit(&format!(
            "{nxt_raw} = call {} {}(ptr %cl, {} {acc}, {} {})",
            cl_ret_ty.ir_name(),
            entry.repr,
            acc_ty.ir_name(),
            elem.ty.ir_name(),
            elem.repr
        ));
        let nxt_val = if cl_ret_ty == acc_ty {
            LlvmVal::new(acc_ty, nxt_raw)
        } else if cl_ret_ty == LlvmType::Ptr {
            emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut fw,
                &LlvmVal::new(LlvmType::Ptr, nxt_raw),
                acc_ty,
                true,
            )
        } else {
            emit_box_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut fw,
                &LlvmVal::new(cl_ret_ty, nxt_raw),
            )
        };
        fw.emit(&format!(
            "store {} {}, ptr %acc_slot",
            acc_ty.ir_name(),
            nxt_val.repr
        ));
        fw.emit_term("ret void");
        self.mw.push_function(&format!(
            "define internal void @{name}(ptr %cl, ptr %acc_slot, i64 %ebits) {{\n{}}}",
            fw.buf
        ));
        name
    }

    pub(super) fn emit_acc_drop_tramp(&mut self, acc_ty: LlvmType) -> String {
        if !self.catalog.is_managed(acc_ty) {
            return "null".into();
        }
        let name = self.fresh_tramp_name("accdrop", "<stream:accdrop>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cur = fw.fresh_reg("ad.v");
        fw.emit(&format!("{cur} = load {}, ptr %acc_slot", acc_ty.ir_name()));
        let val = LlvmVal::new(acc_ty, cur);
        emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &val);
        fw.emit_term("ret void");
        self.mw.push_function(&format!(
            "define internal void @{name}(ptr %acc_slot) {{\n{}}}",
            fw.buf
        ));
        format!("@{name}")
    }

    pub(super) fn fresh_tramp_name(&mut self, prefix: &str, file: &str) -> String {
        let id = self.mw.source_map.len();
        let name = format!("__flick_{prefix}_{id}");
        self.mw.source_map.push(SourceMapEntry {
            symbol: name.clone(),
            file: file.into(),
            line: 0,
            column: 0,
        });
        name
    }

    /// Synthesizes a closure when a built-in kernel foreign (such as `Resource.masked`,
    /// `Stream.filter`, `Stream.map_effect_par`, or `Stream.run_fold`) is partially
    /// applied or used as a first-class value (`args.len() < full_arity`).
    #[expect(
        clippy::too_many_lines,
        reason = "builds eta-expanded closure AST wrapping partially applied kernel foreign"
    )]
    pub(super) fn try_lower_partial_kernel_foreign(
        &mut self,
        module: &str,
        name: &str,
        args: &[&SpecExpr],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let foreign_decl = self.program.modules.iter().find_map(|m| {
            (m.name == module).then(|| {
                m.items.iter().find_map(|item| match &item.kind {
                    ItemKind::Foreign(f) if f.name == name => Some(f),
                    _ => None,
                })
            })?
        });
        let max_missing = foreign_decl
            .filter(|f| f.arity > 0)
            .map(|f| f.arity.saturating_sub(args.len()));
        if max_missing == Some(0) {
            return Ok(None);
        }
        let resolved_ty = whole.ty.clone().or_else(|| {
            let mut ty = foreign_decl?.ty.clone()?;
            for _ in 0..args.len() {
                while let IrType::Forall { body, .. } = &*ty {
                    ty = body.clone();
                }
                match &*ty {
                    IrType::Fun { result, .. } => ty = result.clone(),
                    _ => return None,
                }
            }
            Some(ty)
        });
        let Some(mut cursor) = resolved_ty.clone() else {
            return Ok(None);
        };
        while let IrType::Forall { body, .. } = &*cursor {
            cursor = body.clone();
        }
        let mut missing_tys = Vec::new();
        let limit = max_missing.unwrap_or(usize::MAX);
        while missing_tys.len() < limit
            && let IrType::Fun { param, result, .. } = &*cursor
        {
            missing_tys.push(param.clone());
            cursor = result.clone();
        }
        if missing_tys.is_empty() {
            return Ok(None);
        }
        let span = whole.span;
        let mut call = SpecExpr {
            kind: SpecExprKind::CallForeign {
                module: module.to_owned(),
                name: name.to_owned(),
                dicts: Vec::new(),
                polymorphic: false,
                target: SymbolId(format!("{module}.{name}")),
            },
            span,
            ty: None,
            rep: ValueRep::Boxed,
        };
        for a in args {
            call = SpecExpr {
                kind: SpecExprKind::App {
                    func: Box::new(call),
                    arg: Box::new((*a).clone()),
                    stage: Stage::Runtime,
                    arg_first: false,
                },
                span,
                ty: None,
                rep: ValueRep::Boxed,
            };
        }
        let mut params = Vec::with_capacity(missing_tys.len());
        let mut cur_ty = resolved_ty;
        for (idx, pty) in missing_tys.into_iter().enumerate() {
            let pname = format!("$kfarg_{idx}");
            if let Some(t) = &cur_ty {
                let mut next = t.clone();
                while let IrType::Forall { body, .. } = &*next {
                    next = body.clone();
                }
                cur_ty = match &*next {
                    IrType::Fun { result, .. } => Some(result.clone()),
                    _ => None,
                };
            }
            let arg_expr = SpecExpr {
                kind: SpecExprKind::Local(pname.clone()),
                span,
                ty: Some(pty.clone()),
                rep: ValueRep::Unboxed(pty.clone()),
            };
            call = SpecExpr {
                kind: SpecExprKind::App {
                    func: Box::new(call),
                    arg: Box::new(arg_expr),
                    stage: Stage::Runtime,
                    arg_first: false,
                },
                span,
                ty: cur_ty.clone(),
                rep: cur_ty
                    .as_ref()
                    .map_or(ValueRep::Boxed, |t| ValueRep::Unboxed(t.clone())),
            };
            params.push(SpecParam {
                boxed_ty: None,
                pat: SpecPat::Bind(pname),
                stage: Stage::Runtime,
                rep: ValueRep::Unboxed(pty),
                binder_reps: Vec::new(),
            });
        }
        lower_lambda(self, &params, &call, whole, live_after).map(Some)
    }
}

pub(super) fn eta_expand_bare_alias(def: &mut SpecializedDef) {
    let is_bare_fn = matches!(
        &def.body.kind,
        SpecExprKind::CallForeign { dicts, .. }
            | SpecExprKind::CallDirect { dicts, .. }
            | SpecExprKind::CallFallback { dicts, .. }
            if dicts.is_empty()
    );
    if !is_bare_fn {
        return;
    }
    let Some(mut cursor) = def.ty.clone() else {
        return;
    };
    let mut param_tys = Vec::new();
    while let IrType::Forall { body, .. } = &*cursor {
        cursor = body.clone();
    }
    while let IrType::Fun { param, result, .. } = &*cursor {
        param_tys.push(param.clone());
        cursor = result.clone();
    }
    if param_tys.is_empty() {
        return;
    }
    let span = def.body.span;
    let unit = SpecExpr {
        kind: SpecExprKind::Lit(Lit::Unit),
        span,
        ty: None,
        rep: ValueRep::Boxed,
    };
    let mut call = mem::replace(&mut def.body, unit);
    let mut params = Vec::with_capacity(param_tys.len());
    let mut cur_ty = def.ty.clone();
    for (idx, pty) in param_tys.into_iter().enumerate() {
        let name = format!("$eta_{idx}");
        if let Some(t) = &cur_ty {
            let mut next = t.clone();
            while let IrType::Forall { body, .. } = &*next {
                next = body.clone();
            }
            cur_ty = match &*next {
                IrType::Fun { result, .. } => Some(result.clone()),
                _ => None,
            };
        }
        let arg = SpecExpr {
            kind: SpecExprKind::Local(name.clone()),
            span,
            ty: Some(pty.clone()),
            rep: ValueRep::Unboxed(pty.clone()),
        };
        call = SpecExpr {
            kind: SpecExprKind::App {
                func: Box::new(call),
                arg: Box::new(arg),
                stage: Stage::Runtime,
                arg_first: false,
            },
            span,
            ty: cur_ty.clone(),
            rep: cur_ty
                .as_ref()
                .map_or(ValueRep::Boxed, |t| ValueRep::Unboxed(t.clone())),
        };
        params.push(SpecParam {
            boxed_ty: None,
            pat: SpecPat::Bind(name),
            stage: Stage::Runtime,
            rep: ValueRep::Unboxed(pty),
            binder_reps: Vec::new(),
        });
    }
    def.body = SpecExpr {
        kind: SpecExprKind::Lambda {
            params,
            body: Box::new(call),
        },
        span,
        ty: def.ty.clone(),
        rep: ValueRep::Boxed,
    };
}

pub(super) fn pack_to_i64(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    val: &LlvmVal,
) -> (String, u32) {
    match val.ty {
        LlvmType::I64 => (val.repr.clone(), 0),
        LlvmType::I1 | LlvmType::I8 | LlvmType::I16 | LlvmType::I32 => {
            let r = fw.fresh_reg("pk.z");
            fw.emit(&format!(
                "{r} = zext {} {} to i64",
                val.ty.ir_name(),
                val.repr
            ));
            (r, 0)
        }
        LlvmType::F64 => {
            let r = fw.fresh_reg("pk.f");
            fw.emit(&format!("{r} = bitcast double {} to i64", val.repr));
            (r, 0)
        }
        LlvmType::F32 => {
            let i = fw.fresh_reg("pk.fi");
            let r = fw.fresh_reg("pk.fz");
            fw.emit(&format!("{i} = bitcast float {} to i32", val.repr));
            fw.emit(&format!("{r} = zext i32 {i} to i64"));
            (r, 0)
        }
        LlvmType::Ptr => {
            let r = fw.fresh_reg("pk.p");
            fw.emit(&format!("{r} = ptrtoint ptr {} to i64", val.repr));
            (r, 1)
        }
        LlvmType::Agg(_) => {
            let boxed = emit_box_value(catalog, mw, rt, fw, val);
            let r = fw.fresh_reg("pk.a");
            fw.emit(&format!("{r} = ptrtoint ptr {} to i64", boxed.repr));
            (r, 1)
        }
    }
}

pub(super) fn unpack_from_i64(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    bits: &str,
    target: LlvmType,
    consume_ptr: bool,
) -> LlvmVal {
    match target {
        LlvmType::I64 => LlvmVal::new(LlvmType::I64, bits),
        LlvmType::I1 | LlvmType::I8 | LlvmType::I16 | LlvmType::I32 => {
            let r = fw.fresh_reg("up.i");
            fw.emit(&format!("{r} = trunc i64 {bits} to {}", target.ir_name()));
            LlvmVal::new(target, r)
        }
        LlvmType::F64 => {
            let r = fw.fresh_reg("up.f");
            fw.emit(&format!("{r} = bitcast i64 {bits} to double"));
            LlvmVal::new(LlvmType::F64, r)
        }
        LlvmType::F32 => {
            let i = fw.fresh_reg("up.fi");
            let r = fw.fresh_reg("up.f");
            fw.emit(&format!("{i} = trunc i64 {bits} to i32"));
            fw.emit(&format!("{r} = bitcast i32 {i} to float"));
            LlvmVal::new(LlvmType::F32, r)
        }
        LlvmType::Ptr => {
            let r = fw.fresh_reg("up.p");
            fw.emit(&format!("{r} = inttoptr i64 {bits} to ptr"));
            LlvmVal::new(LlvmType::Ptr, r)
        }
        LlvmType::Agg(_) => {
            let p = fw.fresh_reg("up.ap");
            fw.emit(&format!("{p} = inttoptr i64 {bits} to ptr"));
            emit_unbox_value(
                catalog,
                mw,
                rt,
                fw,
                &LlvmVal::new(LlvmType::Ptr, p),
                target,
                consume_ptr,
            )
        }
    }
}
