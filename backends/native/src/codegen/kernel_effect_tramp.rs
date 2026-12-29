//! Shared extern declarations and C-ABI trampoline emitters for structured
//! effects, resources, lazy cells, arenas, and `Duration` (`#2540`).

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, ValueRep};
use flick_ir::{IrType, TypeRef};

use super::closure::emit_curried_closure_call_in_fw;
use super::expr::FnLower;
use super::ir_writer::{FuncWriter, ModuleWriter};
use super::kernel_par_tramp::{pack_to_i64, unpack_from_i64};
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::runtime_calls::{RuntimeEmitter, TAG_ADT};
use super::types::{LlvmType, llvm_type_of_ref_unboxed, split_fun_type};
use super::unboxed::{UnboxedCatalog, emit_box_value, emit_construct_unboxed, emit_unbox_value};

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "static table of POSIX effect, lazy, arena, scoped-ref, and debug extern declarations"
    )]
    pub(super) fn require_effect_decls(&mut self) {
        self.rt.require_par_stream(self.mw);
        for (sym, decl) in [
            (
                "flick_par_exit_new",
                "declare noalias ptr @flick_par_exit_new(i32, i64, i32) nounwind",
            ),
            (
                "flick_par_exit_has_fails",
                "declare i1 @flick_par_exit_has_fails(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_exit_has_dies",
                "declare i1 @flick_par_exit_has_dies(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_exit_code",
                "declare i32 @flick_par_exit_code(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_exit_bits",
                "declare i64 @flick_par_exit_bits(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_exit_is_ptr",
                "declare i32 @flick_par_exit_is_ptr(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_exit_value_retained",
                "declare i64 @flick_par_exit_value_retained(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_effect_die",
                "declare void @flick_effect_die(ptr) noreturn",
            ),
            (
                "flick_effect_never",
                "declare void @flick_effect_never() noreturn",
            ),
            (
                "flick_effect_yield_now",
                "declare void @flick_effect_yield_now()",
            ),
            (
                "flick_effect_sleep_ms",
                "declare void @flick_effect_sleep_ms(double)",
            ),
            (
                "flick_effect_acquire_release",
                "declare i64 @flick_effect_acquire_release(ptr, ptr, ptr, ptr, i32)",
            ),
            (
                "flick_effect_bracket",
                "declare i64 @flick_effect_bracket(ptr, ptr, ptr, ptr, ptr, ptr, i32, i32)",
            ),
            (
                "flick_effect_ensuring",
                "declare i64 @flick_effect_ensuring(ptr, ptr, ptr, ptr, i32)",
            ),
            (
                "flick_effect_or_die",
                "declare i64 @flick_effect_or_die(ptr, ptr)",
            ),
            (
                "flick_effect_exit",
                "declare noalias ptr @flick_effect_exit(ptr, ptr, i32) nounwind",
            ),
            (
                "flick_effect_on_error",
                "declare i64 @flick_effect_on_error(ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_effect_on_exit",
                "declare i64 @flick_effect_on_exit(ptr, ptr, ptr, ptr, i32)",
            ),
            (
                "flick_effect_ignore",
                "declare void @flick_effect_ignore(ptr, ptr, i32, i32)",
            ),
            (
                "flick_effect_catch_defect",
                "declare i64 @flick_effect_catch_defect(ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_effect_parallel",
                "declare void @flick_effect_parallel(ptr, ptr, i32, ptr, ptr, i32, ptr, ptr)",
            ),
            (
                "flick_effect_timeout",
                "declare i64 @flick_effect_timeout(double, ptr, ptr, i32, ptr)",
            ),
            (
                "flick_par_lazy_make",
                "declare noalias ptr @flick_par_lazy_make(ptr, ptr, i32) nounwind",
            ),
            (
                "flick_par_lazy_done",
                "declare noalias ptr @flick_par_lazy_done(i64, i32) nounwind",
            ),
            (
                "flick_par_lazy_force",
                "declare i64 @flick_par_lazy_force(ptr)",
            ),
            (
                "flick_par_arena_make",
                "declare noalias ptr @flick_par_arena_make(ptr) nounwind",
            ),
            (
                "flick_par_arena_alloc",
                "declare noalias ptr @flick_par_arena_alloc(ptr, i64, i32)",
            ),
            (
                "flick_par_arena_get",
                "declare i64 @flick_par_arena_get(ptr)",
            ),
            (
                "flick_par_sref_from_acquire",
                "declare noalias ptr @flick_par_sref_from_acquire(ptr, ptr, ptr, i32)",
            ),
            (
                "flick_par_sref_make",
                "declare noalias ptr @flick_par_sref_make(ptr, i64, i32) nounwind",
            ),
            (
                "flick_par_sref_use",
                "declare i64 @flick_par_sref_use(ptr, ptr, ptr)",
            ),
            (
                "flick_par_sref_set",
                "declare void @flick_par_sref_set(ptr, ptr, ptr, i32)",
            ),
            (
                "flick_par_scope_add_thunk",
                "declare void @flick_par_scope_add_thunk(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_debug_echo_val",
                "declare void @flick_debug_echo_val(ptr nocapture readonly, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_posix_monotonic_ns",
                "declare i64 @flick_posix_monotonic_ns() nounwind",
            ),
        ] {
            self.mw.declare_extern(sym, decl);
        }
    }

    pub(super) fn resolve_eff_value_ty(
        &mut self,
        task_expr: &SpecExpr,
        fallback: LlvmType,
    ) -> LlvmType {
        let mut cur = task_expr;
        while let SpecExprKind::Box { expr: inner, .. } | SpecExprKind::Lift(inner, _) = &cur.kind {
            cur = inner;
        }
        if let SpecExprKind::Task(body) = &cur.kind {
            return match &body.rep {
                ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(self.program, self.catalog, t),
                ValueRep::Boxed => LlvmType::Ptr,
            };
        }
        if let Some(IrType::Named { args, .. }) = task_expr.ty.as_deref()
            && let Some(val_ty) = args.last()
        {
            return self.catalog.resolve_type(self.program, val_ty);
        }
        fallback
    }

    pub(super) fn resolve_cb_param_ret(
        &mut self,
        cb_expr: &SpecExpr,
        default_param: LlvmType,
        default_ret: LlvmType,
    ) -> (LlvmType, LlvmType) {
        let mut cur = cb_expr;
        while let SpecExprKind::Box { expr: inner, .. } | SpecExprKind::Lift(inner, _) = &cur.kind {
            cur = inner;
        }
        if let SpecExprKind::Lambda { params, body } = &cur.kind {
            let pty = params.first().map_or(default_param, |p| match &p.rep {
                ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(self.program, self.catalog, t),
                ValueRep::Boxed => LlvmType::Ptr,
            });
            let rty = match &body.rep {
                ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(self.program, self.catalog, t),
                ValueRep::Boxed => LlvmType::Ptr,
            };
            return (pty, rty);
        }
        if let SpecExprKind::Local(name) = &cur.kind {
            if let Some(&abi) = self.local_lambda_abis.get(name) {
                return abi;
            }
            if self.boxed_params.contains(name) {
                return (LlvmType::Ptr, LlvmType::Ptr);
            }
        }
        if !self.is_fallback_abi()
            && let Some(fty) = cur.ty.as_ref()
        {
            let (ps, r) = split_fun_type(fty, 1);
            let pty = ps.first().map_or(default_param, |t| {
                self.catalog.resolve_type(self.program, t)
            });
            let rty = self.catalog.resolve_type(self.program, &r);
            return (pty, rty);
        }
        if matches!(cur.rep, ValueRep::Boxed)
            && (self.is_fallback_abi()
                || !matches!(&cur.kind, SpecExprKind::Local(n) if !self.boxed_params.contains(n)))
        {
            return (LlvmType::Ptr, LlvmType::Ptr);
        }
        if let Some(fty) = cb_expr.ty.as_ref() {
            let (ps, r) = split_fun_type(fty, 1);
            let pty = ps.first().map_or(default_param, |t| {
                self.catalog.resolve_type(self.program, t)
            });
            let rty = self.catalog.resolve_type(self.program, &r);
            return (pty, rty);
        }
        (default_param, default_ret)
    }

    pub(super) fn resolve_cb2_abi(
        &mut self,
        cb_expr: &SpecExpr,
        def_p0: LlvmType,
        def_p1: LlvmType,
        def_ret: LlvmType,
    ) -> (LlvmType, LlvmType, LlvmType) {
        let mut cur = cb_expr;
        while let SpecExprKind::Box { expr: inner, .. } | SpecExprKind::Lift(inner, _) = &cur.kind {
            cur = inner;
        }
        if let SpecExprKind::Lambda { params, body } = &cur.kind {
            let rep_to_ty = |r: &ValueRep, catalog: &mut UnboxedCatalog| match r {
                ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(self.program, catalog, t),
                ValueRep::Boxed => LlvmType::Ptr,
            };
            if params.len() >= 2 {
                let p0 = rep_to_ty(&params[0].rep, self.catalog);
                let p1 = rep_to_ty(&params[1].rep, self.catalog);
                let rt = rep_to_ty(&body.rep, self.catalog);
                return (p0, p1, rt);
            }
            if params.len() == 1 {
                let p0 = rep_to_ty(&params[0].rep, self.catalog);
                let mut inner = body.as_ref();
                while let SpecExprKind::Box { expr: i, .. } | SpecExprKind::Lift(i, _) = &inner.kind
                {
                    inner = i;
                }
                if let SpecExprKind::Lambda {
                    params: ip,
                    body: ib,
                } = &inner.kind
                    && let Some(p1_spec) = ip.first()
                {
                    let p1 = rep_to_ty(&p1_spec.rep, self.catalog);
                    let rt = rep_to_ty(&ib.rep, self.catalog);
                    return (p0, p1, rt);
                }
            }
        }
        if matches!(cur.rep, ValueRep::Boxed) && self.is_fallback_abi() {
            return (LlvmType::Ptr, LlvmType::Ptr, LlvmType::Ptr);
        }
        cb_expr
            .ty
            .as_ref()
            .map_or((def_p0, def_p1, def_ret), |fty| {
                let (ps, r) = split_fun_type(fty, 2);
                let p0 = ps
                    .first()
                    .map_or(def_p0, |t| self.catalog.resolve_type(self.program, t));
                let p1 = ps
                    .get(1)
                    .map_or(def_p1, |t| self.catalog.resolve_type(self.program, t));
                let rt = self.catalog.resolve_type(self.program, &r);
                (p0, p1, rt)
            })
    }

    pub(super) fn emit_eff_thunk_tramp(&mut self, out_ty: LlvmType) -> String {
        let name = self.fresh_tramp_name("eff_thunk", "<eff:thunk>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let entry =
            self.rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &[LlvmType::Ptr], 0);
        let raw = fw.fresh_reg("et.r");
        fw.emit(&format!("{raw} = call ptr {}(ptr %cl)", entry.repr));
        let val = coerce_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            LlvmVal::new(LlvmType::Ptr, raw),
            out_ty,
        );
        let (bits, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut fw, &val);
        fw.emit_term(&format!("ret i64 {bits}"));
        self.mw
            .push_function(&format!("define internal i64 @{name}(ptr %cl) {{\n{fw}}}"));
        name
    }

    pub(super) fn emit_eff_unary_tramp(
        &mut self,
        in_ty: LlvmType,
        cb_param: LlvmType,
        cb_ret: LlvmType,
        out_ty: LlvmType,
    ) -> String {
        let name = self.fresh_tramp_name("eff_unary", "<eff:unary>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let arg0 = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%arg", in_ty, true);
        let arg_c = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, arg0, cb_param);
        let res = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &cl,
            &[arg_c],
            cb_ret,
        );
        let res_c = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, res, out_ty);
        let (bits, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut fw, &res_c);
        fw.emit_term(&format!("ret i64 {bits}"));
        self.mw.push_function(&format!(
            "define internal i64 @{name}(ptr %cl, i64 %arg) {{\n{fw}}}"
        ));
        name
    }

    pub(super) fn emit_eff_release_tramp(
        &mut self,
        in_ty: LlvmType,
        cb_param: LlvmType,
        cb_ret: LlvmType,
    ) -> String {
        let name = self.fresh_tramp_name("eff_rel", "<eff:rel>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let arg0 = unpack_from_i64(self.catalog, self.mw, self.rt, &mut fw, "%arg", in_ty, true);
        let arg_c = coerce_in_fw(self.catalog, self.mw, self.rt, &mut fw, arg0, cb_param);
        let res = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &cl,
            &[arg_c],
            cb_ret,
        );
        emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &res);
        fw.emit_term("ret void");
        self.mw.push_function(&format!(
            "define internal void @{name}(ptr %cl, i64 %arg) {{\n{fw}}}"
        ));
        name
    }

    pub(super) fn emit_opt_cause_close_tramp(&mut self, opt_ty: Option<&TypeRef>) -> String {
        let some_tag = self.option_ctor_tag_pub("Some").unwrap_or(1);
        let none_tag = self.option_ctor_tag_pub("None").unwrap_or(0);
        let opt_llvm = opt_ty.map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        let name = self.fresh_tramp_name("opt_close", "<scope:opt_close>");
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let ok = fw.fresh_reg("oc.ok");
        fw.emit(&format!(
            "{ok} = call i1 @flick_par_exit_is_success(ptr %exit)"
        ));
        let lbl_none = fw.fresh_label("oc.none");
        let lbl_some = fw.fresh_label("oc.some");
        let lbl_call = fw.fresh_label("oc.call");
        fw.emit_term(&format!("br i1 {ok}, label %{lbl_none}, label %{lbl_some}"));

        fw.start_block(&lbl_none);
        let none_v = if let LlvmType::Agg(aid) = opt_llvm {
            emit_construct_unboxed(self.catalog, &mut fw, aid, none_tag, &[])
        } else {
            self.rt
                .emit_heap_aggregate(self.mw, &mut fw, self.catalog, TAG_ADT, none_tag, &[])
        };
        fw.emit_term(&format!("br label %{lbl_call}"));

        fw.start_block(&lbl_some);
        let ex_val = LlvmVal::new(LlvmType::Ptr, "%exit");
        emit_retain_val(self.catalog, self.mw, self.rt, &mut fw, &ex_val);
        let some_v = if let LlvmType::Agg(aid) = opt_llvm {
            emit_construct_unboxed(self.catalog, &mut fw, aid, some_tag, &[ex_val])
        } else {
            self.rt.emit_heap_aggregate(
                self.mw,
                &mut fw,
                self.catalog,
                TAG_ADT,
                some_tag,
                &[ex_val],
            )
        };
        fw.emit_term(&format!("br label %{lbl_call}"));

        fw.start_block(&lbl_call);
        let opt_arg = fw.fresh_reg("oc.arg");
        fw.emit(&format!(
            "{opt_arg} = phi {} [ {}, %{lbl_none} ], [ {}, %{lbl_some} ]",
            opt_llvm.ir_name(),
            none_v.repr,
            some_v.repr
        ));
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let ret = emit_curried_closure_call_in_fw(
            self.catalog,
            self.mw,
            self.rt,
            &mut fw,
            &cl,
            &[LlvmVal::new(opt_llvm, opt_arg)],
            LlvmType::I32,
        );
        emit_release_val(self.catalog, self.mw, self.rt, &mut fw, &ret);
        fw.emit_term("ret void");
        self.mw.push_function(&format!(
            "define internal void @{name}(ptr %cl, ptr %exit) {{\n{fw}}}"
        ));
        name
    }

    pub(super) fn emit_unbox_duration_ms(&mut self, dur: &LlvmVal) -> LlvmVal {
        self.rt.usage.mark_duration();
        self.rt.require_bigint(self.mw);
        self.mw.declare_extern(
            "flick_dur_to_millis_f64",
            "declare double @flick_dur_to_millis_f64(ptr nocapture readonly) nounwind",
        );
        let p = self.coerce(dur.clone(), LlvmType::Ptr);
        let ms = self.fw.fresh_reg("dur.f64");
        self.fw.emit(&format!(
            "{ms} = call double @flick_dur_to_millis_f64(ptr {})",
            p.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &p);
        LlvmVal::new(LlvmType::F64, ms)
    }

    pub(super) fn emit_box_duration_ms(&mut self, ms: &LlvmVal) -> LlvmVal {
        self.rt.usage.mark_duration();
        self.rt.require_bigint(self.mw);
        self.mw.declare_extern(
            "flick_dur_from_millis_unchecked",
            "declare noalias ptr @flick_dur_from_millis_unchecked(double) nounwind",
        );
        let f = self.coerce(ms.clone(), LlvmType::F64);
        let d = self.fw.fresh_reg("dur.mk");
        self.fw.emit(&format!(
            "{d} = call ptr @flick_dur_from_millis_unchecked(double {})",
            f.repr
        ));
        LlvmVal::new(LlvmType::Ptr, d)
    }
}

pub(super) fn coerce_in_fw(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    val: LlvmVal,
    target: LlvmType,
) -> LlvmVal {
    if val.ty == target {
        return val;
    }
    if val.ty == LlvmType::Ptr {
        return emit_unbox_value(catalog, mw, rt, fw, &val, target, true);
    }
    if target == LlvmType::Ptr {
        return emit_box_value(catalog, mw, rt, fw, &val);
    }
    val
}
