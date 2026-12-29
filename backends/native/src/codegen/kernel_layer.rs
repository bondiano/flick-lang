//! POSIX `Layer`, `Context`, and `MemoMap` foreign lowering (`par_layer.c`).

use flick_backend_support::specialize::{SpecExpr, SpecExprKind};
use flick_ir::{IrType, TypeRef};

use super::CodegenError;
use super::collections::{collection_elem_layout, collection_item_type, emit_array_element_store};
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::TAG_LIST;
use super::types::{LlvmType, llvm_type_of_rep_unboxed, split_fun_type};
use super::unboxed_box::emit_unbox_value;

impl FnLower<'_> {
    fn require_layer_decls(&mut self) {
        self.rt.require_par_stream(self.mw);
        for (name, sig) in [
            ("flick_layer_empty", "declare ptr @flick_layer_empty()"),
            (
                "flick_layer_succeed",
                "declare ptr @flick_layer_succeed(ptr, ptr)",
            ),
            (
                "flick_layer_succeed_context",
                "declare ptr @flick_layer_succeed_context(ptr)",
            ),
            (
                "flick_layer_sync",
                "declare ptr @flick_layer_sync(ptr, ptr)",
            ),
            (
                "flick_layer_sync_context",
                "declare ptr @flick_layer_sync_context(ptr)",
            ),
            (
                "flick_layer_effect",
                "declare ptr @flick_layer_effect(ptr, ptr)",
            ),
            (
                "flick_layer_effect_context",
                "declare ptr @flick_layer_effect_context(ptr)",
            ),
            (
                "flick_layer_effect_discard",
                "declare ptr @flick_layer_effect_discard(ptr)",
            ),
            (
                "flick_layer_suspend",
                "declare ptr @flick_layer_suspend(ptr)",
            ),
            ("flick_layer_unwrap", "declare ptr @flick_layer_unwrap(ptr)"),
            (
                "flick_layer_merge",
                "declare ptr @flick_layer_merge(ptr, ptr)",
            ),
            (
                "flick_layer_merge_all",
                "declare ptr @flick_layer_merge_all(ptr, ptr)",
            ),
            (
                "flick_layer_provide",
                "declare ptr @flick_layer_provide(ptr, ptr, i32)",
            ),
            ("flick_layer_fresh", "declare ptr @flick_layer_fresh(ptr)"),
            (
                "flick_layer_flat_map",
                "declare ptr @flick_layer_flat_map(ptr, ptr)",
            ),
            ("flick_layer_tap", "declare ptr @flick_layer_tap(ptr, ptr)"),
            ("flick_layer_or_die", "declare ptr @flick_layer_or_die(ptr)"),
            (
                "flick_layer_catch",
                "declare ptr @flick_layer_catch(ptr, ptr)",
            ),
            (
                "flick_layer_update_service",
                "declare ptr @flick_layer_update_service(ptr, ptr, ptr)",
            ),
            (
                "flick_layer_from_build",
                "declare ptr @flick_layer_from_build(ptr, i32)",
            ),
            ("flick_layer_run", "declare ptr @flick_layer_run(ptr, ptr)"),
            ("flick_layer_build", "declare ptr @flick_layer_build(ptr)"),
            (
                "flick_layer_build_with_memo",
                "declare ptr @flick_layer_build_with_memo(ptr, ptr)",
            ),
            ("flick_memo_make", "declare ptr @flick_memo_make()"),
            ("flick_memo_fork", "declare ptr @flick_memo_fork(ptr)"),
            ("flick_memo_current", "declare ptr @flick_memo_current()"),
        ] {
            self.mw.declare_extern(name, sig);
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "dispatches all flick:rt / flick:Layer foreign combinators"
    )]
    pub(super) fn try_lower_layer_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let is_layer_rt = fmod == "flick:rt"
            && matches!(
                fname,
                "layerSucceed" | "layerMerge" | "layerOverride" | "layerRun"
            );
        if !is_layer_rt && fmod != "flick:Layer" {
            return Ok(None);
        }
        self.ensure_posix_par(whole.span)?;
        self.require_layer_decls();
        let ret_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());

        match (fmod, fname) {
            ("flick:Layer", "empty") if evaled.is_empty() => {
                let r = self.fw.fresh_reg("lyr.e");
                self.fw
                    .emit(&format!("{r} = call ptr @flick_layer_empty()"));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            ("flick:rt", "layerSucceed") if evaled.len() == 2 => {
                let tag = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let impl_ty = unwrap_box_ty(raw_args[1]);
                let impl_dict = self.emit_box_service_impl(&evaled[1], impl_ty.as_ref());
                let r = self.fw.fresh_reg("lyr.s");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_layer_succeed(ptr {}, ptr {})",
                    tag.repr, impl_dict.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            ("flick:Layer", "succeedContext") if evaled.len() == 1 => {
                let c = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("lyr.sc");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_layer_succeed_context(ptr {})",
                    c.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            ("flick:Layer", "sync") if evaled.len() == 2 => {
                let tag = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let impl_ty = raw_args[1].ty.as_ref().map(|t| split_fun_type(t, 1).1);
                let make_cl = self.emit_wrap_service_factory_unary(&evaled[1], impl_ty.as_ref());
                let r = self.fw.fresh_reg("lyr.sy");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_layer_sync(ptr {}, ptr {})",
                    tag.repr, make_cl.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            ("flick:Layer", "syncContext" | "suspend") if evaled.len() == 1 => {
                let cfn = if fname == "suspend" {
                    "flick_layer_suspend"
                } else {
                    "flick_layer_sync_context"
                };
                let adapted = self.emit_adapt_unit_fn_to_boxed(&evaled[0], raw_args[0]);
                let r = self.fw.fresh_reg("lyr.u");
                self.fw
                    .emit(&format!("{r} = call ptr @{cfn}(ptr {})", adapted.repr));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            ("flick:Layer", "effect") if evaled.len() == 2 => {
                let tag = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let impl_ty = extract_eff_value_ty(raw_args[1]);
                let eff_cl = self.emit_wrap_service_factory_eff(&evaled[1], impl_ty.as_ref());
                let r = self.fw.fresh_reg("lyr.ef");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_layer_effect(ptr {}, ptr {})",
                    tag.repr, eff_cl.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            ("flick:Layer", "effectContext" | "effectDiscard" | "unwrap") if evaled.len() == 1 => {
                let cfn = match fname {
                    "effectContext" => "flick_layer_effect_context",
                    "effectDiscard" => "flick_layer_effect_discard",
                    _ => "flick_layer_unwrap",
                };
                let e = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("lyr.ec");
                self.fw
                    .emit(&format!("{r} = call ptr @{cfn}(ptr {})", e.repr));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            ("flick:rt", "layerMerge" | "layerOverride") if evaled.len() == 2 => {
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let b = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("lyr.m");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_layer_merge(ptr {}, ptr {})",
                    a.repr, b.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            ("flick:Layer", "flickMergeAll") if evaled.len() == 2 => {
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let b = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("lyr.ma");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_layer_merge_all(ptr {}, ptr {})",
                    a.repr, b.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            ("flick:Layer", "provide" | "provideMerge") if evaled.len() == 2 => {
                let keep = i32::from(fname == "provideMerge");
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let b = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("lyr.p");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_layer_provide(ptr {}, ptr {}, i32 {keep})",
                    a.repr, b.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            ("flick:Layer", "fresh" | "orDie") if evaled.len() == 1 => {
                let cfn = if fname == "fresh" {
                    "flick_layer_fresh"
                } else {
                    "flick_layer_or_die"
                };
                let a = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("lyr.f");
                self.fw
                    .emit(&format!("{r} = call ptr @{cfn}(ptr {})", a.repr));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            ("flick:Layer", "flatMap" | "tap" | "catch") if evaled.len() == 2 => {
                let cfn = match fname {
                    "flatMap" => "flick_layer_flat_map",
                    "tap" => "flick_layer_tap",
                    _ => "flick_layer_catch",
                };
                let f = self.emit_adapt_unary_to_boxed(&evaled[0], raw_args[0]);
                let l = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("lyr.c");
                self.fw.emit(&format!(
                    "{r} = call ptr @{cfn}(ptr {}, ptr {})",
                    f.repr, l.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            ("flick:Layer", "updateService") if evaled.len() == 3 => {
                let tag = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let f = self.emit_adapt_unary_to_boxed(&evaled[1], raw_args[1]);
                let l = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("lyr.us");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_layer_update_service(ptr {}, ptr {}, ptr {})",
                    tag.repr, f.repr, l.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            ("flick:Layer", "flickFromBuild" | "flickFromBuildMemo") if evaled.len() == 1 => {
                let memo = i32::from(fname == "flickFromBuildMemo");
                let f = self.emit_adapt_unary_to_boxed(&evaled[0], raw_args[0]);
                let r = self.fw.fresh_reg("lyr.fb");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_layer_from_build(ptr {}, i32 {memo})",
                    f.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            ("flick:rt", "layerRun") if evaled.len() == 2 => {
                let l = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let body = self.emit_adapt_unit_fn_to_boxed(&evaled[1], raw_args[1]);
                let raw = self.fw.fresh_reg("lyr.run");
                self.fw.emit(&format!(
                    "{raw} = call ptr @flick_layer_run(ptr {}, ptr {})",
                    l.repr, body.repr
                ));
                Ok(Some(emit_unbox_value(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &LlvmVal::new(LlvmType::Ptr, raw),
                    ret_ty,
                    true,
                )))
            }
            ("flick:Layer", "build") if evaled.len() == 1 => {
                let l = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("lyr.b");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_layer_build(ptr {})",
                    l.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            ("flick:Layer", "flickBuildWithMemoMap") if evaled.len() == 2 => {
                let m = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let l = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("lyr.bm");
                self.fw.emit(&format!(
                    "{r} = call ptr @flick_layer_build_with_memo(ptr {}, ptr {})",
                    m.repr, l.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            ("flick:Layer", "flickMakeMemoMap" | "flickCurrentMemoMap") => {
                for v in evaled {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, v);
                }
                let cfn = if fname == "flickMakeMemoMap" {
                    "flick_memo_make"
                } else {
                    "flick_memo_current"
                };
                let r = self.fw.fresh_reg("memo.v");
                self.fw.emit(&format!("{r} = call ptr @{cfn}()"));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            ("flick:Layer", "forkMemoMap") if evaled.len() == 1 => {
                let m = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let r = self.fw.fresh_reg("memo.fk");
                self.fw
                    .emit(&format!("{r} = call ptr @flick_memo_fork(ptr {})", m.repr));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &m);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, r)))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn emit_posix_time_nanos(&mut self, monotonic: bool) -> LlvmVal {
        self.rt.usage.mark_posix();
        self.rt.require_bigint(self.mw);
        let ns = self.fw.fresh_reg("tns");
        let bi = self.fw.fresh_reg("tns.bi");
        if monotonic {
            self.mw.declare_extern(
                "flick_posix_monotonic_ns",
                "declare i64 @flick_posix_monotonic_ns() nounwind",
            );
            self.fw
                .emit(&format!("{ns} = call i64 @flick_posix_monotonic_ns()"));
            self.fw
                .emit(&format!("{bi} = call ptr @flick_bigint_from_u64(i64 {ns})"));
        } else {
            self.mw.declare_extern(
                "flick_posix_current_time_nanos",
                "declare i64 @flick_posix_current_time_nanos() nounwind",
            );
            self.fw.emit(&format!(
                "{ns} = call i64 @flick_posix_current_time_nanos()"
            ));
            self.fw
                .emit(&format!("{bi} = call ptr @flick_bigint_from_i64(i64 {ns})"));
        }
        LlvmVal::new(LlvmType::Ptr, bi)
    }

    pub(super) fn emit_posix_env_vars(&mut self, ret_ty: Option<&TypeRef>) -> LlvmVal {
        self.rt.usage.mark_posix();
        self.rt.require_utf16(self.mw);
        self.rt.require_array(self.mw);
        self.mw.declare_extern(
            "flick_posix_env_count",
            "declare i32 @flick_posix_env_count() nounwind",
        );
        self.mw.declare_extern(
            "flick_posix_env_at",
            "declare void @flick_posix_env_at(i32, ptr, ptr) nounwind",
        );
        let elem_ref = collection_item_type(ret_ty);
        let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        );
        let count = self.fw.fresh_reg("envs.n");
        self.fw
            .emit(&format!("{count} = call i32 @flick_posix_env_count()"));
        let arr = self.emit_array_new_for_layout(
            &count, &count, elem_ty, elem_size, elem_kind, TAG_LIST, "envs.a",
        );
        let arr_val = LlvmVal::new(LlvmType::Ptr, arr);
        let idx_slot = self.fw.fresh_reg("envs.ip");
        let k_slot = self.fw.fresh_reg("envs.kp");
        let v_slot = self.fw.fresh_reg("envs.vp");
        self.fw.emit_alloca(&idx_slot, "i32");
        self.fw.emit_alloca(&k_slot, "ptr");
        self.fw.emit_alloca(&v_slot, "ptr");
        self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));
        let lc = self.fw.fresh_label("envs.c");
        let lb = self.fw.fresh_label("envs.b");
        let ld = self.fw.fresh_label("envs.d");
        self.fw.emit_term(&format!("br label %{lc}"));
        self.fw.start_block(&lc);
        let i = self.fw.fresh_reg("envs.i");
        let ok = self.fw.fresh_reg("envs.lt");
        self.fw.emit(&format!("{i} = load i32, ptr {idx_slot}"));
        self.fw.emit(&format!("{ok} = icmp slt i32 {i}, {count}"));
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{lb}, label %{ld}"));
        self.fw.start_block(&lb);
        self.fw.emit(&format!(
            "call void @flick_posix_env_at(i32 {i}, ptr {k_slot}, ptr {v_slot})"
        ));
        let kv = self.fw.fresh_reg("envs.k");
        let vv = self.fw.fresh_reg("envs.v");
        self.fw.emit(&format!("{kv} = load ptr, ptr {k_slot}"));
        self.fw.emit(&format!("{vv} = load ptr, ptr {v_slot}"));
        let pair = self.emit_pair(
            LlvmVal::new(LlvmType::Ptr, kv),
            LlvmVal::new(LlvmType::Ptr, vv),
            elem_ref,
        );
        let coerced = self.coerce(pair, elem_ty);
        emit_array_element_store(
            self,
            &arr_val,
            &LlvmVal::new(LlvmType::I32, i.clone()),
            coerced,
            elem_ty,
            elem_size,
            elem_kind,
        );
        let ni = self.fw.fresh_reg("envs.ni");
        self.fw.emit(&format!("{ni} = add i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {ni}, ptr {idx_slot}"));
        self.fw.emit_term(&format!("br label %{lc}"));
        self.fw.start_block(&ld);
        arr_val
    }
}

fn unwrap_box_ty(expr: &SpecExpr) -> Option<TypeRef> {
    match &expr.kind {
        SpecExprKind::Box {
            from_ty,
            expr: inner,
        } => from_ty.clone().or_else(|| inner.ty.clone()),
        _ => expr.ty.clone(),
    }
}

fn extract_eff_value_ty(expr: &SpecExpr) -> Option<TypeRef> {
    let ty = unwrap_box_ty(expr)?;
    match &*ty {
        IrType::Named { name, args, .. } if name == "Eff" => args.last().cloned(),
        _ => None,
    }
}
