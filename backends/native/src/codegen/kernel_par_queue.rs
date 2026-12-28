//! POSIX `Queue`, `Fiber`, `Deferred`, and sequential `Stream.map` / `from_queue`
//! kernel foreign lowering for `flick/native`.

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, ValueRep};
use flick_ir::{IrType, TypeRef};

use super::CodegenError;
use super::expr::FnLower;
use super::kernel_par_tramp::{pack_to_i64, unpack_from_i64};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::types::{LlvmType, llvm_type_of_ref_unboxed, llvm_type_of_rep_unboxed};

impl FnLower<'_> {
    pub(super) fn require_par_queue_decls(&mut self) {
        self.rt.require_par_stream(self.mw);
        for (sym, decl) in [
            (
                "flick_par_stream_map",
                "declare noalias ptr @flick_par_stream_map(ptr, ptr, ptr, i32) nounwind",
            ),
            (
                "flick_par_stream_from_queue",
                "declare noalias ptr @flick_par_stream_from_queue(ptr) nounwind",
            ),
            (
                "flick_par_queue_bounded",
                "declare noalias ptr @flick_par_queue_bounded(i32, i32) nounwind",
            ),
            (
                "flick_par_queue_unbounded",
                "declare noalias ptr @flick_par_queue_unbounded(i32) nounwind",
            ),
            (
                "flick_par_queue_offer",
                "declare i1 @flick_par_queue_offer(ptr, i64) nounwind",
            ),
            (
                "flick_par_queue_offer_all_array",
                "declare ptr @flick_par_queue_offer_all_array(ptr, ptr) nounwind",
            ),
            (
                "flick_par_queue_end",
                "declare i1 @flick_par_queue_end(ptr) nounwind",
            ),
            (
                "flick_par_queue_shutdown",
                "declare i1 @flick_par_queue_shutdown(ptr) nounwind",
            ),
            (
                "flick_par_queue_take_one",
                "declare i1 @flick_par_queue_take_one(ptr, ptr, ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_par_queue_take_batch",
                "declare i64 @flick_par_queue_take_batch(ptr, ptr, i64, ptr, ptr) nounwind",
            ),
            (
                "flick_par_fiber_spawn",
                "declare noalias ptr @flick_par_fiber_spawn(ptr, ptr, ptr, ptr, i32) nounwind",
            ),
            (
                "flick_par_fiber_join",
                "declare i64 @flick_par_fiber_join(ptr)",
            ),
            (
                "flick_par_fiber_interrupt",
                "declare void @flick_par_fiber_interrupt(ptr) nounwind",
            ),
            (
                "flick_par_deferred_make",
                "declare noalias ptr @flick_par_deferred_make() nounwind",
            ),
            (
                "flick_par_deferred_succeed",
                "declare i1 @flick_par_deferred_succeed(ptr, i64, i32) nounwind",
            ),
            (
                "flick_par_deferred_fail",
                "declare i1 @flick_par_deferred_fail(ptr, i64, i32) nounwind",
            ),
            (
                "flick_par_deferred_is_done",
                "declare i1 @flick_par_deferred_is_done(ptr) nounwind",
            ),
            (
                "flick_par_deferred_await",
                "declare i64 @flick_par_deferred_await(ptr)",
            ),
        ] {
            self.mw.declare_extern(sym, decl);
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "dispatches Queue, Fiber, Deferred, and sequential Stream foreigns"
    )]
    pub(super) fn try_lower_par_queue_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let ret_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        match (fmod, fname) {
            ("flick:Stream", "map" | "mapEffect") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_decls();
                let in_ty = self.resolve_stream_elem_ty(
                    raw_args[1].ty.as_ref(),
                    raw_args[0].ty.as_ref(),
                    0,
                );
                let out_ty =
                    self.resolve_stream_elem_ty(whole.ty.as_ref(), raw_args[0].ty.as_ref(), 1);
                let out_is_ptr = u32::from(matches!(out_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let tramp = self.emit_map_tramp(in_ty, out_ty);
                let out = self.fw.fresh_reg("st.map");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_map(ptr {}, ptr @{tramp}, ptr {}, i32 {out_is_ptr})",
                    evaled[1].repr, evaled[0].repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Stream", "fromQueue") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_decls();
                let out = self.fw.fresh_reg("st.fq");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_stream_from_queue(ptr {})",
                    evaled[0].repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Queue", "bounded") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_decls();
                let elem_is_ptr = self.queue_elem_is_ptr(whole.ty.as_ref());
                let cap = self.coerce(evaled[0].clone(), LlvmType::I32);
                let out = self.fw.fresh_reg("q.bnd");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_queue_bounded(i32 {}, i32 {elem_is_ptr})",
                    cap.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Queue", "unbounded") if evaled.len() <= 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_decls();
                let elem_is_ptr = self.queue_elem_is_ptr(whole.ty.as_ref());
                let out = self.fw.fresh_reg("q.unb");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_queue_unbounded(i32 {elem_is_ptr})"
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Queue", "offer") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_decls();
                let (bits, _) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let out = self.fw.fresh_reg("q.off");
                self.fw.emit(&format!(
                    "{out} = call i1 @flick_par_queue_offer(ptr {}, i64 {bits})",
                    evaled[1].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Ok(Some(LlvmVal::new(LlvmType::I1, out)))
            }
            ("flick:Queue", "offerAll") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_decls();
                self.rt.require_array(self.mw);
                let arr = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let q = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("q.offa");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_queue_offer_all_array(ptr {}, ptr {})",
                    q.repr, arr.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &q);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Queue", "end") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_decls();
                let out = self.fw.fresh_reg("q.end");
                self.fw.emit(&format!(
                    "{out} = call i1 @flick_par_queue_end(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(LlvmVal::new(LlvmType::I1, out)))
            }
            ("flick:Queue", "shutdown") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_decls();
                let out = self.fw.fresh_reg("q.shut");
                self.fw.emit(&format!(
                    "{out} = call i1 @flick_par_queue_shutdown(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(LlvmVal::new(LlvmType::I1, out)))
            }
            ("flick:rt", "fiberSpawn") if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_decls();
                let task_ret_ty = self.fiber_task_ret_ty(raw_args[2], whole.ty.as_ref());
                let raw_cl_ret = self.fiber_task_cl_ret_ty(raw_args[2], task_ret_ty);
                let res_is_ptr = u32::from(matches!(task_ret_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let tramp = self.emit_task_tramp(raw_cl_ret, task_ret_ty);
                let out = self.fw.fresh_reg("fib.sp");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_fiber_spawn(ptr {}, ptr {}, ptr @{tramp}, ptr {}, i32 {res_is_ptr})",
                    evaled[0].repr, evaled[1].repr, evaled[2].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:rt", "fiberJoin") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_decls();
                let bits = self.fw.fresh_reg("fib.jn");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_par_fiber_join(ptr {})",
                    evaled[0].repr
                ));
                let val = unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    ret_ty,
                    true,
                );
                Ok(Some(val))
            }
            ("flick:Fiber", "flickInterrupt") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_decls();
                self.fw.emit(&format!(
                    "call void @flick_par_fiber_interrupt(ptr {})",
                    evaled[0].repr
                ));
                Ok(Some(LlvmVal::unit()))
            }
            ("flick:Deferred", "make") if evaled.len() <= 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_decls();
                let out = self.fw.fresh_reg("def.mk");
                self.fw
                    .emit(&format!("{out} = call ptr @flick_par_deferred_make()"));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Deferred", "succeed") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_decls();
                let (bits, is_ptr) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let out = self.fw.fresh_reg("def.ok");
                self.fw.emit(&format!(
                    "{out} = call i1 @flick_par_deferred_succeed(ptr {}, i64 {bits}, i32 {is_ptr})",
                    evaled[1].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Ok(Some(LlvmVal::new(LlvmType::I1, out)))
            }
            ("flick:Deferred", "fail") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_decls();
                let (bits, is_ptr) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let out = self.fw.fresh_reg("def.fl");
                self.fw.emit(&format!(
                    "{out} = call i1 @flick_par_deferred_fail(ptr {}, i64 {bits}, i32 {is_ptr})",
                    evaled[1].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Ok(Some(LlvmVal::new(LlvmType::I1, out)))
            }
            ("flick:Deferred", "isDone") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_decls();
                let out = self.fw.fresh_reg("def.dn");
                self.fw.emit(&format!(
                    "{out} = call i1 @flick_par_deferred_is_done(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(LlvmVal::new(LlvmType::I1, out)))
            }
            ("flick:Deferred", "await") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_decls();
                let bits = self.fw.fresh_reg("def.aw");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_par_deferred_await(ptr {})",
                    evaled[0].repr
                ));
                let val = unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    ret_ty,
                    true,
                );
                Ok(Some(val))
            }
            _ => Ok(None),
        }
    }

    fn queue_elem_is_ptr(&mut self, queue_ty: Option<&TypeRef>) -> u32 {
        if let Some(IrType::Named { args, .. }) = queue_ty.map(|t| &**t)
            && let Some(elem) = args.last()
        {
            let lt = self.catalog.resolve_type(self.program, elem);
            return u32::from(matches!(lt, LlvmType::Ptr | LlvmType::Agg(_)));
        }
        0
    }

    fn fiber_task_ret_ty(&mut self, task_expr: &SpecExpr, fiber_ty: Option<&TypeRef>) -> LlvmType {
        if let Some(IrType::Named { args, .. }) = fiber_ty.map(|t| &**t)
            && let Some(res) = args.last()
        {
            return self.catalog.resolve_type(self.program, res);
        }
        match &task_expr.rep {
            ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(self.program, self.catalog, t),
            ValueRep::Boxed => LlvmType::Ptr,
        }
    }

    fn fiber_task_cl_ret_ty(&mut self, task_expr: &SpecExpr, fallback: LlvmType) -> LlvmType {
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
        fallback
    }

    fn emit_task_tramp(&mut self, cl_ret_ty: LlvmType, res_ty: LlvmType) -> String {
        let name = self.fresh_tramp_name("task_tramp", "<fiber:task>");
        let mut fw = super::ir_writer::FuncWriter::new();
        fw.start_block("entry");
        let cl = LlvmVal::new(LlvmType::Ptr, "%cl");
        let entry =
            self.rt
                .emit_load_aggregate_field(&mut fw, self.catalog, &cl, &[LlvmType::Ptr], 0);
        let raw_res = fw.fresh_reg("tk.res");
        fw.emit(&format!(
            "{raw_res} = call {} {}(ptr %cl)",
            cl_ret_ty.ir_name(),
            entry.repr
        ));
        let final_val = if cl_ret_ty == res_ty {
            LlvmVal::new(res_ty, raw_res)
        } else if cl_ret_ty == LlvmType::Ptr {
            super::unboxed::emit_unbox_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut fw,
                &LlvmVal::new(LlvmType::Ptr, raw_res),
                res_ty,
                true,
            )
        } else {
            super::unboxed::emit_box_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut fw,
                &LlvmVal::new(cl_ret_ty, raw_res),
            )
        };
        let (bits, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut fw, &final_val);
        fw.emit_term(&format!("ret i64 {bits}"));
        self.mw.push_function(&format!(
            "define internal i64 @{name}(ptr %cl) {{\n{}}}",
            fw.buf
        ));
        name
    }
}
