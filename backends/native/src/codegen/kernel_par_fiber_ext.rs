//! Extended POSIX `Fiber.*`, `parallel_*`, `race_*`, and `Effect.Collections.all`
//! kernel foreign lowering for `flick/native`.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef};

use super::CodegenError;
use super::collections::{collection_elem_layout, collection_item_type, emit_array_element_store};
use super::collections_agg::emit_array_new_layout;
use super::expr::FnLower;
use super::kernel_par_tramp::unpack_from_i64;
use super::kernel_seq_tramp::{
    ensure_agg_elem_box, ensure_agg_elem_helpers, ensure_agg_elem_unbox_write,
};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::TAG_LIST;
use super::types::{LlvmType, llvm_type_of_rep_unboxed};

impl FnLower<'_> {
    pub(super) fn list_elem_c_hooks(
        &mut self,
        elem_ir: Option<&TypeRef>,
    ) -> (u32, u32, String, String, String, String) {
        let (ety, esz, ekind) = collection_elem_layout(
            self.program,
            self.catalog,
            elem_ir,
            self.rt.profile.pointer_bits,
        );
        let (drop_p, ret_p) = if ekind == 2
            && let LlvmType::Agg(aid) = ety
        {
            let (d, r) = ensure_agg_elem_helpers(self.catalog, self.mw, self.rt, aid);
            (format!("@{d}"), format!("@{r}"))
        } else {
            ("null".into(), "null".into())
        };
        let (box_p, unbox_p) = if let LlvmType::Agg(aid) = ety {
            let b = ensure_agg_elem_box(self.catalog, self.mw, self.rt, aid);
            let u = ensure_agg_elem_unbox_write(self.catalog, self.mw, self.rt, aid);
            (format!("@{b}"), format!("@{u}"))
        } else {
            ("null".into(), "null".into())
        };
        (esz, ekind, drop_p, ret_p, box_p, unbox_p)
    }

    pub(super) fn lower_queue_make(&mut self, opts: &LlvmVal, ret_ty: Option<&TypeRef>) -> LlvmVal {
        let elem_is_ptr = self.queue_elem_is_ptr(ret_ty);
        let some_tag = self.option_ctor_tag_pub("Some").unwrap_or(1);
        let cap_opt = self.extract_named_record_field(opts, "capacity", 0, LlvmType::Ptr);
        let st_opt = self.extract_named_record_field(opts, "strategy", 1, LlvmType::Ptr);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, opts);
        let has_cap_b = self.emit_adt_has_tag(&cap_opt, some_tag);
        let has_cap = self.fw.fresh_reg("qm.hc");
        self.fw
            .emit(&format!("{has_cap} = zext i1 {} to i32", has_cap_b.repr));
        let cap_v = self.emit_cond_phi(
            &has_cap_b.repr,
            LlvmType::I32,
            "qmc",
            |this| this.emit_adt_payload_owned(&cap_opt, some_tag, LlvmType::I32),
            |_| LlvmVal::new(LlvmType::I32, "0"),
        );
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &cap_opt);
        let has_st_b = self.emit_adt_has_tag(&st_opt, some_tag);
        let strat_v = self.emit_cond_phi(
            &has_st_b.repr,
            LlvmType::I32,
            "qms",
            |this| this.emit_adt_payload_owned(&st_opt, some_tag, LlvmType::I32),
            |_| LlvmVal::new(LlvmType::I32, "0"),
        );
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &st_opt);
        let out = self.fw.fresh_reg("q.mk");
        self.fw.emit(&format!(
            "{out} = call ptr @flick_par_queue_make(i32 {has_cap}, i32 {}, i32 {}, i32 {elem_is_ptr})",
            cap_v.repr, strat_v.repr
        ));
        LlvmVal::new(LlvmType::Ptr, out)
    }

    fn require_fiber_par_ops_decls(&mut self) {
        self.require_par_queue_decls();
        for (sym, decl) in [
            (
                "flick_par_fiber_await",
                "declare noalias ptr @flick_par_fiber_await(ptr)",
            ),
            (
                "flick_par_fiber_await_all",
                "declare noalias ptr @flick_par_fiber_await_all(ptr)",
            ),
            (
                "flick_par_fiber_join_all",
                "declare noalias ptr @flick_par_fiber_join_all(ptr, i32, i32, ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_par_fiber_interrupt_as",
                "declare void @flick_par_fiber_interrupt_as(ptr, i32, double) nounwind",
            ),
            (
                "flick_par_fiber_interrupt_all",
                "declare void @flick_par_fiber_interrupt_all(ptr, i32, double) nounwind",
            ),
            (
                "flick_effect_parallel_all",
                "declare noalias ptr @flick_effect_parallel_all(i32, ptr, ptr, i32, i32, i32, ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_effect_parallel_exits",
                "declare noalias ptr @flick_effect_parallel_exits(ptr, ptr, i32)",
            ),
            (
                "flick_effect_parallel_results_exits",
                "declare noalias ptr @flick_effect_parallel_results_exits(ptr, ptr, i32)",
            ),
            (
                "flick_effect_race",
                "declare i64 @flick_effect_race(ptr, ptr, ptr, ptr, i32, i32)",
            ),
        ] {
            self.mw.declare_extern(sym, decl);
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "maps parallel task exits into typed List (Result e a) array"
    )]
    fn lower_parallel_results(&mut self, tasks: &LlvmVal, whole: &SpecExpr) -> LlvmVal {
        let out_ir = whole.ty.as_ref();
        let res_ir = collection_item_type(out_ir);
        let err_llvm = res_ir
            .and_then(|t| match &**t {
                IrType::Named { args, .. } => args.first(),
                _ => None,
            })
            .map_or(LlvmType::Ptr, |t| {
                self.catalog.resolve_type(self.program, t)
            });
        let ok_llvm = res_ir
            .and_then(|t| match &**t {
                IrType::Named { args, .. } => args.get(1),
                _ => None,
            })
            .map_or(LlvmType::Ptr, |t| {
                self.catalog.resolve_type(self.program, t)
            });
        let out_is_ptr = u32::from(matches!(ok_llvm, LlvmType::Ptr | LlvmType::Agg(_)));
        let tr = self.emit_eff_thunk_tramp(ok_llvm);
        let exits = self.fw.fresh_reg("pres.ex");
        self.fw.emit(&format!(
            "{exits} = call ptr @flick_effect_parallel_results_exits(ptr {}, ptr @{tr}, i32 {out_is_ptr})",
            tasks.repr
        ));
        let exits_v = LlvmVal::new(LlvmType::Ptr, exits);
        let (elem_ty, elem_sz, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            res_ir,
            self.rt.profile.pointer_bits,
        );
        let len = self.fw.fresh_reg("pres.len");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            exits_v.repr
        ));
        let dst_reg = emit_array_new_layout(
            self.catalog,
            self.mw,
            self.rt,
            &mut self.fw,
            &len,
            &len,
            elem_ty,
            elem_sz,
            elem_kind,
            TAG_LIST,
            "pres.dst",
        );
        let dst = LlvmVal::new(LlvmType::Ptr, dst_reg);
        let idx_slot = self.fw.fresh_reg("pres.i");
        self.fw.emit_alloca(&idx_slot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));
        let lbl_head = self.fw.fresh_label("pres.hd");
        let lbl_body = self.fw.fresh_label("pres.bd");
        let lbl_done = self.fw.fresh_label("pres.dn");
        self.fw.emit_term(&format!("br label %{lbl_head}"));

        self.fw.start_block(&lbl_head);
        let iv = self.fw.fresh_reg("pres.iv");
        let cmp = self.fw.fresh_reg("pres.cmp");
        self.fw.emit(&format!("{iv} = load i32, ptr {idx_slot}"));
        self.fw.emit(&format!("{cmp} = icmp slt i32 {iv}, {len}"));
        self.fw.emit_term(&format!(
            "br i1 {cmp}, label %{lbl_body}, label %{lbl_done}"
        ));

        self.fw.start_block(&lbl_body);
        let ex_p = self.fw.fresh_reg("pres.exp");
        self.fw.emit(&format!(
            "{ex_p} = call ptr @flick_array_load_ptr_retained(ptr {}, i32 {iv})",
            exits_v.repr
        ));
        let ex_v = LlvmVal::new(LlvmType::Ptr, ex_p);
        let is_ok = self.fw.fresh_reg("pres.isok");
        self.fw.emit(&format!(
            "{is_ok} = call i1 @flick_par_exit_is_success(ptr {})",
            ex_v.repr
        ));
        let res_elem = self.emit_cond_phi(
            &is_ok,
            elem_ty,
            "presm",
            |this| {
                let bits = this.fw.fresh_reg("pres.vb");
                this.fw.emit(&format!(
                    "{bits} = call i64 @flick_par_exit_value_retained(ptr {})",
                    ex_v.repr
                ));
                let val = unpack_from_i64(
                    this.catalog,
                    this.mw,
                    this.rt,
                    &mut this.fw,
                    &bits,
                    ok_llvm,
                    true,
                );
                this.emit_result_ctor("Ok", 0, val, res_ir)
            },
            |this| {
                let bits = this.fw.fresh_reg("pres.eb");
                this.fw.emit(&format!(
                    "{bits} = call i64 @flick_par_exit_value_retained(ptr {})",
                    ex_v.repr
                ));
                let err = unpack_from_i64(
                    this.catalog,
                    this.mw,
                    this.rt,
                    &mut this.fw,
                    &bits,
                    err_llvm,
                    true,
                );
                this.emit_result_ctor("Err", 1, err, res_ir)
            },
        );
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &ex_v);
        emit_array_element_store(
            self,
            &dst,
            &LlvmVal::new(LlvmType::I32, iv.clone()),
            res_elem,
            elem_ty,
            elem_sz,
            elem_kind,
        );
        let nx = self.fw.fresh_reg("pres.nx");
        self.fw.emit(&format!("{nx} = add i32 {iv}, 1"));
        self.fw.emit(&format!("store i32 {nx}, ptr {idx_slot}"));
        self.fw.emit_term(&format!("br label %{lbl_head}"));

        self.fw.start_block(&lbl_done);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &exits_v);
        dst
    }

    #[expect(
        clippy::too_many_lines,
        reason = "dispatches extended Fiber, parallel_*, race_*, and Effect.Collections.all kernels"
    )]
    pub(super) fn try_lower_fiber_or_par_ops_foreign(
        &mut self,
        fmod: &str,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let ret_ty = whole.ty.as_ref();
        let ret_llvm = llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, ret_ty);
        match (fmod, fname) {
            ("flick:Fiber", "flickAwait" | "flickAwaitAll") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_fiber_par_ops_decls();
                let sym = if fname == "flickAwait" {
                    "flick_par_fiber_await"
                } else {
                    "flick_par_fiber_await_all"
                };
                let out = self.fw.fresh_reg("fib.aw");
                self.fw
                    .emit(&format!("{out} = call ptr @{sym}(ptr {})", evaled[0].repr));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Fiber", "flickJoinAll") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_fiber_par_ops_decls();
                let (esz, ekind, dp, rp, bp, up) =
                    self.list_elem_c_hooks(collection_item_type(ret_ty));
                let out = self.fw.fresh_reg("fib.jna");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_fiber_join_all(ptr {}, i32 {esz}, i32 {ekind}, ptr {dp}, ptr {rp}, ptr {bp}, ptr {up})",
                    evaled[0].repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Fiber", "flickInterruptAs") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_fiber_par_ops_decls();
                let some_tag = self.option_ctor_tag_pub("Some").unwrap_or(1);
                let has_b = self.emit_adt_has_tag(&evaled[0], some_tag);
                let has_i = self.fw.fresh_reg("fia.hi");
                self.fw
                    .emit(&format!("{has_i} = zext i1 {} to i32", has_b.repr));
                let fid = self.emit_cond_phi(
                    &has_b.repr,
                    LlvmType::F64,
                    "fia",
                    |this| this.emit_adt_payload_owned(&evaled[0], some_tag, LlvmType::F64),
                    |_| LlvmVal::new(LlvmType::F64, "0.0"),
                );
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                self.fw.emit(&format!(
                    "call void @flick_par_fiber_interrupt_as(ptr {}, i32 {has_i}, double {})",
                    evaled[1].repr, fid.repr
                ));
                Ok(Some(LlvmVal::unit()))
            }
            ("flick:Fiber", "flickInterruptAll") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_fiber_par_ops_decls();
                self.fw.emit(&format!(
                    "call void @flick_par_fiber_interrupt_all(ptr {}, i32 0, double 0.0)",
                    evaled[0].repr
                ));
                Ok(Some(LlvmVal::unit()))
            }
            ("flick:Fiber", "flickInterruptAllAs") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_fiber_par_ops_decls();
                let fid = self.coerce(evaled[0].clone(), LlvmType::F64);
                self.fw.emit(&format!(
                    "call void @flick_par_fiber_interrupt_all(ptr {}, i32 1, double {})",
                    evaled[1].repr, fid.repr
                ));
                Ok(Some(LlvmVal::unit()))
            }
            ("flick:rt", "parallelAll") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_fiber_par_ops_decls();
                let elem_ir = collection_item_type(ret_ty);
                let elem_llvm = elem_ir.map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let out_is_ptr = u32::from(matches!(elem_llvm, LlvmType::Ptr | LlvmType::Agg(_)));
                let tr = self.emit_eff_thunk_tramp(elem_llvm);
                let (esz, ekind, dp, rp, bp, up) = self.list_elem_c_hooks(elem_ir);
                let lim = self.coerce(evaled[0].clone(), LlvmType::I32);
                let out = self.fw.fresh_reg("par.all");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_effect_parallel_all(i32 {}, ptr {}, ptr @{tr}, i32 {out_is_ptr}, i32 {esz}, i32 {ekind}, ptr {dp}, ptr {rp}, ptr {bp}, ptr {up})",
                    lim.repr, evaled[1].repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Effect", "flickAll") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_fiber_par_ops_decls();
                let elem_ir = collection_item_type(ret_ty);
                let elem_llvm = elem_ir.map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let out_is_ptr = u32::from(matches!(elem_llvm, LlvmType::Ptr | LlvmType::Agg(_)));
                let tr = self.emit_eff_thunk_tramp(elem_llvm);
                let (esz, ekind, dp, rp, bp, up) = self.list_elem_c_hooks(elem_ir);
                let seq_tag = self
                    .registry
                    .lookup("Effect.Core", "Sequential")
                    .map_or(0, |c| c.tag);
                let bnd_tag = self
                    .registry
                    .lookup("Effect.Core", "Bounded")
                    .map_or(1, |c| c.tag);
                let is_seq = self.emit_adt_has_tag(&evaled[0], seq_tag);
                let is_bnd = self.emit_adt_has_tag(&evaled[0], bnd_tag);
                let lim = self.emit_cond_phi(
                    &is_seq.repr,
                    LlvmType::I32,
                    "eall.lim",
                    |_| LlvmVal::new(LlvmType::I32, "1"),
                    |this| {
                        this.emit_cond_phi(
                            &is_bnd.repr,
                            LlvmType::I32,
                            "eall.bnd",
                            |t2| t2.emit_adt_payload_owned(&evaled[0], bnd_tag, LlvmType::I32),
                            |_| LlvmVal::new(LlvmType::I32, "2147483647"),
                        )
                    },
                );
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let out = self.fw.fresh_reg("eff.all");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_effect_parallel_all(i32 {}, ptr {}, ptr @{tr}, i32 {out_is_ptr}, i32 {esz}, i32 {ekind}, ptr {dp}, ptr {rp}, ptr {bp}, ptr {up})",
                    lim.repr, evaled[1].repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:rt", "parallelExits") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_fiber_par_ops_decls();
                let tr = self.emit_eff_thunk_tramp(LlvmType::Ptr);
                let out = self.fw.fresh_reg("par.ex");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_effect_parallel_exits(ptr {}, ptr @{tr}, i32 1)",
                    evaled[0].repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:rt", "parallelResults") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_fiber_par_ops_decls();
                self.require_effect_decls();
                Ok(Some(self.lower_parallel_results(&evaled[0], whole)))
            }
            ("flick:rt", "raceFirst" | "raceSuccess") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_fiber_par_ops_decls();
                let tr = self.emit_eff_thunk_tramp(ret_llvm);
                let out_is_ptr = u32::from(matches!(ret_llvm, LlvmType::Ptr | LlvmType::Agg(_)));
                let need_ok = i32::from(fname == "raceSuccess");
                let bits = self.fw.fresh_reg("race.b");
                self.fw.emit(&format!(
                    "{bits} = call i64 @flick_effect_race(ptr @{tr}, ptr {}, ptr @{tr}, ptr {}, i32 {out_is_ptr}, i32 {need_ok})",
                    evaled[0].repr, evaled[1].repr
                ));
                Ok(Some(unpack_from_i64(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &bits,
                    ret_llvm,
                    true,
                )))
            }
            _ => self.try_lower_schedule_foreign(fmod, fname, evaled, raw_args, whole),
        }
    }
}
