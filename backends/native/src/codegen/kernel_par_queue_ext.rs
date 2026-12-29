//! Extended POSIX `Queue.*` kernel foreign lowering for `flick/native`.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::IrType;

use super::CodegenError;
use super::collections::collection_item_type;
use super::expr::FnLower;
use super::kernel_par_tramp::{pack_to_i64, unpack_from_i64};
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::types::{LlvmType, llvm_type_of_rep_unboxed};

impl FnLower<'_> {
    fn require_par_queue_ext_decls(&mut self) {
        self.require_par_queue_decls();
        for (sym, decl) in [
            (
                "flick_par_queue_make",
                "declare noalias ptr @flick_par_queue_make(i32, i32, i32, i32) nounwind",
            ),
            (
                "flick_par_queue_offer_owned",
                "declare i32 @flick_par_queue_offer_owned(ptr, i64)",
            ),
            (
                "flick_par_queue_offer_owned_or_cancel",
                "declare i32 @flick_par_queue_offer_owned_or_cancel(ptr, i64, ptr, ptr)",
            ),
            (
                "flick_par_queue_fail",
                "declare i1 @flick_par_queue_fail(ptr, i64, i32) nounwind",
            ),
            (
                "flick_par_queue_fail_cause",
                "declare i1 @flick_par_queue_fail_cause(ptr, ptr) nounwind",
            ),
            (
                "flick_par_queue_interrupt",
                "declare i1 @flick_par_queue_interrupt(ptr) nounwind",
            ),
            (
                "flick_par_queue_take_opt",
                "declare i32 @flick_par_queue_take_opt(ptr, ptr)",
            ),
            (
                "flick_par_queue_poll",
                "declare i32 @flick_par_queue_poll(ptr, ptr) nounwind",
            ),
            (
                "flick_par_queue_peek",
                "declare i32 @flick_par_queue_peek(ptr, ptr)",
            ),
            (
                "flick_par_queue_clear",
                "declare noalias ptr @flick_par_queue_clear(ptr, i32, i32, ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_par_queue_take_all",
                "declare ptr @flick_par_queue_take_all(ptr, i32, i32, ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_par_queue_collect",
                "declare noalias ptr @flick_par_queue_collect(ptr, i32, i32, ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_par_queue_take_between",
                "declare ptr @flick_par_queue_take_between(ptr, i32, i32, i32, i32, ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_par_queue_flush",
                "declare void @flick_par_queue_flush(ptr) nounwind",
            ),
            (
                "flick_par_queue_await",
                "declare void @flick_par_queue_await(ptr)",
            ),
            (
                "flick_par_queue_size",
                "declare i32 @flick_par_queue_size(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_queue_is_full",
                "declare i1 @flick_par_queue_is_full(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_par_queue_into",
                "declare i1 @flick_par_queue_into(ptr, ptr, ptr, i32)",
            ),
        ] {
            self.mw.declare_extern(sym, decl);
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "dispatches extended Queue POSIX concurrency kernels"
    )]
    pub(super) fn try_lower_par_queue_ext_foreign(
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
            ("flick:Queue", "sliding" | "dropping") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_ext_decls();
                let elem_is_ptr = self.queue_elem_is_ptr(ret_ty);
                let strat = if fname == "dropping" { 1 } else { 2 };
                let cap = self.coerce(evaled[0].clone(), LlvmType::I32);
                let out = self.fw.fresh_reg("q.st");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_par_queue_make(i32 1, i32 {}, i32 {strat}, i32 {elem_is_ptr})",
                    cap.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Queue", "flickMake") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_ext_decls();
                Ok(Some(self.lower_queue_make(&evaled[0], ret_ty)))
            }
            ("flick:Queue", "flickOfferOwned") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_ext_decls();
                let msg = &evaled[0];
                if self.catalog.is_managed(msg.ty) {
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, msg);
                }
                let (bits, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, msg);
                let ok_i = self.fw.fresh_reg("q.oo");
                self.fw.emit(&format!(
                    "{ok_i} = call i32 @flick_par_queue_offer_owned(ptr {}, i64 {bits})",
                    evaled[1].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                let accepted = self.fw.fresh_reg("q.oob");
                self.fw.emit(&format!("{accepted} = icmp ne i32 {ok_i}, 0"));
                Ok(Some(self.emit_cond_phi(
                    &accepted,
                    ret_llvm,
                    "qoo",
                    |this| {
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, msg);
                        this.emit_result_ctor("Ok", 0, LlvmVal::unit(), ret_ty)
                    },
                    |this| {
                        // Queue did not accept `bits`; drop the duplicate retain in `bits` if Ptr/Agg
                        // and return the original owned `msg` in `Err`.
                        if matches!(msg.ty, LlvmType::Ptr | LlvmType::Agg(_)) {
                            let p = this.fw.fresh_reg("qoo.rp");
                            this.fw.emit(&format!("{p} = inttoptr i64 {bits} to ptr"));
                            emit_release_val(
                                this.catalog,
                                this.mw,
                                this.rt,
                                &mut this.fw,
                                &LlvmVal::new(LlvmType::Ptr, p),
                            );
                        }
                        this.emit_result_ctor("Err", 1, msg.clone(), ret_ty)
                    },
                )))
            }
            ("flick:Queue", "flickOfferOwnedOrCancel") if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_ext_decls();
                let (cancel_cl, msg, queue) = (&evaled[0], &evaled[1], &evaled[2]);
                let (cb_p, cb_r) = self.resolve_cb_param_ret(raw_args[0], msg.ty, LlvmType::I32);
                let cancel_tr = self.emit_eff_release_tramp(msg.ty, cb_p, cb_r);
                let (bits, _) = pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, msg);
                let ok_i = self.fw.fresh_reg("q.ooc");
                self.fw.emit(&format!(
                    "{ok_i} = call i32 @flick_par_queue_offer_owned_or_cancel(ptr {}, i64 {bits}, ptr @{cancel_tr}, ptr {})",
                    queue.repr, cancel_cl.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, queue);
                let msg_ty = msg.ty;
                let ok_b = self.fw.fresh_reg("qooc.ok");
                self.fw.emit(&format!("{ok_b} = icmp ne i32 {ok_i}, 0"));
                Ok(Some(self.emit_cond_phi(
                    &ok_b,
                    ret_llvm,
                    "qooc",
                    |this| this.emit_result_ctor("Ok", 0, LlvmVal::unit(), ret_ty),
                    |this| {
                        let recovered = unpack_from_i64(
                            this.catalog,
                            this.mw,
                            this.rt,
                            &mut this.fw,
                            &bits,
                            msg_ty,
                            true,
                        );
                        this.emit_result_ctor("Err", 1, recovered, ret_ty)
                    },
                )))
            }
            ("flick:Queue", "fail") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_ext_decls();
                let (bits, is_ptr) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let out = self.fw.fresh_reg("q.fl");
                self.fw.emit(&format!(
                    "{out} = call i1 @flick_par_queue_fail(ptr {}, i64 {bits}, i32 {is_ptr})",
                    evaled[1].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Ok(Some(LlvmVal::new(LlvmType::I1, out)))
            }
            ("flick:Queue", "flickFailCause") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_ext_decls();
                let out = self.fw.fresh_reg("q.flc");
                self.fw.emit(&format!(
                    "{out} = call i1 @flick_par_queue_fail_cause(ptr {}, ptr {})",
                    evaled[1].repr, evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Ok(Some(LlvmVal::new(LlvmType::I1, out)))
            }
            ("flick:Queue", "interrupt") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_ext_decls();
                let out = self.fw.fresh_reg("q.int");
                self.fw.emit(&format!(
                    "{out} = call i1 @flick_par_queue_interrupt(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(LlvmVal::new(LlvmType::I1, out)))
            }
            ("flick:Queue", "flickTake" | "poll" | "flickPeek") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_ext_decls();
                let sym = match fname {
                    "poll" => "flick_par_queue_poll",
                    "flickPeek" => "flick_par_queue_peek",
                    _ => "flick_par_queue_take_opt",
                };
                let slot = self.fw.fresh_reg("q.val");
                self.fw.emit_alloca(&slot, "i64");
                let ok_i = self.fw.fresh_reg("q.tk");
                self.fw.emit(&format!(
                    "{ok_i} = call i32 @{sym}(ptr {}, ptr {slot})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let ok_b = self.fw.fresh_reg("q.tkb");
                self.fw.emit(&format!("{ok_b} = icmp ne i32 {ok_i}, 0"));
                let elem_ty = self.option_payload_type(ret_ty);
                let opt = self.emit_cond_option(&ok_b, ret_ty, |this| {
                    let bits = this.fw.fresh_reg("q.vb");
                    this.fw.emit(&format!("{bits} = load i64, ptr {slot}"));
                    unpack_from_i64(
                        this.catalog,
                        this.mw,
                        this.rt,
                        &mut this.fw,
                        &bits,
                        elem_ty,
                        true,
                    )
                });
                Ok(Some(self.coerce(opt, ret_llvm)))
            }
            ("flick:Queue", "clear" | "collect") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_ext_decls();
                let (esz, ekind, dp, rp, bp, up) =
                    self.list_elem_c_hooks(collection_item_type(ret_ty));
                let sym = if fname == "clear" {
                    "flick_par_queue_clear"
                } else {
                    "flick_par_queue_collect"
                };
                let out = self.fw.fresh_reg("q.arr");
                self.fw.emit(&format!(
                    "{out} = call ptr @{sym}(ptr {}, i32 {esz}, i32 {ekind}, ptr {dp}, ptr {rp}, ptr {bp}, ptr {up})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:Queue", "flickTakeAll") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_ext_decls();
                let inner_list = ret_ty.and_then(|t| match &**t {
                    IrType::Named { args, .. } => args.first(),
                    _ => None,
                });
                let (esz, ekind, dp, rp, bp, up) =
                    self.list_elem_c_hooks(collection_item_type(inner_list));
                let arr = self.fw.fresh_reg("q.ta");
                self.fw.emit(&format!(
                    "{arr} = call ptr @flick_par_queue_take_all(ptr {}, i32 {esz}, i32 {ekind}, ptr {dp}, ptr {rp}, ptr {bp}, ptr {up})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let ok = self.fw.fresh_reg("q.taok");
                self.fw.emit(&format!("{ok} = icmp ne ptr {arr}, null"));
                let opt = self
                    .emit_cond_option(&ok, ret_ty, |_| LlvmVal::new(LlvmType::Ptr, arr.clone()));
                Ok(Some(self.coerce(opt, ret_llvm)))
            }
            ("flick:Queue", "flickTakeN" | "flickTakeBetween")
                if (fname == "flickTakeN" && evaled.len() == 2)
                    || (fname == "flickTakeBetween" && evaled.len() == 3) =>
            {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_ext_decls();
                let (lo, hi, q) = if fname == "flickTakeN" {
                    let n = self.coerce(evaled[0].clone(), LlvmType::I32);
                    (n.clone(), n, &evaled[1])
                } else {
                    (
                        self.coerce(evaled[0].clone(), LlvmType::I32),
                        self.coerce(evaled[1].clone(), LlvmType::I32),
                        &evaled[2],
                    )
                };
                let inner_list = ret_ty.and_then(|t| match &**t {
                    IrType::Named { args, .. } => args.first(),
                    _ => None,
                });
                let (esz, ekind, dp, rp, bp, up) =
                    self.list_elem_c_hooks(collection_item_type(inner_list));
                let arr = self.fw.fresh_reg("q.tb");
                self.fw.emit(&format!(
                    "{arr} = call ptr @flick_par_queue_take_between(ptr {}, i32 {}, i32 {}, i32 {esz}, i32 {ekind}, ptr {dp}, ptr {rp}, ptr {bp}, ptr {up})",
                    q.repr, lo.repr, hi.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, q);
                let ok = self.fw.fresh_reg("q.tbok");
                self.fw.emit(&format!("{ok} = icmp ne ptr {arr}, null"));
                let opt = self
                    .emit_cond_option(&ok, ret_ty, |_| LlvmVal::new(LlvmType::Ptr, arr.clone()));
                Ok(Some(self.coerce(opt, ret_llvm)))
            }
            ("flick:Queue", "flush" | "await") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_ext_decls();
                let sym = if fname == "flush" {
                    "flick_par_queue_flush"
                } else {
                    "flick_par_queue_await"
                };
                self.fw
                    .emit(&format!("call void @{sym}(ptr {})", evaled[0].repr));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(LlvmVal::unit()))
            }
            ("flick:Queue", "size") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_ext_decls();
                let out = self.fw.fresh_reg("q.sz");
                self.fw.emit(&format!(
                    "{out} = call i32 @flick_par_queue_size(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(LlvmVal::new(LlvmType::I32, out)))
            }
            ("flick:Queue", "isFull") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_ext_decls();
                let out = self.fw.fresh_reg("q.fl");
                self.fw.emit(&format!(
                    "{out} = call i1 @flick_par_queue_is_full(ptr {})",
                    evaled[0].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(LlvmVal::new(LlvmType::I1, out)))
            }
            ("flick:Queue", "into") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_par_queue_ext_decls();
                let val_ty = self.resolve_eff_value_ty(raw_args[1], LlvmType::Ptr);
                let tr = self.emit_eff_thunk_tramp(val_ty);
                let is_ptr = u32::from(matches!(val_ty, LlvmType::Ptr | LlvmType::Agg(_)));
                let out = self.fw.fresh_reg("q.in");
                self.fw.emit(&format!(
                    "{out} = call i1 @flick_par_queue_into(ptr {}, ptr @{tr}, ptr {}, i32 {is_ptr})",
                    evaled[0].repr, evaled[1].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                Ok(Some(LlvmVal::new(LlvmType::I1, out)))
            }
            _ => self.try_lower_fiber_or_par_ops_foreign(fmod, fname, evaled, raw_args, whole),
        }
    }
}
