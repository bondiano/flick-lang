//! Pure `"flick:Result"` kernel combinators for `flick/native`.

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{IrType, TypeRef};

use super::closure::lower_closure_call;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::types::{LlvmType, llvm_type_of_rep_unboxed};

fn named_arg(ty: Option<&TypeRef>, idx: usize) -> Option<&TypeRef> {
    match ty.map(|t| &**t) {
        Some(IrType::Named { args, .. }) => args.get(idx),
        _ => None,
    }
}

impl FnLower<'_> {
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches all flick:Result pure kernel combinators"
    )]
    pub(super) fn lower_result_foreign(
        &mut self,
        fname: &str,
        evaled: &[LlvmVal],
        raw_args: &[&SpecExpr],
        whole: &SpecExpr,
    ) -> Option<LlvmVal> {
        let ret_ty = whole.ty.as_ref();
        let ret_llvm = llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, ret_ty);
        let ok_tag = self.result_ctor_tag("Ok").unwrap_or(0);
        let err_tag = self.result_ctor_tag("Err").unwrap_or(1);
        let some_tag = self.option_ctor_tag_pub("Some").unwrap_or(1);
        match fname {
            "failVoid" if evaled.is_empty() => {
                Some(self.emit_result_ctor("Err", err_tag, LlvmVal::unit(), ret_ty))
            }
            "void" if evaled.is_empty() => {
                Some(self.emit_result_ctor("Ok", ok_tag, LlvmVal::unit(), ret_ty))
            }
            "succeedNone" if evaled.is_empty() => {
                let opt = self.emit_option_none(named_arg(ret_ty, 1));
                Some(self.emit_result_ctor("Ok", ok_tag, opt, ret_ty))
            }
            "succeedSome" if evaled.len() == 1 => {
                let opt = self.emit_option_some(evaled[0].clone(), named_arg(ret_ty, 1));
                Some(self.emit_result_ctor("Ok", ok_tag, opt, ret_ty))
            }
            "flip" if evaled.len() == 1 => {
                let res_val = &evaled[0];
                let arg_ty = raw_args[0].ty.as_ref();
                let err_llvm = named_arg(arg_ty, 0).map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let ok_llvm = named_arg(arg_ty, 1).map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let is_ok = self.emit_adt_has_tag(res_val, ok_tag);
                Some(self.emit_cond_phi(
                    &is_ok.repr,
                    ret_llvm,
                    "rflip",
                    |this| {
                        let ok_v = this.emit_adt_payload_owned(res_val, ok_tag, ok_llvm);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, res_val);
                        this.emit_result_ctor("Err", err_tag, ok_v, ret_ty)
                    },
                    |this| {
                        let err_v = this.emit_adt_payload_owned(res_val, err_tag, err_llvm);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, res_val);
                        this.emit_result_ctor("Ok", ok_tag, err_v, ret_ty)
                    },
                ))
            }
            "merge" if evaled.len() == 1 => {
                let res_val = &evaled[0];
                let is_ok = self.emit_adt_has_tag(res_val, ok_tag);
                Some(self.emit_cond_phi(
                    &is_ok.repr,
                    ret_llvm,
                    "rmrg",
                    |this| {
                        let ok_v = this.emit_adt_payload_owned(res_val, ok_tag, ret_llvm);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, res_val);
                        ok_v
                    },
                    |this| {
                        let err_v = this.emit_adt_payload_owned(res_val, err_tag, ret_llvm);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, res_val);
                        err_v
                    },
                ))
            }
            "getFailure" if evaled.len() == 1 => {
                let res_val = &evaled[0];
                let err_llvm = named_arg(raw_args[0].ty.as_ref(), 0).map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let is_err = self.emit_adt_has_tag(res_val, err_tag);
                Some(self.emit_cond_phi(
                    &is_err.repr,
                    ret_llvm,
                    "rgf",
                    |this| {
                        let err_v = this.emit_adt_payload_owned(res_val, err_tag, err_llvm);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, res_val);
                        this.emit_option_some(err_v, ret_ty)
                    },
                    |this| {
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, res_val);
                        this.emit_option_none(ret_ty)
                    },
                ))
            }
            "flickOrElse" if evaled.len() == 2 => {
                let (that, res_val) = (&evaled[0], &evaled[1]);
                let err_llvm = named_arg(raw_args[1].ty.as_ref(), 0).map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let ok_llvm = named_arg(raw_args[1].ty.as_ref(), 1).map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let (cb_p, cb_r) = self.resolve_cb_param_ret(raw_args[0], err_llvm, ret_llvm);
                let is_ok = self.emit_adt_has_tag(res_val, ok_tag);
                Some(self.emit_cond_phi(
                    &is_ok.repr,
                    ret_llvm,
                    "rorelse",
                    |this| {
                        let ok_v = this.emit_adt_payload_owned(res_val, ok_tag, ok_llvm);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, res_val);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, that);
                        this.emit_result_ctor("Ok", ok_tag, ok_v, ret_ty)
                    },
                    |this| {
                        let err_v = this.emit_adt_payload_owned(res_val, err_tag, cb_p);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, res_val);
                        let res = lower_closure_call(this, that, &[err_v], cb_r);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, that);
                        res
                    },
                ))
            }
            "flickLiftPredicate" if evaled.len() == 3 => {
                let (pred, or_fail, item) = (&evaled[0], &evaled[1], &evaled[2]);
                let (p_in, p_ret) = self.resolve_cb_param_ret(raw_args[0], item.ty, LlvmType::I1);
                let (e_in, e_ret) = self.resolve_cb_param_ret(raw_args[1], item.ty, LlvmType::Ptr);
                if self.catalog.is_managed(item.ty) {
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, item);
                }
                let p_arg = self.coerce(item.clone(), p_in);
                let keep_raw = lower_closure_call(self, pred, &[p_arg], p_ret);
                let keep = self.coerce(keep_raw, LlvmType::I1);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, pred);
                Some(self.emit_cond_phi(
                    &keep.repr,
                    ret_llvm,
                    "rlift",
                    |this| {
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, or_fail);
                        this.emit_result_ctor("Ok", ok_tag, item.clone(), ret_ty)
                    },
                    |this| {
                        let e_arg = this.coerce(item.clone(), e_in);
                        let err_v = lower_closure_call(this, or_fail, &[e_arg], e_ret);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, or_fail);
                        this.emit_result_ctor("Err", err_tag, err_v, ret_ty)
                    },
                ))
            }
            "flickFilterOrFail" if evaled.len() == 3 => {
                let (pred, or_fail, res_val) = (&evaled[0], &evaled[1], &evaled[2]);
                let ok_llvm = named_arg(raw_args[2].ty.as_ref(), 1).map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let (p_in, p_ret) = self.resolve_cb_param_ret(raw_args[0], ok_llvm, LlvmType::I1);
                let (e_in, e_ret) = self.resolve_cb_param_ret(raw_args[1], ok_llvm, LlvmType::Ptr);
                let is_ok = self.emit_adt_has_tag(res_val, ok_tag);
                Some(self.emit_cond_phi(
                    &is_ok.repr,
                    ret_llvm,
                    "rfof",
                    |this| {
                        let ok_v = this.emit_adt_payload_owned(res_val, ok_tag, ok_llvm);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, res_val);
                        if this.catalog.is_managed(ok_v.ty) {
                            emit_retain_val(this.catalog, this.mw, this.rt, &mut this.fw, &ok_v);
                        }
                        let p_arg = this.coerce(ok_v.clone(), p_in);
                        let keep_raw = lower_closure_call(this, pred, &[p_arg], p_ret);
                        let keep = this.coerce(keep_raw, LlvmType::I1);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, pred);
                        this.emit_cond_phi(
                            &keep.repr,
                            ret_llvm,
                            "rfofk",
                            |t2| {
                                emit_release_val(t2.catalog, t2.mw, t2.rt, &mut t2.fw, or_fail);
                                t2.emit_result_ctor("Ok", ok_tag, ok_v.clone(), ret_ty)
                            },
                            |t2| {
                                let e_arg = t2.coerce(ok_v.clone(), e_in);
                                let err_v = lower_closure_call(t2, or_fail, &[e_arg], e_ret);
                                emit_release_val(t2.catalog, t2.mw, t2.rt, &mut t2.fw, or_fail);
                                t2.emit_result_ctor("Err", err_tag, err_v, ret_ty)
                            },
                        )
                    },
                    |this| {
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, pred);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, or_fail);
                        res_val.clone()
                    },
                ))
            }
            "flickMapBoth" | "flickMatch" if evaled.len() == 2 => {
                let wrap = fname == "flickMapBoth";
                let (cases, res_val) = (&evaled[0], &evaled[1]);
                let err_llvm = named_arg(raw_args[1].ty.as_ref(), 0).map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let ok_llvm = named_arg(raw_args[1].ty.as_ref(), 1).map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let out_e = if wrap {
                    named_arg(ret_ty, 0).map_or(LlvmType::Ptr, |t| {
                        self.catalog.resolve_type(self.program, t)
                    })
                } else {
                    ret_llvm
                };
                let out_a = if wrap {
                    named_arg(ret_ty, 1).map_or(LlvmType::Ptr, |t| {
                        self.catalog.resolve_type(self.program, t)
                    })
                } else {
                    ret_llvm
                };
                let is_ok = self.emit_adt_has_tag(res_val, ok_tag);
                Some(self.emit_cond_phi(
                    &is_ok.repr,
                    ret_llvm,
                    "rmb",
                    |this| {
                        let ok_v = this.emit_adt_payload_owned(res_val, ok_tag, ok_llvm);
                        let fn_ok =
                            this.extract_named_record_field(cases, "onSuccess", 1, LlvmType::Ptr);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, res_val);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, cases);
                        let res = lower_closure_call(this, &fn_ok, &[ok_v], out_a);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, &fn_ok);
                        if wrap {
                            this.emit_result_ctor("Ok", ok_tag, res, ret_ty)
                        } else {
                            res
                        }
                    },
                    |this| {
                        let err_v = this.emit_adt_payload_owned(res_val, err_tag, err_llvm);
                        let fn_err =
                            this.extract_named_record_field(cases, "onFailure", 0, LlvmType::Ptr);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, res_val);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, cases);
                        let res = lower_closure_call(this, &fn_err, &[err_v], out_e);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, &fn_err);
                        if wrap {
                            this.emit_result_ctor("Err", err_tag, res, ret_ty)
                        } else {
                            res
                        }
                    },
                ))
            }
            "transposeOption" if evaled.len() == 1 => {
                let opt = &evaled[0];
                let inner_res_ty = named_arg(raw_args[0].ty.as_ref(), 0);
                let inner_llvm = inner_res_ty.map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let err_llvm = named_arg(inner_res_ty, 0).map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let ok_llvm = named_arg(inner_res_ty, 1).map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let out_opt_ty = named_arg(ret_ty, 1);
                let is_some = self.emit_adt_has_tag(opt, some_tag);
                Some(self.emit_cond_phi(
                    &is_some.repr,
                    ret_llvm,
                    "rtro",
                    |this| {
                        let inner = this.emit_adt_payload_owned(opt, some_tag, inner_llvm);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, opt);
                        let is_ok = this.emit_adt_has_tag(&inner, ok_tag);
                        this.emit_cond_phi(
                            &is_ok.repr,
                            ret_llvm,
                            "rtrok",
                            |t2| {
                                let ok_v = t2.emit_adt_payload_owned(&inner, ok_tag, ok_llvm);
                                emit_release_val(t2.catalog, t2.mw, t2.rt, &mut t2.fw, &inner);
                                let some_v = t2.emit_option_some(ok_v, out_opt_ty);
                                t2.emit_result_ctor("Ok", ok_tag, some_v, ret_ty)
                            },
                            |t2| {
                                let err_v = t2.emit_adt_payload_owned(&inner, err_tag, err_llvm);
                                emit_release_val(t2.catalog, t2.mw, t2.rt, &mut t2.fw, &inner);
                                t2.emit_result_ctor("Err", err_tag, err_v, ret_ty)
                            },
                        )
                    },
                    |this| {
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, opt);
                        let none_v = this.emit_option_none(out_opt_ty);
                        this.emit_result_ctor("Ok", ok_tag, none_v, ret_ty)
                    },
                ))
            }
            "flickTransposeMapOption" if evaled.len() == 2 => {
                let (func, opt) = (&evaled[0], &evaled[1]);
                let in_llvm = named_arg(raw_args[1].ty.as_ref(), 0).map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let (cb_p, cb_r) = self.resolve_cb_param_ret(raw_args[0], in_llvm, LlvmType::Ptr);
                let out_opt_ty = named_arg(ret_ty, 1);
                let err_llvm = named_arg(ret_ty, 0).map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let ok_llvm = named_arg(out_opt_ty, 0).map_or(LlvmType::Ptr, |t| {
                    self.catalog.resolve_type(self.program, t)
                });
                let is_some = self.emit_adt_has_tag(opt, some_tag);
                Some(self.emit_cond_phi(
                    &is_some.repr,
                    ret_llvm,
                    "rtmo",
                    |this| {
                        let val_in = this.emit_adt_payload_owned(opt, some_tag, cb_p);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, opt);
                        let step_res = lower_closure_call(this, func, &[val_in], cb_r);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, func);
                        let is_ok = this.emit_adt_has_tag(&step_res, ok_tag);
                        this.emit_cond_phi(
                            &is_ok.repr,
                            ret_llvm,
                            "rtmok",
                            |t2| {
                                let ok_v = t2.emit_adt_payload_owned(&step_res, ok_tag, ok_llvm);
                                emit_release_val(t2.catalog, t2.mw, t2.rt, &mut t2.fw, &step_res);
                                let some_v = t2.emit_option_some(ok_v, out_opt_ty);
                                t2.emit_result_ctor("Ok", ok_tag, some_v, ret_ty)
                            },
                            |t2| {
                                let err_v = t2.emit_adt_payload_owned(&step_res, err_tag, err_llvm);
                                emit_release_val(t2.catalog, t2.mw, t2.rt, &mut t2.fw, &step_res);
                                t2.emit_result_ctor("Err", err_tag, err_v, ret_ty)
                            },
                        )
                    },
                    |this| {
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, func);
                        emit_release_val(this.catalog, this.mw, this.rt, &mut this.fw, opt);
                        let none_v = this.emit_option_none(out_opt_ty);
                        this.emit_result_ctor("Ok", ok_tag, none_v, ret_ty)
                    },
                ))
            }
            "all" if evaled.len() == 1 => {
                Some(self.lower_result_all(&evaled[0], raw_args[0].ty.as_ref(), ret_ty, ret_llvm))
            }
            _ => None,
        }
    }
}
