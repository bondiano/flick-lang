//! Native POSIX `Http.Router`, `Http.Server`, `Layer`, and `App.fail` kernel
//! foreign lowering for `flick/native`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, ValueRep};
use flick_ir::TypeRef;

use super::CodegenError;
use super::closure::lower_closure_call;
use super::collections::{collection_elem_layout, collection_item_type, emit_array_element_store};
use super::expr::FnLower;
use super::expr_foreign_call::unwrap_kernel_arg;
use super::kernel_par_tramp::pack_to_i64;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::runtime_calls::{TAG_ADT, TAG_LIST};
use super::types::{LlvmType, llvm_type_of_rep_unboxed};
use super::unboxed::{emit_box_value, emit_construct_unboxed};

impl FnLower<'_> {
    pub(super) fn require_http_decls(&mut self) {
        self.rt.usage.mark_http();
        self.rt.require_par_stream(self.mw);
        self.rt.require_json(self.mw);
        for (sym, decl) in [
            (
                "flick_http_route_new",
                "declare noalias ptr @flick_http_route_new(i32, ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_http_router_new",
                "declare noalias ptr @flick_http_router_new(ptr) nounwind",
            ),
            (
                "flick_http_route_param_utf16",
                "declare ptr @flick_http_route_param_utf16(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_http_route_params_count",
                "declare i32 @flick_http_route_params_count() nounwind",
            ),
            (
                "flick_http_route_param_key_at",
                "declare noalias ptr @flick_http_route_param_key_at(i32) nounwind",
            ),
            (
                "flick_http_route_param_val_at",
                "declare noalias ptr @flick_http_route_param_val_at(i32) nounwind",
            ),
            (
                "flick_http_serve",
                "declare ptr @flick_http_serve(ptr, double, ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_http_server_host",
                "declare ptr @flick_http_server_host(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_http_server_port",
                "declare double @flick_http_server_port(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_http_response_from_jbuf",
                "declare noalias ptr @flick_http_response_from_jbuf(ptr, i32, ptr) nounwind",
            ),
            (
                "flick_http_response_text",
                "declare noalias ptr @flick_http_response_text(ptr, i32, ptr) nounwind",
            ),
            (
                "flick_http_response_empty",
                "declare noalias ptr @flick_http_response_empty(i32) nounwind",
            ),
            (
                "flick_http_response_json_doc",
                "declare noalias ptr @flick_http_response_json_doc(ptr, i32, ptr) nounwind",
            ),
            (
                "flick_http_response_status",
                "declare i32 @flick_http_response_status(ptr nocapture readonly) nounwind",
            ),
        ] {
            self.mw.declare_extern(sym, decl);
        }
    }

    /// Zero-overhead inline lowering for `provide layer { body }` (`Layer.run`).
    pub(super) fn try_lower_http_borrowed(
        &mut self,
        fmod: &str,
        fname: &str,
        args: &[&SpecExpr],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if fmod != "flick:rt" || fname != "layerRun" || args.len() != 2 {
            return Ok(None);
        }
        let SpecExprKind::Lambda { params, body } = &unwrap_kernel_arg(args[1]).kind else {
            return Ok(None);
        };
        if params.len() != 1 {
            return Ok(None);
        }
        let mut layer_live = live_after.clone();
        collect_used_locals(body, &self.direct_closures, &mut layer_live);
        let layer_v = self.lower_expr_live(args[0], &layer_live)?;
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &layer_v);
        let saved_locals = self.locals.clone();
        let unit_arg = if matches!(params[0].rep, ValueRep::Boxed) {
            emit_box_value(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &LlvmVal::unit(),
            )
        } else {
            LlvmVal::unit()
        };
        let mut body_live = live_after.clone();
        collect_used_locals(body, &self.direct_closures, &mut body_live);
        self.bind_irrefutable_pat(&params[0].pat, unit_arg, None, &body_live, whole.span)?;
        let out = self.lower_expr_live(body, live_after)?;
        self.locals = saved_locals;
        let ret_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        Ok(Some(self.coerce(out, ret_ty)))
    }

    /// Zero-list-allocation fast path for `Http.Router.param name`.
    pub(super) fn lower_http_route_param_direct(
        &mut self,
        name_expr: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        self.require_http_decls();
        let (name_val, rel_name) = self.borrow_expr(name_expr, live_after)?;
        let raw = self.fw.fresh_reg("hrp.s");
        self.fw.emit(&format!(
            "{raw} = call ptr @flick_http_route_param_utf16(ptr {})",
            name_val.repr
        ));
        if rel_name {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &name_val);
        }
        let found = self.fw.fresh_reg("hrp.ok");
        self.fw.emit(&format!("{found} = icmp ne ptr {raw}, null"));
        let ret_ty = whole.ty.as_ref();
        let out_ty =
            llvm_type_of_rep_unboxed(self.program, self.catalog, &whole.rep, whole.ty.as_ref());
        let res_slot = self.fw.fresh_reg("hrp.res");
        self.fw.emit_alloca(&res_slot, &out_ty.ir_name());
        let l_some = self.fw.fresh_label("hrp.some");
        let l_none = self.fw.fresh_label("hrp.none");
        let l_end = self.fw.fresh_label("hrp.end");
        self.fw
            .emit_term(&format!("br i1 {found}, label %{l_some}, label %{l_none}"));
        self.fw.start_block(&l_some);
        let sv = self.emit_option_some(LlvmVal::new(LlvmType::Ptr, raw), ret_ty);
        let sc = self.coerce(sv, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {res_slot}",
            out_ty.ir_name(),
            sc.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_none);
        let nv = self.emit_option_none(ret_ty);
        let nc = self.coerce(nv, out_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {res_slot}",
            out_ty.ir_name(),
            nc.repr
        ));
        self.fw.emit_term(&format!("br label %{l_end}"));
        self.fw.start_block(&l_end);
        let fv = self.fw.fresh_reg("hrp.v");
        self.fw
            .emit(&format!("{fv} = load {}, ptr {res_slot}", out_ty.ir_name()));
        Ok(LlvmVal::new(out_ty, fv))
    }

    /// Lowers `Http.Router.RouteContext.params ()` to `List (String, String)`.
    pub(super) fn emit_http_route_params_list(&mut self, ret_ty: Option<&TypeRef>) -> LlvmVal {
        self.require_http_decls();
        let elem_ref = collection_item_type(ret_ty);
        let (elem_ty, elem_size, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            elem_ref,
            self.rt.profile.pointer_bits,
        );
        let count = self.fw.fresh_reg("hrps.n");
        self.fw.emit(&format!(
            "{count} = call i32 @flick_http_route_params_count()"
        ));
        let arr = self.emit_array_new_for_layout(
            &count, &count, elem_ty, elem_size, elem_kind, TAG_LIST, "hrps.a",
        );
        let arr_val = LlvmVal::new(LlvmType::Ptr, arr);
        let idx_slot = self.fw.fresh_reg("hrps.ip");
        self.fw.emit_alloca(&idx_slot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));
        let l_c = self.fw.fresh_label("hrps.c");
        let l_b = self.fw.fresh_label("hrps.b");
        let l_d = self.fw.fresh_label("hrps.d");
        self.fw.emit_term(&format!("br label %{l_c}"));
        self.fw.start_block(&l_c);
        let i = self.fw.fresh_reg("hrps.i");
        let lt = self.fw.fresh_reg("hrps.lt");
        self.fw.emit(&format!("{i} = load i32, ptr {idx_slot}"));
        self.fw.emit(&format!("{lt} = icmp slt i32 {i}, {count}"));
        self.fw
            .emit_term(&format!("br i1 {lt}, label %{l_b}, label %{l_d}"));
        self.fw.start_block(&l_b);
        let k = self.fw.fresh_reg("hrps.k");
        let v = self.fw.fresh_reg("hrps.v");
        self.fw.emit(&format!(
            "{k} = call ptr @flick_http_route_param_key_at(i32 {i})"
        ));
        self.fw.emit(&format!(
            "{v} = call ptr @flick_http_route_param_val_at(i32 {i})"
        ));
        let pair_vals = [
            LlvmVal::new(LlvmType::Ptr, k),
            LlvmVal::new(LlvmType::Ptr, v),
        ];
        let item = match elem_ty {
            LlvmType::Agg(id) => {
                emit_construct_unboxed(self.catalog, &mut self.fw, id, 0, &pair_vals)
            }
            _ => self.rt.emit_heap_aggregate(
                self.mw,
                &mut self.fw,
                self.catalog,
                TAG_ADT,
                0,
                &pair_vals,
            ),
        };
        emit_array_element_store(
            self,
            &arr_val,
            &LlvmVal::new(LlvmType::I32, i.clone()),
            item,
            elem_ty,
            elem_size,
            elem_kind,
        );
        let ni = self.fw.fresh_reg("hrps.ni");
        self.fw.emit(&format!("{ni} = add i32 {i}, 1"));
        self.fw.emit(&format!("store i32 {ni}, ptr {idx_slot}"));
        self.fw.emit_term(&format!("br label %{l_c}"));
        self.fw.start_block(&l_d);
        arr_val
    }

    #[expect(
        clippy::too_many_lines,
        reason = "dispatches Layer, App.fail, HttpRouter, and HttpServer kernel foreigns"
    )]
    pub(super) fn try_lower_http_foreign(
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
            ("flick:rt", "layerSucceed" | "layerMerge" | "layerOverride")
            | ("flick:Layer", "empty")
            | ("flick:http/Etag", "flickLayer" | "flickLayerWeak")
            | ("flick:http/HttpPlatform", "flickNode") => {
                for v in evaled {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, v);
                }
                Ok(Some(LlvmVal::new(LlvmType::Ptr, "null")))
            }
            ("flick:rt", "layerRun") if evaled.len() == 2 => {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let out = lower_closure_call(self, &evaled[1], &[LlvmVal::unit()], ret_ty);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Ok(Some(out))
            }
            ("flick:rt", "appFail") if evaled.len() == 1 => {
                let msg = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let none_det = self.emit_option_none(None);
                let payload = self.rt.emit_heap_aggregate(
                    self.mw,
                    &mut self.fw,
                    self.catalog,
                    TAG_ADT,
                    0,
                    &[none_det, msg],
                );
                let tag = self
                    .registry
                    .lookup("Prelude", "AppError")
                    .map_or(0x10001, |c| c.tag);
                let err_obj = self.rt.emit_heap_aggregate(
                    self.mw,
                    &mut self.fw,
                    self.catalog,
                    TAG_ADT,
                    tag,
                    &[payload],
                );
                let (ebits, eptr) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &err_obj);
                if self.rt.profile.supports_posix_host {
                    self.rt.require_par_stream(self.mw);
                    self.fw.emit(&format!(
                        "call void @flick_err_throw(i64 {ebits}, i32 {eptr})"
                    ));
                    self.fw.emit_term("unreachable");
                } else {
                    self.emit_wasm_err_raise(&ebits, &eptr.to_string());
                }
                Ok(Some(LlvmVal::new(ret_ty, ret_ty.zero_lit())))
            }
            ("flick:http/HttpRouter", "flickRoute") if evaled.len() == 3 => {
                self.ensure_posix_par(whole.span)?;
                self.require_http_decls();
                let method_tag = self.extract_opt_i32(&evaled[0], -1);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let pat = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let hcl = self.coerce(evaled[2].clone(), LlvmType::Ptr);
                let tramp = self.emit_http_handler_tramp();
                let out = self.fw.fresh_reg("hrt.rt");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_http_route_new(i32 {}, ptr {}, ptr @{tramp}, ptr {})",
                    method_tag.repr, pat.repr, hcl.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:http/HttpRouter", "flickRouter") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_http_decls();
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let routes = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let out = self.fw.fresh_reg("hrt.rtr");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_http_router_new(ptr {})",
                    routes.repr
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("flick:http/HttpServer", "flickServe") if evaled.len() == 2 => {
                self.ensure_posix_par(whole.span)?;
                self.require_http_decls();
                let host = self.extract_http_record_field(
                    &evaled[0],
                    raw_args[0].ty.as_ref(),
                    "host",
                    1,
                    LlvmType::Ptr,
                );
                let port = self.extract_http_record_field(
                    &evaled[0],
                    raw_args[0].ty.as_ref(),
                    "port",
                    2,
                    LlvmType::F64,
                );
                emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &host);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let hcl = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                let tramp = self.emit_http_handler_tramp();
                let scope = self.fw.fresh_reg("hsrv.sc");
                self.fw
                    .emit(&format!("{scope} = call ptr @flick_par_scope_current()"));
                let srv = self.fw.fresh_reg("hsrv.s");
                self.fw.emit(&format!(
                    "{srv} = call ptr @flick_http_serve(ptr {}, double {}, ptr @{tramp}, ptr {}, ptr {scope})",
                    host.repr, port.repr, hcl.repr
                ));
                let ok = self.fw.fresh_reg("hsrv.ok");
                let l_ok = self.fw.fresh_label("hsrv.ok");
                let l_err = self.fw.fresh_label("hsrv.err");
                self.fw.emit(&format!("{ok} = icmp ne ptr {srv}, null"));
                self.fw
                    .emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_err}"));
                self.fw.start_block(&l_err);
                let msg = self
                    .rt
                    .emit_utf16_literal(self.mw, &mut self.fw, "cannot listen");
                let se_tag = self
                    .registry
                    .lookup("Http.ServerError", "ServeError")
                    .map_or(0x10002, |c| c.tag);
                let err_obj = self.rt.emit_heap_aggregate(
                    self.mw,
                    &mut self.fw,
                    self.catalog,
                    TAG_ADT,
                    se_tag,
                    &[msg],
                );
                let (ebits, eptr) =
                    pack_to_i64(self.catalog, self.mw, self.rt, &mut self.fw, &err_obj);
                self.fw.emit(&format!(
                    "call void @flick_err_throw(i64 {ebits}, i32 {eptr})"
                ));
                self.fw.emit_term("unreachable");
                self.fw.start_block(&l_ok);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, srv)))
            }
            ("flick:http/HttpServer", "flickAddress") if evaled.len() == 1 => {
                self.ensure_posix_par(whole.span)?;
                self.require_http_decls();
                let srv = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                let host = self.fw.fresh_reg("haddr.h");
                let port = self.fw.fresh_reg("haddr.p");
                self.fw.emit(&format!(
                    "{host} = call ptr @flick_http_server_host(ptr {})",
                    srv.repr
                ));
                self.fw.emit(&format!(
                    "{port} = call double @flick_http_server_port(ptr {})",
                    srv.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &srv);
                let tcp_tag = self
                    .registry
                    .lookup("Http.Server", "TcpAddress")
                    .map_or(0, |c| c.tag);
                let fields = [
                    LlvmVal::new(LlvmType::Ptr, host),
                    LlvmVal::new(LlvmType::F64, port),
                ];
                let out = match ret_ty {
                    LlvmType::Agg(id) => {
                        emit_construct_unboxed(self.catalog, &mut self.fw, id, tcp_tag, &fields)
                    }
                    _ => self.rt.emit_heap_aggregate(
                        self.mw,
                        &mut self.fw,
                        self.catalog,
                        TAG_ADT,
                        tcp_tag,
                        &fields,
                    ),
                };
                Ok(Some(out))
            }
            _ => self.try_lower_http_resp_foreign(fmod, fname, evaled, raw_args, whole),
        }
    }
}
