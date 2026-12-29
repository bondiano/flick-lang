//! Method-call application and runtime dictionary closure dispatch helpers
//! for `flick/native`.

use std::collections::BTreeSet;
use std::slice;

use flick_backend_support::specialize::{SpecDict, SpecExpr, ValueRep};
use flick_ir::{IrType, Lang, Span, TypeRef};

use super::CodegenError;
use super::closure::lower_closure_call;
use super::dict_structural::resolve_structural_dict;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val};
use super::types::{LlvmType, lang_of, llvm_type_of_ref_unboxed};
use super::unboxed::{emit_box_value, emit_unbox_value};

impl FnLower<'_> {
    /// Lowers `App(MethodCall { dict, name }, args)` using zero-allocation static
    /// structural devirtualization when possible, falling back to runtime
    /// `flick_dict_get` + boxed closure invocation.
    pub(super) fn lower_method_call_app(
        &mut self,
        dict: &SpecDict,
        name: &str,
        args: &[&SpecExpr],
        expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        if let Some(fast) = self.try_lower_static_method_app(dict, name, args, expr, live_after)? {
            return Ok(fast);
        }
        let dval = self.lower_spec_dict(dict, live_after, expr.span)?;
        let kptr = self.intern_cstr(name);
        let raw_fn = self.fw.fresh_reg("mcall.fn");
        self.fw.emit(&format!(
            "{raw_fn} = call ptr @flick_dict_get(ptr {}, ptr {kptr})",
            dval.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &dval);
        let mut arg_live = vec![BTreeSet::new(); args.len()];
        let mut acc = live_after.clone();
        for i in (0..args.len()).rev() {
            arg_live[i].clone_from(&acc);
            collect_used_locals(args[i], &self.direct_closures, &mut acc);
        }
        let mut boxed_args = Vec::with_capacity(args.len());
        for (a, lv) in args.iter().zip(&arg_live) {
            let v = self.lower_expr_live(a, lv)?;
            let b = if v.ty == LlvmType::Ptr {
                v
            } else {
                emit_box_value(self.catalog, self.mw, self.rt, &mut self.fw, &v)
            };
            boxed_args.push(b);
        }
        let ret_ty = match &expr.rep {
            ValueRep::Unboxed(t) => llvm_type_of_ref_unboxed(self.program, self.catalog, t),
            ValueRep::Boxed => LlvmType::Ptr,
        };
        let mut cur_cl = LlvmVal::new(LlvmType::Ptr, raw_fn);
        for (idx, ba) in boxed_args.iter().enumerate() {
            let is_last = idx + 1 == boxed_args.len();
            let next = lower_closure_call(self, &cur_cl, slice::from_ref(ba), LlvmType::Ptr);
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &cur_cl);
            self.emit_wasm_err_check(true);
            if is_last {
                return Ok(if ret_ty == LlvmType::Ptr {
                    next
                } else {
                    emit_unbox_value(
                        self.catalog,
                        self.mw,
                        self.rt,
                        &mut self.fw,
                        &next,
                        ret_ty,
                        true,
                    )
                });
            }
            cur_cl = next;
        }
        Ok(cur_cl)
    }

    /// Invokes `method` from `dict` on already-evaluated owned `vals`.
    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "dispatches nested structural, primitive, or runtime dictionary methods on evaluated values"
    )]
    pub(super) fn emit_dict_method_on_vals(
        &mut self,
        dict: &SpecDict,
        method: &str,
        vals: &[LlvmVal],
        val_ty: Option<&TypeRef>,
        expected_ret: LlvmType,
        live_after: &BTreeSet<String>,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        if let Some((cls, fds)) = resolve_structural_dict(dict)
            && let Some(layout) = self.resolve_structural_layout(val_ty, &fds)
        {
            let out = match (cls.as_str(), method, vals.len()) {
                ("Show", "show", 1) => {
                    let r = self.emit_structural_show(&vals[0], &layout, &fds, live_after, span)?;
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vals[0]);
                    Some(r)
                }
                ("Eq", "eq", 2) => {
                    let r = self
                        .emit_structural_eq(&vals[0], &vals[1], &layout, &fds, live_after, span)?;
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vals[1]);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vals[0]);
                    Some(r)
                }
                ("Ord", "compare", 2) => {
                    let r = self
                        .emit_structural_ord(&vals[0], &vals[1], &layout, &fds, live_after, span)?;
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vals[1]);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vals[0]);
                    Some(r)
                }
                ("Hash", "hash", 1) => {
                    let r = self.emit_structural_hash(&vals[0], &layout, &fds, live_after, span)?;
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vals[0]);
                    Some(r)
                }
                _ => None,
            };
            if let Some(res) = out {
                return Ok(self.coerce(res, expected_ret));
            }
        }
        let (eff_dict, super_cls) = match dict {
            SpecDict::Super { dict: inner, class } => (inner.as_ref(), Some(class.as_str())),
            other => (other, None),
        };
        // Zero-allocation direct Option dispatch for `Hash`/`Eq`/`Ord` (avoids
        // boxing unboxed `Option Int` payloads into polymorphic dict closures).
        if let Some(IrType::Named { module, name, args }) = val_ty.map(|t| &**t)
            && lang_of(self.program, module, name) == Some(Lang::Option)
            && let [inner_ir] = args.as_slice()
            && let SpecDict::Instance { args: dargs, .. } = eff_dict
            && let [inner_dict] = dargs.as_slice()
        {
            let child_dict = match super_cls {
                Some(cls) => SpecDict::Super {
                    dict: Box::new(inner_dict.clone()),
                    class: cls.to_owned(),
                },
                None => inner_dict.clone(),
            };
            if let Some(res) = self.try_lower_option_dict_method(
                &child_dict,
                method,
                vals,
                inner_ir,
                expected_ret,
                live_after,
                span,
            )? {
                return Ok(res);
            }
        }
        // Zero-allocation direct primitive dispatch for built-in Instances.* methods.
        if let Some(prim_lang) = val_ty.and_then(|t| match &**t {
            IrType::Named { module, name, .. } => lang_of(self.program, module, name),
            _ => None,
        }) && matches!(
            prim_lang,
            Lang::Int
                | Lang::Int8
                | Lang::Int16
                | Lang::Int64
                | Lang::UInt8
                | Lang::UInt16
                | Lang::UInt32
                | Lang::UInt64
                | Lang::Float
                | Lang::Float32
                | Lang::Bool
                | Lang::String
                | Lang::BigInt
        ) && matches!(eff_dict, SpecDict::Instance { args, .. } if args.is_empty())
        {
            match (method, vals.len()) {
                ("show", 1) => {
                    return Ok(self.emit_show_prim("show", &vals[0], val_ty));
                }
                ("eq", 2) => {
                    if let Some(r) = self.try_lower_prim_instance_kernel("equals", vals, val_ty) {
                        return Ok(self.coerce(r, expected_ret));
                    }
                }
                ("compare", 2) => {
                    if let Some(r) = self.try_lower_prim_instance_kernel("compare", vals, val_ty) {
                        return Ok(self.coerce(r, expected_ret));
                    }
                }
                ("hash", 1) => {
                    if let Some(r) = self.try_lower_prim_instance_kernel("hash", vals, val_ty) {
                        return Ok(self.coerce(r, expected_ret));
                    }
                }
                _ => {}
            }
        }
        // Runtime dictionary method invocation (methods use uniform boxed-cell ABI).
        let dval = self.lower_spec_dict(dict, live_after, span)?;
        let kptr = self.intern_cstr(method);
        let mut cur_fn = self.fw.fresh_reg("dm.fn");
        self.fw.emit(&format!(
            "{cur_fn} = call ptr @flick_dict_get(ptr {}, ptr {kptr})",
            dval.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &dval);
        let boxed_args: Vec<LlvmVal> = vals
            .iter()
            .map(|v| {
                if v.ty == LlvmType::Ptr {
                    v.clone()
                } else {
                    emit_box_value(self.catalog, self.mw, self.rt, &mut self.fw, v)
                }
            })
            .collect();
        for (idx, ba) in boxed_args.iter().enumerate() {
            let is_last = idx + 1 == boxed_args.len();
            let cl = LlvmVal::new(LlvmType::Ptr, cur_fn);
            let next = lower_closure_call(self, &cl, slice::from_ref(ba), LlvmType::Ptr);
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &cl);
            if is_last {
                return Ok(if expected_ret == LlvmType::Ptr {
                    next
                } else {
                    emit_unbox_value(
                        self.catalog,
                        self.mw,
                        self.rt,
                        &mut self.fw,
                        &next,
                        expected_ret,
                        true,
                    )
                });
            }
            cur_fn = next.repr;
        }
        Ok(LlvmVal::new(LlvmType::Ptr, cur_fn))
    }

    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "zero-allocation Option dispatch for hash/eq/compare over unboxed OptionTag or boxed Ptr"
    )]
    fn try_lower_option_dict_method(
        &mut self,
        inner_dict: &SpecDict,
        method: &str,
        vals: &[LlvmVal],
        inner_ir: &TypeRef,
        expected_ret: LlvmType,
        live_after: &BTreeSet<String>,
        span: Span,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let inner_ty = self.catalog.resolve_type(self.program, inner_ir);
        match (method, vals.len()) {
            ("hash", 1) => {
                let (is_some, payload) = self.unpack_option_val(&vals[0], inner_ty);
                let l_some = self.fw.fresh_label("oh.some");
                let l_none = self.fw.fresh_label("oh.none");
                let l_end = self.fw.fresh_label("oh.end");
                let res_slot = self.fw.fresh_reg("oh.res");
                self.fw.emit_alloca(&res_slot, "i32");
                self.fw.emit_term(&format!(
                    "br i1 {is_some}, label %{l_some}, label %{l_none}"
                ));
                self.fw.start_block(&l_some);
                let pv = payload.unwrap_or_else(|| {
                    let f = self.rt.emit_load_aggregate_field(
                        &mut self.fw,
                        self.catalog,
                        &vals[0],
                        &[inner_ty],
                        0,
                    );
                    if self.catalog.is_managed(f.ty) {
                        super::ownership::emit_retain_val(
                            self.catalog,
                            self.mw,
                            self.rt,
                            &mut self.fw,
                            &f,
                        );
                    }
                    f
                });
                let hv = self.emit_dict_method_on_vals(
                    inner_dict,
                    "hash",
                    &[pv],
                    Some(inner_ir),
                    LlvmType::I32,
                    live_after,
                    span,
                )?;
                // Matches `Instances.Hash (Option a)`: `Some x -> hash x`, `None -> 0`.
                self.fw
                    .emit(&format!("store i32 {}, ptr {res_slot}", hv.repr));
                self.fw.emit_term(&format!("br label %{l_end}"));
                self.fw.start_block(&l_none);
                self.fw.emit(&format!("store i32 0, ptr {res_slot}"));
                self.fw.emit_term(&format!("br label %{l_end}"));
                self.fw.start_block(&l_end);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vals[0]);
                let out = self.fw.fresh_reg("oh.v");
                self.fw.emit(&format!("{out} = load i32, ptr {res_slot}"));
                Ok(Some(
                    self.coerce(LlvmVal::new(LlvmType::I32, out), expected_ret),
                ))
            }
            ("eq", 2) => {
                let (sa, pa) = self.unpack_option_val(&vals[0], inner_ty);
                let (sb, pb) = self.unpack_option_val(&vals[1], inner_ty);
                let both_some = self.fw.fresh_reg("oe.bs");
                let same_tag = self.fw.fresh_reg("oe.st");
                let l_some = self.fw.fresh_label("oe.some");
                let l_other = self.fw.fresh_label("oe.other");
                let l_end = self.fw.fresh_label("oe.end");
                let res_slot = self.fw.fresh_reg("oe.res");
                self.fw.emit_alloca(&res_slot, "i1");
                self.fw.emit(&format!("{both_some} = and i1 {sa}, {sb}"));
                self.fw.emit_term(&format!(
                    "br i1 {both_some}, label %{l_some}, label %{l_other}"
                ));
                self.fw.start_block(&l_some);
                let va = pa.unwrap_or_else(|| {
                    let f = self.rt.emit_load_aggregate_field(
                        &mut self.fw,
                        self.catalog,
                        &vals[0],
                        &[inner_ty],
                        0,
                    );
                    if self.catalog.is_managed(f.ty) {
                        super::ownership::emit_retain_val(
                            self.catalog,
                            self.mw,
                            self.rt,
                            &mut self.fw,
                            &f,
                        );
                    }
                    f
                });
                let vb = pb.unwrap_or_else(|| {
                    let f = self.rt.emit_load_aggregate_field(
                        &mut self.fw,
                        self.catalog,
                        &vals[1],
                        &[inner_ty],
                        0,
                    );
                    if self.catalog.is_managed(f.ty) {
                        super::ownership::emit_retain_val(
                            self.catalog,
                            self.mw,
                            self.rt,
                            &mut self.fw,
                            &f,
                        );
                    }
                    f
                });
                let eqv = self.emit_dict_method_on_vals(
                    inner_dict,
                    "eq",
                    &[va, vb],
                    Some(inner_ir),
                    LlvmType::I1,
                    live_after,
                    span,
                )?;
                self.fw
                    .emit(&format!("store i1 {}, ptr {res_slot}", eqv.repr));
                self.fw.emit_term(&format!("br label %{l_end}"));
                self.fw.start_block(&l_other);
                self.fw.emit(&format!("{same_tag} = icmp eq i1 {sa}, {sb}"));
                self.fw
                    .emit(&format!("store i1 {same_tag}, ptr {res_slot}"));
                self.fw.emit_term(&format!("br label %{l_end}"));
                self.fw.start_block(&l_end);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vals[1]);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &vals[0]);
                let out = self.fw.fresh_reg("oe.v");
                self.fw.emit(&format!("{out} = load i1, ptr {res_slot}"));
                Ok(Some(
                    self.coerce(LlvmVal::new(LlvmType::I1, out), expected_ret),
                ))
            }
            _ => Ok(None),
        }
    }

    fn unpack_option_val(
        &mut self,
        val: &LlvmVal,
        inner_ty: LlvmType,
    ) -> (String, Option<LlvmVal>) {
        if let LlvmType::Agg(id) = val.ty {
            let fl = self.fw.fresh_reg("ou.fl");
            let py = self.fw.fresh_reg("ou.py");
            self.fw.emit(&format!(
                "{fl} = extractvalue {} {}, 0",
                val.ty.ir_name(),
                val.repr
            ));
            self.fw.emit(&format!(
                "{py} = extractvalue {} {}, 1",
                val.ty.ir_name(),
                val.repr
            ));
            let pty = match &self.catalog.get(id).kind {
                super::unboxed::AggKind::OptionTag { payload_ty, .. } => *payload_ty,
                _ => inner_ty,
            };
            let pv = LlvmVal::new(pty, py);
            if self.catalog.is_managed(pty) {
                super::ownership::emit_retain_val(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &pv,
                );
            }
            (fl, Some(pv))
        } else {
            let tag = self.rt.emit_load_ctor_tag(&mut self.fw, val);
            let fl = self.fw.fresh_reg("ou.fl");
            self.fw.emit(&format!("{fl} = icmp eq i32 {}, 1", tag.repr));
            (fl, None)
        }
    }
}
