//! Fused zero-allocation collection kernels for `Trie` (`Trie.size (Trie.filter ...)`,
//! `Trie.size (Trie.filter ... (Trie.map ...))`) and direct single-lookup `HashMap.modify`.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind};

use super::CodegenError;
use super::closure::lower_direct_lambda;
use super::expr::FnLower;
use super::ir_writer::FuncWriter;
use super::kernel_collections_bits::{callback_uses_second_param, val_kind_of};
use super::kernel_list::strip_wrappers;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val};
use super::types::LlvmType;

enum DirectUnary {
    Fn {
        llvm_name: String,
        p0: LlvmType,
        ret: LlvmType,
    },
}

struct TrieCbSpec {
    tramp_name: String,
    env_val: Option<LlvmVal>,
    pass_key: u32,
}

impl FnLower<'_> {
    /// Intercepts `Trie.size (Trie.filter pred [Trie.map f] base)` and emits
    /// a single zero-allocation `@flick_trie_count_filter_raw` traversal.
    pub(super) fn try_lower_trie_size_fused(
        &mut self,
        arg: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let Some((flt_fn, flt_inner)) = extract_foreign_app2(arg, "flick:rt", "trieFilter") else {
            return Ok(None);
        };
        let (map_pair, base_trie) =
            if let Some((map_fn, base)) = extract_foreign_app2(flt_inner, "flick:rt", "trieMap") {
                (Some((map_fn, flt_inner)), base)
            } else {
                (None, flt_inner)
            };

        let base_val_ty = self.trie_value_type(base_trie.ty.as_ref());
        let flt_in_ty = self.trie_value_type(flt_inner.ty.as_ref());

        let mut map_live = live_after.clone();
        collect_used_locals(flt_fn, &self.direct_closures, &mut map_live);
        collect_used_locals(base_trie, &self.direct_closures, &mut map_live);

        let map_spec = if let Some((map_fn, _)) = map_pair {
            Some(self.build_trie_map_tramp(map_fn, base_val_ty, flt_in_ty, &map_live)?)
        } else {
            None
        };

        let mut flt_live = live_after.clone();
        collect_used_locals(base_trie, &self.direct_closures, &mut flt_live);
        let flt_spec = self.build_trie_filter_tramp(flt_fn, flt_in_ty, &flt_live)?;

        let (base_val, rel_base) = self.borrow_expr(base_trie, live_after)?;
        self.rt.require_collections(self.mw);
        self.mw.declare_extern(
            "flick_trie_count_filter_raw",
            "declare i32 @flick_trie_count_filter_raw(ptr nocapture readonly, i32, ptr, ptr, i32, ptr, ptr) nounwind",
        );
        let (map_pk, map_tramp, map_env_repr) = match &map_spec {
            Some(ms) => (
                ms.pass_key,
                format!("@{}", ms.tramp_name),
                ms.env_val
                    .as_ref()
                    .map_or_else(|| "null".to_owned(), |v| v.repr.clone()),
            ),
            None => (0, "null".to_owned(), "null".to_owned()),
        };
        let flt_env_repr = flt_spec
            .env_val
            .as_ref()
            .map_or_else(|| "null".to_owned(), |v| v.repr.clone());
        let out = self.fw.fresh_reg("tr.cf");
        self.fw.emit(&format!(
            "{out} = call i32 @flick_trie_count_filter_raw(ptr {}, i32 {map_pk}, ptr {map_tramp}, ptr {map_env_repr}, i32 {}, ptr @{}, ptr {flt_env_repr})",
            base_val.repr, flt_spec.pass_key, flt_spec.tramp_name
        ));
        if rel_base {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &base_val);
        }
        if let Some(ev) = &flt_spec.env_val {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, ev);
        }
        if let Some(ms) = &map_spec
            && let Some(ev) = &ms.env_val
        {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, ev);
        }
        Ok(Some(LlvmVal::new(LlvmType::I32, out)))
    }

    fn build_trie_map_tramp(
        &mut self,
        map_fn: &SpecExpr,
        in_val_ty: LlvmType,
        out_val_ty: LlvmType,
        live_after: &BTreeSet<String>,
    ) -> Result<TrieCbSpec, CodegenError> {
        let pass_key = u32::from(callback_uses_second_param(map_fn));
        let stripped = strip_wrappers(map_fn);
        let direct = if let SpecExprKind::Lambda { params, body } = &stripped.kind
            && params.len() == 2
        {
            let dc = lower_direct_lambda(self, params, body, stripped)?;
            (dc.captures.is_empty() && !dc.may_fail).then_some(dc)
        } else {
            None
        };

        let tramp_id = self.mw.source_map.len();
        let tramp_name = format!("__flick_tcm_{tramp_id}");
        self.mw.source_map.push(super::ir_writer::SourceMapEntry {
            symbol: tramp_name.clone(),
            file: "<trie:count_map>".into(),
            line: 0,
            column: 0,
        });
        let mut tfw = FuncWriter::new();
        tfw.start_block("entry");
        let val_v = self.unpack_bits_in_fw(&mut tfw, "%val_b", in_val_ty);
        let key_v = LlvmVal::new(LlvmType::Ptr, "%key_p");
        let (env_val, mapped_raw) = if let Some(dc) = direct {
            let a0 = self.coerce_in_fw(&mut tfw, val_v, dc.param_tys[0]);
            let a1 = self.coerce_in_fw(&mut tfw, key_v, dc.param_tys[1]);
            let r = tfw.fresh_reg("tcm.r");
            tfw.emit(&format!(
                "{r} = call {} @{}({} {}, {} {})",
                dc.ret_ty.ir_name(),
                dc.llvm_name,
                a0.ty.ir_name(),
                a0.repr,
                a1.ty.ir_name(),
                a1.repr
            ));
            (None, LlvmVal::new(dc.ret_ty, r))
        } else {
            let [p0, p1, cl_ret] =
                self.resolve_closure_sig_2(map_fn, [in_val_ty, LlvmType::Ptr, out_val_ty]);
            let a0 = self.coerce_in_fw(&mut tfw, val_v, p0);
            let a1 = self.coerce_in_fw(&mut tfw, key_v, p1);
            let env_p = LlvmVal::new(LlvmType::Ptr, "%env");
            let entry_ptr = self.rt.emit_load_aggregate_field(
                &mut tfw,
                self.catalog,
                &env_p,
                &[LlvmType::Ptr],
                0,
            );
            let r = tfw.fresh_reg("tcm.r");
            tfw.emit(&format!(
                "{r} = call {} {}(ptr %env, {} {}, {} {})",
                cl_ret.ir_name(),
                entry_ptr.repr,
                a0.ty.ir_name(),
                a0.repr,
                a1.ty.ir_name(),
                a1.repr
            ));
            let cl_v = self.lower_expr_live(map_fn, live_after)?;
            (Some(cl_v), LlvmVal::new(cl_ret, r))
        };
        let mapped = self.coerce_in_fw(&mut tfw, mapped_raw, out_val_ty);
        let bits = self.pack_bits_in_fw(&mut tfw, &mapped);
        tfw.emit_term(&format!("ret i64 {bits}"));
        self.mw.push_function(&format!(
            "define internal i64 @{tramp_name}(ptr %env, i64 %val_b, ptr %key_p) nounwind {{\n{}}}",
            tfw.buf
        ));
        Ok(TrieCbSpec {
            tramp_name,
            env_val,
            pass_key,
        })
    }

    fn build_trie_filter_tramp(
        &mut self,
        flt_fn: &SpecExpr,
        in_val_ty: LlvmType,
        live_after: &BTreeSet<String>,
    ) -> Result<TrieCbSpec, CodegenError> {
        let pass_key = u32::from(callback_uses_second_param(flt_fn));
        let stripped = strip_wrappers(flt_fn);
        let direct = if let SpecExprKind::Lambda { params, body } = &stripped.kind
            && params.len() == 2
        {
            let dc = lower_direct_lambda(self, params, body, stripped)?;
            (dc.captures.is_empty() && !dc.may_fail).then_some(dc)
        } else {
            None
        };

        let tramp_id = self.mw.source_map.len();
        let tramp_name = format!("__flick_tcf_{tramp_id}");
        self.mw.source_map.push(super::ir_writer::SourceMapEntry {
            symbol: tramp_name.clone(),
            file: "<trie:count_filter>".into(),
            line: 0,
            column: 0,
        });
        let mut tfw = FuncWriter::new();
        tfw.start_block("entry");
        let val_v = self.unpack_bits_in_fw(&mut tfw, "%val_b", in_val_ty);
        let key_v = LlvmVal::new(LlvmType::Ptr, "%key_p");
        let (env_val, pred_raw) = if let Some(dc) = direct {
            let a0 = self.coerce_in_fw(&mut tfw, val_v, dc.param_tys[0]);
            let a1 = self.coerce_in_fw(&mut tfw, key_v, dc.param_tys[1]);
            let r = tfw.fresh_reg("tcf.r");
            tfw.emit(&format!(
                "{r} = call {} @{}({} {}, {} {})",
                dc.ret_ty.ir_name(),
                dc.llvm_name,
                a0.ty.ir_name(),
                a0.repr,
                a1.ty.ir_name(),
                a1.repr
            ));
            (None, LlvmVal::new(dc.ret_ty, r))
        } else {
            let [p0, p1, cl_ret] =
                self.resolve_closure_sig_2(flt_fn, [in_val_ty, LlvmType::Ptr, LlvmType::I1]);
            let a0 = self.coerce_in_fw(&mut tfw, val_v, p0);
            let a1 = self.coerce_in_fw(&mut tfw, key_v, p1);
            let env_p = LlvmVal::new(LlvmType::Ptr, "%env");
            let entry_ptr = self.rt.emit_load_aggregate_field(
                &mut tfw,
                self.catalog,
                &env_p,
                &[LlvmType::Ptr],
                0,
            );
            let r = tfw.fresh_reg("tcf.r");
            tfw.emit(&format!(
                "{r} = call {} {}(ptr %env, {} {}, {} {})",
                cl_ret.ir_name(),
                entry_ptr.repr,
                a0.ty.ir_name(),
                a0.repr,
                a1.ty.ir_name(),
                a1.repr
            ));
            let cl_v = self.lower_expr_live(flt_fn, live_after)?;
            (Some(cl_v), LlvmVal::new(cl_ret, r))
        };
        let pred_b = self.coerce_in_fw(&mut tfw, pred_raw, LlvmType::I1);
        let keep_i32 = tfw.fresh_reg("tcf.k");
        tfw.emit(&format!("{keep_i32} = zext i1 {} to i32", pred_b.repr));
        tfw.emit_term(&format!("ret i32 {keep_i32}"));
        self.mw.push_function(&format!(
            "define internal i32 @{tramp_name}(ptr %env, i64 %val_b, ptr %key_p) nounwind {{\n{}}}",
            tfw.buf
        ));
        Ok(TrieCbSpec {
            tramp_name,
            env_val,
            pass_key,
        })
    }

    /// Single-lookup, zero-closure-allocation `HashMap.modify` for captureless
    /// direct lambdas/functions over standard Int/String keys.
    pub(super) fn try_lower_hamt_modify_direct(
        &mut self,
        key_expr: &SpecExpr,
        fn_expr: &SpecExpr,
        map_expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let key_ty = key_expr.ty.as_ref().map_or(LlvmType::Ptr, |t| {
            self.catalog.resolve_type(self.program, t)
        });
        if self
            .maybe_emit_hamt_key_fns(key_ty, key_expr.ty.as_ref())
            .is_some()
        {
            return Ok(None);
        }
        let stripped = strip_wrappers(fn_expr);
        let direct = match &stripped.kind {
            SpecExprKind::Lambda { params, body } if params.len() == 1 => {
                let dc = lower_direct_lambda(self, params, body, stripped)?;
                if !dc.captures.is_empty() || dc.may_fail {
                    return Ok(None);
                }
                DirectUnary::Fn {
                    llvm_name: dc.llvm_name,
                    p0: dc.param_tys[0],
                    ret: dc.ret_ty,
                }
            }
            SpecExprKind::CallDirect { target, dicts } if dicts.is_empty() => {
                let Some(sig) = self.sigs.get(target) else {
                    return Ok(None);
                };
                if sig.params.len() != 1 || self.fn_may_fail(target) {
                    return Ok(None);
                }
                DirectUnary::Fn {
                    llvm_name: sig.llvm_name.clone(),
                    p0: sig.params[0].1,
                    ret: sig.ret,
                }
            }
            _ => return Ok(None),
        };

        let val_ty = self.modify_value_type(fn_expr.ty.as_ref());
        let vk = val_kind_of(val_ty);
        let DirectUnary::Fn { llvm_name, p0, ret } = direct;

        let tramp_id = self.mw.source_map.len();
        let tramp_name = format!("__flick_hmod_{tramp_id}");
        self.mw.source_map.push(super::ir_writer::SourceMapEntry {
            symbol: tramp_name.clone(),
            file: "<hamt:modify>".into(),
            line: 0,
            column: 0,
        });
        let mut tfw = FuncWriter::new();
        tfw.start_block("entry");
        let old_v = self.unpack_bits_in_fw(&mut tfw, "%old_b", val_ty);
        let a0 = self.coerce_in_fw(&mut tfw, old_v, p0);
        let r = tfw.fresh_reg("hm.mr");
        tfw.emit(&format!(
            "{r} = call {} @{llvm_name}({} {})",
            ret.ir_name(),
            a0.ty.ir_name(),
            a0.repr
        ));
        let new_v = self.coerce_in_fw(&mut tfw, LlvmVal::new(ret, r), val_ty);
        let new_bits = self.pack_bits_in_fw(&mut tfw, &new_v);
        tfw.emit_term(&format!("ret i64 {new_bits}"));
        self.mw.push_function(&format!(
            "define internal i64 @{tramp_name}(ptr %env, i64 %old_b) nounwind {{\n{}}}",
            tfw.buf
        ));

        let mut key_live = live_after.clone();
        collect_used_locals(map_expr, &self.direct_closures, &mut key_live);
        let key_val = self.lower_expr_live(key_expr, &key_live)?;
        let map_val = self.lower_expr_live(map_expr, live_after)?;

        self.rt.require_collections(self.mw);
        self.mw.declare_extern(
            "flick_hamt_modify_owned_raw",
            "declare ptr @flick_hamt_modify_owned_raw(ptr, i32, i64, i32, ptr, ptr) nounwind",
        );
        let (kk, kb, kr) = self.pack_coll_val(&key_val);
        let out = self.fw.fresh_reg("hm.mod");
        self.fw.emit(&format!(
            "{out} = call ptr @flick_hamt_modify_owned_raw(ptr {}, i32 {kk}, i64 {kb}, i32 {vk}, ptr @{tramp_name}, ptr null)",
            map_val.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &kr);
        Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
    }
}

fn extract_foreign_app2<'a>(
    expr: &'a SpecExpr,
    want_mod: &str,
    want_name: &str,
) -> Option<(&'a SpecExpr, &'a SpecExpr)> {
    let SpecExprKind::App {
        func: inner,
        arg: a1,
        ..
    } = &strip_wrappers(expr).kind
    else {
        return None;
    };
    let SpecExprKind::App {
        func: head,
        arg: a0,
        ..
    } = &strip_wrappers(inner).kind
    else {
        return None;
    };
    let SpecExprKind::CallForeign { module, name, .. } = &strip_wrappers(head).kind else {
        return None;
    };
    (module == want_mod && name == want_name).then_some((a0.as_ref(), a1.as_ref()))
}
