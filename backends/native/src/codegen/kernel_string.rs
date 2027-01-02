//! Fast C99 lowering for hot `String.*` standard-library calls on `flick/native`.
//!
//! Intercepts `String.join`, `String.split`, `String.replace_all`, `String.trim*`,
//! `String.starts_with`, `String.ends_with`, `String.contains`, `String.repeat`,
//! and ASCII fast-path `String.to_upper` / `String.to_lower` (falling back to
//! Flick's full Unicode `String.Case` when any code unit >= `0x80`).

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SymbolId};
use flick_ir::{IrType, Lang, TypeRef};

use super::CodegenError;
use super::expr::FnLower;
use super::ir_writer::ModuleWriter;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::RuntimeEmitter;
use super::tail_trampoline::FnSig;
use super::types::{LlvmType, lang_of};

impl RuntimeEmitter {
    pub fn require_string_ops(&mut self, mw: &mut ModuleWriter) {
        self.require_utf16(mw);
        self.usage.mark_string_ops();
        for (sym, decl) in [
            (
                "flick_utf16_join",
                "declare noalias ptr @flick_utf16_join(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_utf16_split",
                "declare noalias ptr @flick_utf16_split(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_utf16_replace_all",
                "declare ptr @flick_utf16_replace_all(ptr nocapture readonly, ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_utf16_trim",
                "declare ptr @flick_utf16_trim(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_utf16_trim_start",
                "declare ptr @flick_utf16_trim_start(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_utf16_trim_end",
                "declare ptr @flick_utf16_trim_end(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_utf16_to_upper_ascii",
                "declare ptr @flick_utf16_to_upper_ascii(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_utf16_to_lower_ascii",
                "declare ptr @flick_utf16_to_lower_ascii(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_utf16_starts_with",
                "declare i1 @flick_utf16_starts_with(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_utf16_ends_with",
                "declare i1 @flick_utf16_ends_with(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_utf16_contains",
                "declare i1 @flick_utf16_contains(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_utf16_repeat",
                "declare noalias ptr @flick_utf16_repeat(i32, ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_utf16_quote_json",
                "declare noalias ptr @flick_utf16_quote_json(ptr nocapture readonly) nounwind willreturn",
            ),
        ] {
            mw.declare_extern(sym, decl);
        }
    }
}

impl FnLower<'_> {
    /// Attempts to lower a saturated direct call to a hot `String.*` stdlib
    /// function into an O(N) C99 runtime helper.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches canonical linear-time String stdlib fast paths"
    )]
    pub(super) fn try_lower_string_direct_call(
        &mut self,
        target: &SymbolId,
        args: &[&SpecExpr],
        sig: &FnSig,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let Some(def) = self.specialized.definitions.get(target) else {
            return Ok(None);
        };
        if def.source.0 != "String" || args.len() != sig.params.len() {
            return Ok(None);
        }
        let name = def.source.1.as_str();
        if self.current_item.as_deref() == Some(target.as_str()) {
            return Ok(None);
        }

        match (name, args.len()) {
            ("join", 2) => {
                let evaled = self.eval_args(args, &sig.params, live_after)?;
                self.rt.require_string_ops(self.mw);
                let out = self.fw.fresh_reg("sjoin");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_utf16_join(ptr {}, ptr {})",
                    evaled[0].repr, evaled[1].repr
                ));
                self.release_evaled(&evaled);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("split", 2) => {
                let evaled = self.eval_args(args, &sig.params, live_after)?;
                self.rt.require_string_ops(self.mw);
                let out = self.fw.fresh_reg("ssplit");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_utf16_split(ptr {}, ptr {})",
                    evaled[0].repr, evaled[1].repr
                ));
                self.release_evaled(&evaled);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("replace_all", 3) => {
                let evaled = self.eval_args(args, &sig.params, live_after)?;
                self.rt.require_string_ops(self.mw);
                let out = self.fw.fresh_reg("srep");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_utf16_replace_all(ptr {}, ptr {}, ptr {})",
                    evaled[0].repr, evaled[1].repr, evaled[2].repr
                ));
                self.release_evaled(&evaled);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("trim" | "trim_start" | "trim_end", 1) => {
                let evaled = self.eval_args(args, &sig.params, live_after)?;
                self.rt.require_string_ops(self.mw);
                let sym = match name {
                    "trim_start" => "flick_utf16_trim_start",
                    "trim_end" => "flick_utf16_trim_end",
                    _ => "flick_utf16_trim",
                };
                let out = self.fw.fresh_reg("strim");
                self.fw
                    .emit(&format!("{out} = call ptr @{sym}(ptr {})", evaled[0].repr));
                self.release_evaled(&evaled);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("starts_with" | "ends_with" | "contains", 2) => {
                let evaled = self.eval_args(args, &sig.params, live_after)?;
                self.rt.require_string_ops(self.mw);
                let sym = match name {
                    "starts_with" => "flick_utf16_starts_with",
                    "ends_with" => "flick_utf16_ends_with",
                    _ => "flick_utf16_contains",
                };
                let out = self.fw.fresh_reg("spred");
                self.fw.emit(&format!(
                    "{out} = call i1 @{sym}(ptr {}, ptr {})",
                    evaled[0].repr, evaled[1].repr
                ));
                self.release_evaled(&evaled);
                Ok(Some(LlvmVal::new(LlvmType::I1, out)))
            }
            ("repeat", 2) => {
                let evaled = self.eval_args(args, &sig.params, live_after)?;
                self.rt.require_string_ops(self.mw);
                let out = self.fw.fresh_reg("srepn");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_utf16_repeat(i32 {}, ptr {})",
                    evaled[0].repr, evaled[1].repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[1]);
                Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
            }
            ("to_upper" | "to_lower", 1) => {
                let evaled = self.eval_args(args, &sig.params, live_after)?;
                self.rt.require_string_ops(self.mw);
                let sym = if name == "to_upper" {
                    "flick_utf16_to_upper_ascii"
                } else {
                    "flick_utf16_to_lower_ascii"
                };
                let fast = self.fw.fresh_reg("scase.fast");
                self.fw
                    .emit(&format!("{fast} = call ptr @{sym}(ptr {})", evaled[0].repr));
                let is_ascii = self.fw.fresh_reg("scase.ok");
                self.fw
                    .emit(&format!("{is_ascii} = icmp ne ptr {fast}, null"));
                let lbl_fast = self.fw.fresh_label("scase.ascii");
                let lbl_slow = self.fw.fresh_label("scase.uni");
                let lbl_join = self.fw.fresh_label("scase.join");
                self.fw.emit_term(&format!(
                    "br i1 {is_ascii}, label %{lbl_fast}, label %{lbl_slow}"
                ));

                self.fw.start_block(&lbl_fast);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &evaled[0]);
                let fast_blk = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{lbl_join}"));

                self.fw.start_block(&lbl_slow);
                let slow = self.fw.fresh_reg("scase.slow");
                self.fw.emit(&format!(
                    "{slow} = call ptr @{}(ptr {})",
                    sig.llvm_name, evaled[0].repr
                ));
                let callee_may_fail = self.fn_may_fail(target);
                self.emit_wasm_err_check(callee_may_fail);
                let slow_blk = self.fw.current_block.clone();
                self.fw.emit_term(&format!("br label %{lbl_join}"));

                self.fw.start_block(&lbl_join);
                let res = self.fw.fresh_reg("scase.res");
                self.fw.emit(&format!(
                    "{res} = phi ptr [ {fast}, %{fast_blk} ], [ {slow}, %{slow_blk} ]"
                ));
                Ok(Some(LlvmVal::new(LlvmType::Ptr, res)))
            }
            _ => Ok(None),
        }
    }

    fn release_evaled(&mut self, vals: &[LlvmVal]) {
        for v in vals {
            if self.catalog.is_managed(v.ty) {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, v);
            }
        }
    }

    /// Lowers primitive `show` / `showInt64` / `showUInt64` / `stringFromNumber`,
    /// unboxing boxed scalars to their exact width before formatting.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches Show formatting across all Flick primitive scalar and string types"
    )]
    pub(super) fn emit_show_prim(
        &mut self,
        fname: &str,
        val: &LlvmVal,
        arg_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        let lang = arg_ty.and_then(|t| match &**t {
            IrType::Named { module, name, .. } => lang_of(self.program, module, name),
            _ => None,
        });
        if matches!(lang, Some(Lang::BigInt)) {
            let digits = self.emit_bigint_to_string(val);
            let n_lit = self.rt.emit_utf16_literal(self.mw, &mut self.fw, "n");
            return self
                .rt
                .emit_utf16_concat_owned(self.mw, &mut self.fw, &digits, &n_lit);
        }
        if matches!(lang, Some(Lang::String)) {
            self.rt.require_string_ops(self.mw);
            let p = self.coerce(val.clone(), LlvmType::Ptr);
            let out = self.fw.fresh_reg("shw.str");
            self.fw.emit(&format!(
                "{out} = call ptr @flick_utf16_quote_json(ptr {})",
                p.repr
            ));
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &p);
            return LlvmVal::new(LlvmType::Ptr, out);
        }
        if matches!(lang, Some(Lang::Bool)) || val.ty == LlvmType::I1 {
            let b = self.coerce(val.clone(), LlvmType::I1);
            let t_lit = self.rt.emit_utf16_literal(self.mw, &mut self.fw, "true");
            let f_lit = self.rt.emit_utf16_literal(self.mw, &mut self.fw, "false");
            let out = self.fw.fresh_reg("shw.b");
            self.fw.emit(&format!(
                "{out} = select i1 {}, ptr {}, ptr {}",
                b.repr, t_lit.repr, f_lit.repr
            ));
            return LlvmVal::new(LlvmType::Ptr, out);
        }
        if arg_ty.is_some_and(|t| matches!(&**t, IrType::Named { name, .. } if name == "Ordering"))
        {
            let o = self.coerce(val.clone(), LlvmType::I32);
            let lt_lit = self.rt.emit_utf16_literal(self.mw, &mut self.fw, "LT");
            let eq_lit = self.rt.emit_utf16_literal(self.mw, &mut self.fw, "EQ");
            let gt_lit = self.rt.emit_utf16_literal(self.mw, &mut self.fw, "GT");
            let is_lt = self.fw.fresh_reg("ord.lt");
            let is_eq = self.fw.fresh_reg("ord.eq");
            let eg = self.fw.fresh_reg("ord.eg");
            let out = self.fw.fresh_reg("shw.ord");
            self.fw
                .emit(&format!("{is_lt} = icmp eq i32 {}, 0", o.repr));
            self.fw
                .emit(&format!("{is_eq} = icmp eq i32 {}, 1", o.repr));
            self.fw.emit(&format!(
                "{eg} = select i1 {is_eq}, ptr {}, ptr {}",
                eq_lit.repr, gt_lit.repr
            ));
            self.fw.emit(&format!(
                "{out} = select i1 {is_lt}, ptr {}, ptr {eg}",
                lt_lit.repr
            ));
            return LlvmVal::new(LlvmType::Ptr, out);
        }
        self.rt.require_utf16(self.mw);
        let out = self.fw.fresh_reg("shw");
        if fname == "showUInt64"
            || matches!(
                lang,
                Some(Lang::UInt8 | Lang::UInt16 | Lang::UInt32 | Lang::UInt64)
            )
        {
            let exact = match lang {
                Some(Lang::UInt8) => LlvmType::I8,
                Some(Lang::UInt16) => LlvmType::I16,
                Some(Lang::UInt32) => LlvmType::I32,
                _ => LlvmType::I64,
            };
            let narrowed = self.coerce(val.clone(), exact);
            let wide = if exact == LlvmType::I64 {
                narrowed
            } else {
                let z = self.fw.fresh_reg("shw.z");
                self.fw.emit(&format!(
                    "{z} = zext {} {} to i64",
                    exact.ir_name(),
                    narrowed.repr
                ));
                LlvmVal::new(LlvmType::I64, z)
            };
            self.fw.emit(&format!(
                "{out} = call ptr @flick_utf16_from_u64(i64 {})",
                wide.repr
            ));
            return LlvmVal::new(LlvmType::Ptr, out);
        }
        if fname == "stringFromNumber"
            || matches!(lang, Some(Lang::Float | Lang::Float32))
            || matches!(val.ty, LlvmType::F64 | LlvmType::F32)
        {
            let exact = if matches!(lang, Some(Lang::Float32)) || val.ty == LlvmType::F32 {
                LlvmType::F32
            } else {
                LlvmType::F64
            };
            let fv = self.coerce(val.clone(), exact);
            let d = if exact == LlvmType::F64 {
                fv
            } else {
                let ext = self.fw.fresh_reg("shw.fe");
                self.fw
                    .emit(&format!("{ext} = fpext float {} to double", fv.repr));
                LlvmVal::new(LlvmType::F64, ext)
            };
            self.mw.declare_extern(
                "flick_utf16_from_f64",
                "declare noalias ptr @flick_utf16_from_f64(double) nounwind willreturn",
            );
            self.fw.emit(&format!(
                "{out} = call ptr @flick_utf16_from_f64(double {})",
                d.repr
            ));
            return LlvmVal::new(LlvmType::Ptr, out);
        }
        let exact = match lang {
            Some(Lang::Int8) => LlvmType::I8,
            Some(Lang::Int16) => LlvmType::I16,
            Some(Lang::Int64) => LlvmType::I64,
            Some(Lang::Int) => LlvmType::I32,
            _ if val.ty != LlvmType::Ptr => val.ty,
            _ => LlvmType::I32,
        };
        let narrowed = self.coerce(val.clone(), exact);
        let wide = if exact == LlvmType::I64 {
            narrowed
        } else {
            let s = self.fw.fresh_reg("shw.s");
            self.fw.emit(&format!(
                "{s} = sext {} {} to i64",
                exact.ir_name(),
                narrowed.repr
            ));
            LlvmVal::new(LlvmType::I64, s)
        };
        self.fw.emit(&format!(
            "{out} = call ptr @flick_utf16_from_i64(i64 {})",
            wide.repr
        ));
        LlvmVal::new(LlvmType::Ptr, out)
    }
}
