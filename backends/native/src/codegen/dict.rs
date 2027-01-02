//! Runtime class dictionary lowering (`SpecDict`, `SpecializedInstance`,
//! `Dictionary`, `MethodCall`, `Dicts`, `Abstract`) for `flick/native`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use flick_backend_support::specialize::arena_infer::ArenaPlan;
use flick_backend_support::specialize::{
    SpecDict, SpecExpr, SpecializedInstance, SpecializedProgram, SymbolId,
};
use flick_ir::{Program, Span};

use super::CodegenError;
use super::cgu::FnLinkage;
use super::closure::lower_closure_call;
use super::cps_analyze::CpsPlan;
use super::dict_method::curry_boxed_dict_method;
use super::expr::{FnLower, TailContext};
use super::ir_writer::{ModuleWriter, mangle_symbol};
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::pattern::TypeRegistry;
use super::runtime_calls::RuntimeEmitter;
use super::tail_trampoline::{FnSig, TailPlan};
use super::types::LlvmType;
use super::unboxed::{UnboxedCatalog, emit_box_value};
use super::wasm_err::WasmFailPlan;

/// Deterministic LLVM symbol name for a `SpecializedInstance` builder function.
#[must_use]
pub fn inst_llvm_name(sym: &SymbolId) -> String {
    format!("__flick_inst_{}", mangle_symbol(sym.as_str()))
}

impl RuntimeEmitter {
    pub fn require_dict(&mut self, mw: &mut ModuleWriter) {
        self.require_utf16(mw);
        self.usage.mark_dict();
        if !mw.mark_rt_slice(1 << 11) {
            return;
        }
        for (sym, decl) in [
            (
                "flick_dict_new",
                "declare noalias ptr @flick_dict_new(i32) nounwind willreturn",
            ),
            (
                "flick_dict_mark_typeclass",
                "declare void @flick_dict_mark_typeclass(ptr) nounwind willreturn",
            ),
            (
                "flick_val_deep_eq",
                "declare i32 @flick_val_deep_eq(ptr nocapture readonly, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_dict_set",
                "declare void @flick_dict_set(ptr, ptr nocapture readonly, ptr) nounwind",
            ),
            (
                "flick_dict_get",
                "declare ptr @flick_dict_get(ptr nocapture readonly, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_dict_clone",
                "declare noalias ptr @flick_dict_clone(ptr nocapture readonly, i32) nounwind willreturn",
            ),
            (
                "flick_dict_merge",
                "declare noalias ptr @flick_dict_merge(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_record_get_ptr",
                "declare ptr @flick_record_get_ptr(ptr nocapture readonly, ptr nocapture readonly, i32) nounwind",
            ),
            (
                "flick_struct_is_dict",
                "declare i32 @flick_struct_is_dict(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_struct_key_utf16",
                "declare noalias ptr @flick_struct_key_utf16(ptr nocapture readonly, i32) nounwind",
            ),
            (
                "flick_struct_field_at",
                "declare ptr @flick_struct_field_at(ptr nocapture readonly, i32) nounwind",
            ),
            (
                "flick_dict_site",
                "declare noalias ptr @flick_dict_site(ptr nocapture readonly, ptr nocapture readonly) nounwind",
            ),
        ] {
            mw.declare_extern(sym, decl);
        }
    }
}

/// Emits the builder function `@__flick_inst_<mangled>(ptr %d.0, ...) -> ptr`
/// for one reachable [`SpecializedInstance`].
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "emits one SpecializedInstance builder sharing standard codegen tables"
)]
pub(super) fn emit_specialized_instance(
    program: &Program,
    specialized: &SpecializedProgram,
    sigs: &BTreeMap<SymbolId, FnSig>,
    tail_plan: &TailPlan,
    registry: &TypeRegistry,
    cps_plan: &CpsPlan,
    _arena_plan: &ArenaPlan,
    wasm_fail_plan: &WasmFailPlan,
    catalog: &mut UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    inst: &SpecializedInstance,
    linkage: FnLinkage,
) -> Result<(), CodegenError> {
    let fn_name = inst_llvm_name(&inst.symbol);
    let lk = linkage.ir_keyword();
    let mut param_sig = String::new();
    for i in 0..inst.context.len() {
        if i > 0 {
            param_sig.push_str(", ");
        }
        let _ = write!(param_sig, "ptr %d.{i}");
    }

    let mut lower = FnLower::new(
        program,
        specialized,
        sigs,
        tail_plan,
        registry,
        cps_plan,
        catalog,
        mw,
        rt,
        TailContext::None,
    );
    lower.fn_ret_ty = LlvmType::Ptr;
    lower.abi_mode = super::expr::FnAbiMode::Fallback;
    lower.wasm_fail_plan = Some(wasm_fail_plan);
    lower.rt.require_dict(lower.mw);
    lower.fw.start_block("entry");

    let cache_global = if inst.context.is_empty() {
        let gname = format!("@__flick_icache_{}", mangle_symbol(inst.symbol.as_str()));
        let _ = writeln!(lower.mw.globals, "{gname} = internal global ptr null");
        let cached = lower.fw.fresh_reg("ic.load");
        let is_hit = lower.fw.fresh_reg("ic.hit");
        let lbl_hit = lower.fw.fresh_label("ic.fast");
        let lbl_build = lower.fw.fresh_label("ic.build");
        lower.fw.emit(&format!("{cached} = load ptr, ptr {gname}"));
        lower
            .fw
            .emit(&format!("{is_hit} = icmp ne ptr {cached}, null"));
        lower.fw.emit_term(&format!(
            "br i1 {is_hit}, label %{lbl_hit}, label %{lbl_build}"
        ));
        lower.fw.start_block(&lbl_hit);
        let cval = LlvmVal::new(LlvmType::Ptr, cached);
        emit_retain_val(lower.catalog, lower.mw, lower.rt, &mut lower.fw, &cval);
        lower.fw.emit_term(&format!("ret ptr {}", cval.repr));
        lower.fw.start_block(&lbl_build);
        Some(gname)
    } else {
        None
    };

    for (idx, cname) in inst.context.iter().enumerate() {
        lower.bind_param(
            cname.clone(),
            LlvmVal::new(LlvmType::Ptr, format!("%d.{idx}")),
        );
    }

    let cap = u32::try_from(inst.methods.len() + inst.supers.len()).unwrap_or(1);
    let dict_reg = lower.fw.fresh_reg("inst.d");
    lower
        .fw
        .emit(&format!("{dict_reg} = call ptr @flick_dict_new(i32 {cap})"));
    lower.fw.emit(&format!(
        "call void @flick_dict_mark_typeclass(ptr {dict_reg})"
    ));
    // Publish zero-context instance cache BEFORE lowering methods/supers so
    // self-referential default methods (e.g. `deriving Default`) reuse the
    // partially-initialized dictionary instead of recursing infinitely.
    if let Some(gname) = cache_global {
        let dval = LlvmVal::new(LlvmType::Ptr, dict_reg.clone());
        emit_retain_val(lower.catalog, lower.mw, lower.rt, &mut lower.fw, &dval);
        lower.fw.emit(&format!("store ptr {dict_reg}, ptr {gname}"));
    }
    lower.current_inst = Some((inst.symbol.clone(), inst.context.clone(), dict_reg.clone()));
    let live_ctx: BTreeSet<String> = inst.context.iter().cloned().collect();

    for (mname, mexpr) in &inst.methods {
        let curried = curry_boxed_dict_method(mexpr);
        let mval = lower.lower_expr_live(&curried, &live_ctx)?;
        let boxed = if mval.ty == LlvmType::Ptr {
            mval
        } else {
            emit_box_value(lower.catalog, lower.mw, lower.rt, &mut lower.fw, &mval)
        };
        let key_ptr = lower.intern_cstr(mname);
        lower.fw.emit(&format!(
            "call void @flick_dict_set(ptr {dict_reg}, ptr {key_ptr}, ptr {})",
            boxed.repr
        ));
        emit_release_val(lower.catalog, lower.mw, lower.rt, &mut lower.fw, &boxed);
    }

    let inst_span = inst
        .methods
        .values()
        .next()
        .or_else(|| specialized.definitions.values().next().map(|d| &d.body))
        .map_or_else(|| Span::new(flick_ir::FileId::new(0), 0, 0), |e| e.span);
    for (super_cls, super_dict) in &inst.supers {
        let sdict = lower.lower_spec_dict(super_dict, &live_ctx, inst_span)?;
        let key_ptr = lower.intern_cstr(&format!("${super_cls}"));
        lower.fw.emit(&format!(
            "call void @flick_dict_set(ptr {dict_reg}, ptr {key_ptr}, ptr {})",
            sdict.repr
        ));
        emit_release_val(lower.catalog, lower.mw, lower.rt, &mut lower.fw, &sdict);
    }

    lower.current_inst = None;
    lower.release_all_owned_and_vars();
    lower.fw.emit_term(&format!("ret ptr {dict_reg}"));
    let fn_ir = format!("define {lk} ptr @{fn_name}({param_sig}) {{\n{}}}", lower.fw);
    mw.push_function(&fn_ir);
    Ok(())
}

impl FnLower<'_> {
    /// Interns a NUL-terminated UTF-8 C string literal and returns its `@.str8.*` symbol.
    pub(super) fn intern_cstr(&mut self, text: &str) -> String {
        let mut bytes = text.as_bytes().to_vec();
        bytes.push(0);
        self.mw.intern_utf8(&bytes).0
    }

    /// Lowers a runtime [`SpecDict`] to an owned `flick_dict_t*` (`LlvmType::Ptr`).
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches all SpecDict runtime dictionary variants"
    )]
    pub(super) fn lower_spec_dict(
        &mut self,
        dict: &SpecDict,
        live_after: &BTreeSet<String>,
        span: Span,
    ) -> Result<LlvmVal, CodegenError> {
        self.rt.require_dict(self.mw);
        match dict {
            SpecDict::Given(name) | SpecDict::Field(name) => {
                if let Some(val) = self.locals.get(name).cloned() {
                    let p = self.coerce(val, LlvmType::Ptr);
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &p);
                    Ok(p)
                } else {
                    Err(CodegenError::at(
                        span,
                        format!("unresolved runtime dictionary local `{name}`"),
                    ))
                }
            }
            SpecDict::Instance { target, args, .. } => {
                if let Some((cur_sym, cur_ctx, cur_reg)) = &self.current_inst
                    && cur_sym == target
                    && args.len() == cur_ctx.len()
                    && args
                        .iter()
                        .zip(cur_ctx.iter())
                        .all(|(a, c)| matches!(a, SpecDict::Given(n) if n == c))
                {
                    let v = LlvmVal::new(LlvmType::Ptr, cur_reg.clone());
                    emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &v);
                    return Ok(v);
                }
                let fn_name = inst_llvm_name(target);
                let mut arg_vals = Vec::with_capacity(args.len());
                for a in args {
                    arg_vals.push(self.lower_spec_dict(a, live_after, span)?);
                }
                let mut decl_params = String::new();
                let mut call_args = String::new();
                for (i, v) in arg_vals.iter().enumerate() {
                    if i > 0 {
                        decl_params.push_str(", ");
                        call_args.push_str(", ");
                    }
                    decl_params.push_str("ptr");
                    let _ = write!(call_args, "ptr {}", v.repr);
                }
                self.mw
                    .declare_extern(&fn_name, &format!("declare ptr @{fn_name}({decl_params})"));
                let out = self.fw.fresh_reg("dict.inst");
                self.fw
                    .emit(&format!("{out} = call ptr @{fn_name}({call_args})"));
                Ok(LlvmVal::new(LlvmType::Ptr, out))
            }
            SpecDict::Value { target } => {
                let sig = self
                    .sigs
                    .get(target)
                    .ok_or_else(|| {
                        CodegenError::at(span, format!("unknown dictionary value `{target}`"))
                    })?
                    .clone();
                let out = self.fw.fresh_reg("dict.val");
                self.fw.emit(&format!(
                    "{out} = call {} @{}()",
                    sig.ret.ir_name(),
                    sig.llvm_name
                ));
                let v = LlvmVal::new(sig.ret, out);
                Ok(self.coerce(v, LlvmType::Ptr))
            }
            SpecDict::Super { dict: inner, class } => {
                let base = self.lower_spec_dict(inner, live_after, span)?;
                let key = self.intern_cstr(&format!("${class}"));
                let out = self.fw.fresh_reg("dict.sup");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_dict_get(ptr {}, ptr {key})",
                    base.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &base);
                Ok(LlvmVal::new(LlvmType::Ptr, out))
            }
            SpecDict::Opened { binder, field } => {
                let base = self.use_local_owned(binder, live_after, span)?;
                let bp = self.coerce(base, LlvmType::Ptr);
                let key = self.intern_cstr(field);
                let out = self.fw.fresh_reg("dict.open");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_dict_get(ptr {}, ptr {key})",
                    bp.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &bp);
                Ok(LlvmVal::new(LlvmType::Ptr, out))
            }
            SpecDict::Site { place, definition } => {
                let p = self.intern_cstr(place);
                let d = self.intern_cstr(definition);
                let out = self.fw.fresh_reg("dict.site");
                self.fw.emit(&format!(
                    "{out} = call ptr @flick_dict_site(ptr {p}, ptr {d})"
                ));
                Ok(LlvmVal::new(LlvmType::Ptr, out))
            }
            SpecDict::Structural { class, fields } => {
                self.lower_structural_runtime_dict(class, fields, live_after, span)
            }
            SpecDict::Apply { func, args } => {
                let fval = self.lower_spec_dict(func, live_after, span)?;
                let mut avals = Vec::with_capacity(args.len());
                for a in args {
                    avals.push(self.lower_spec_dict(a, live_after, span)?);
                }
                let out = lower_closure_call(self, &fval, &avals, LlvmType::Ptr);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &fval);
                Ok(out)
            }
            SpecDict::Lambda { params, body } => self.lower_dict_lambda(params, body, span),
            SpecDict::Primitive { .. } | SpecDict::Error => {
                let out = self.fw.fresh_reg("dict.empty");
                self.fw
                    .emit(&format!("{out} = call ptr @flick_dict_new(i32 0)"));
                Ok(LlvmVal::new(LlvmType::Ptr, out))
            }
        }
    }

    /// Lowers `SpecExprKind::Dictionary(fields)` into a `flick_dict_t*`.
    pub(super) fn lower_dictionary(
        &mut self,
        fields: &[(String, SpecExpr)],
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        self.rt.require_dict(self.mw);
        let cap = u32::try_from(fields.len()).unwrap_or(1);
        let d = self.fw.fresh_reg("dict.lit");
        self.fw
            .emit(&format!("{d} = call ptr @flick_dict_new(i32 {cap})"));
        self.fw
            .emit(&format!("call void @flick_dict_mark_typeclass(ptr {d})"));
        for (k, vexpr) in fields {
            let curried = curry_boxed_dict_method(vexpr);
            let v = self.lower_expr_live(&curried, live_after)?;
            let boxed = if v.ty == LlvmType::Ptr {
                v
            } else {
                emit_box_value(self.catalog, self.mw, self.rt, &mut self.fw, &v)
            };
            let kptr = self.intern_cstr(k);
            self.fw.emit(&format!(
                "call void @flick_dict_set(ptr {d}, ptr {kptr}, ptr {})",
                boxed.repr
            ));
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &boxed);
        }
        Ok(LlvmVal::new(LlvmType::Ptr, d))
    }
}
