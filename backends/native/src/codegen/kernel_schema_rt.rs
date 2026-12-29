//! Runtime `Schema` / `Codec` extern declarations, `schemaCase` lowering, and
//! boxed unary closure / list-pack helpers for `flick/native`.

use std::collections::BTreeSet;
use std::mem;
use std::slice;

use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecPat, SpecStmt, SpecializedProgram,
};
use flick_ir::{Constructor, IrType, TypeRef};

use super::CodegenError;
use super::closure::lower_closure_call;
use super::collections::collection_elem_layout;
use super::expr::FnLower;
use super::ir_writer::ModuleWriter;
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::runtime_calls::RuntimeEmitter;
use super::types::LlvmType;

impl RuntimeEmitter {
    #[expect(
        clippy::too_many_lines,
        reason = "extern declaration manifest for runtime Schema/Codec APIs"
    )]
    pub fn require_schema_rt(&mut self, mw: &mut ModuleWriter) {
        self.require_json(mw);
        self.require_dict(mw);
        self.require_bigint(mw);
        for (sym, decl) in [
            (
                "flick_schema_prim",
                "declare ptr @flick_schema_prim(i32) nounwind",
            ),
            (
                "flick_schema_unary",
                "declare ptr @flick_schema_unary(i32, ptr) nounwind",
            ),
            (
                "flick_schema_list",
                "declare ptr @flick_schema_list(ptr, ptr) nounwind",
            ),
            (
                "flick_schema_chunk",
                "declare ptr @flick_schema_chunk(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_schema_from_codec",
                "declare ptr @flick_schema_from_codec(ptr) nounwind",
            ),
            (
                "flick_schema_result",
                "declare ptr @flick_schema_result(ptr, ptr) nounwind",
            ),
            (
                "flick_schema_field",
                "declare ptr @flick_schema_field(ptr, ptr) nounwind",
            ),
            (
                "flick_schema_record",
                "declare ptr @flick_schema_record(ptr) nounwind",
            ),
            (
                "flick_schema_tuple",
                "declare ptr @flick_schema_tuple(ptr) nounwind",
            ),
            (
                "flick_schema_case",
                "declare ptr @flick_schema_case(ptr, i32, i8, ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_schema_adt",
                "declare ptr @flick_schema_adt(ptr, ptr) nounwind",
            ),
            (
                "flick_schema_lazy",
                "declare ptr @flick_schema_lazy(ptr, ptr) nounwind",
            ),
            (
                "flick_schema_recursive",
                "declare ptr @flick_schema_recursive(ptr, ptr) nounwind",
            ),
            (
                "flick_schema_literals",
                "declare ptr @flick_schema_literals(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_schema_enum_tags",
                "declare ptr @flick_schema_enum_tags(ptr, ptr) nounwind",
            ),
            (
                "flick_schema_refined",
                "declare ptr @flick_schema_refined(ptr, ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_schema_with_gen",
                "declare ptr @flick_schema_with_gen(ptr, ptr) nounwind",
            ),
            (
                "flick_schema_validate",
                "declare i1 @flick_schema_validate(ptr, ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_codec_json_schema_export",
                "declare ptr @flick_codec_json_schema_export(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_codec_of_schema_json",
                "declare ptr @flick_codec_of_schema_json(ptr, ptr) nounwind",
            ),
            (
                "flick_codec_of_schema_fln",
                "declare ptr @flick_codec_of_schema_fln(ptr) nounwind",
            ),
            (
                "flick_codec_json_raw",
                "declare ptr @flick_codec_json_raw() nounwind",
            ),
            (
                "flick_codec_prim_json",
                "declare ptr @flick_codec_prim_json(i32) nounwind",
            ),
            (
                "flick_codec_list",
                "declare ptr @flick_codec_list(ptr) nounwind",
            ),
            (
                "flick_codec_bool",
                "declare ptr @flick_codec_bool() nounwind",
            ),
            (
                "flick_codec_tagged_option",
                "declare ptr @flick_codec_tagged_option(ptr) nounwind",
            ),
            (
                "flick_codec_option_null",
                "declare ptr @flick_codec_option_null(ptr, i32) nounwind",
            ),
            (
                "flick_codec_ignore_extra",
                "declare ptr @flick_codec_ignore_extra(ptr) nounwind",
            ),
            (
                "flick_codec_transform",
                "declare ptr @flick_codec_transform(ptr, ptr, ptr, i32) nounwind",
            ),
            (
                "flick_codec_check",
                "declare ptr @flick_codec_check(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_codec_dsl_field",
                "declare ptr @flick_codec_dsl_field(ptr, ptr, i32) nounwind",
            ),
            (
                "flick_codec_dsl_on_missing",
                "declare ptr @flick_codec_dsl_on_missing(ptr, ptr) nounwind",
            ),
            (
                "flick_codec_fields_empty",
                "declare ptr @flick_codec_fields_empty() nounwind",
            ),
            (
                "flick_codec_fields_push",
                "declare ptr @flick_codec_fields_push(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_codec_record",
                "declare ptr @flick_codec_record(ptr, ptr, ptr) nounwind",
            ),
            (
                "flick_codec_rt_encode_json",
                "declare i1 @flick_codec_rt_encode_json(ptr, ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_codec_rt_decode_json",
                "declare i1 @flick_codec_rt_decode_json(ptr, ptr, i32, ptr, ptr, ptr)",
            ),
            (
                "flick_codec_rt_encode_fln",
                "declare i1 @flick_codec_rt_encode_fln(ptr, ptr, ptr, ptr, ptr, ptr)",
            ),
            (
                "flick_codec_rt_decode_fln",
                "declare i1 @flick_codec_rt_decode_fln(ptr, ptr, ptr, ptr, ptr, ptr)",
            ),
        ] {
            mw.declare_extern(sym, decl);
        }
    }
}

fn peel_ctor<'a>(
    mut e: &'a SpecExpr,
    spec: &'a SpecializedProgram,
    env: &[(&'a str, &'a SpecExpr)],
    depth: u8,
) -> Option<&'a Constructor> {
    if depth > 12 {
        return None;
    }
    loop {
        match &e.kind {
            SpecExprKind::Construct { ctor, .. } => return Some(ctor),
            SpecExprKind::Box { expr, .. }
            | SpecExprKind::Unbox { expr, .. }
            | SpecExprKind::Lift(expr, _)
            | SpecExprKind::Dicts(expr, _)
            | SpecExprKind::Lambda { body: expr, .. }
            | SpecExprKind::Abstract(_, expr)
            | SpecExprKind::App { func: expr, .. } => e = expr,
            SpecExprKind::Block(stmts, tail) => {
                let mut next_env = env.to_vec();
                for s in stmts {
                    if let SpecStmt::Let {
                        pat: SpecPat::Bind(n),
                        value,
                        ..
                    } = s
                    {
                        next_env.push((n.as_str(), value));
                    }
                }
                return peel_ctor(tail, spec, &next_env, depth + 1);
            }
            SpecExprKind::Local(name) => {
                let bound = env
                    .iter()
                    .rev()
                    .find_map(|(n, v)| (*n == name).then_some(*v))?;
                return peel_ctor(bound, spec, env, depth + 1);
            }
            SpecExprKind::CallDirect { target, .. } | SpecExprKind::CallFallback { target, .. } => {
                let d = spec.definitions.get(target)?;
                return peel_ctor(&d.body, spec, &[], depth + 1);
            }
            _ => return None,
        }
    }
}

impl FnLower<'_> {
    /// Intercepts `Schema.unsafe_case C [items]` before evaluating `C`.
    pub(super) fn try_lower_borrowed_schema_case(
        &mut self,
        fname: &str,
        args: &[&SpecExpr],
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if fname != "schemaCase" || args.len() != 2 {
            return Ok(None);
        }
        let Some(ctor) = peel_ctor(args[0], self.specialized, &[], 0).cloned() else {
            return Ok(None);
        };
        self.rt.require_schema_rt(self.mw);
        let items = self.lower_expr_live(args[1], live_after)?;
        let items_p = self.coerce(items, LlvmType::Ptr);
        let info = self.registry.lookup(&ctor.module, &ctor.name).cloned();
        let (tag, is_enum) = info.as_ref().map_or((0u32, false), |i| (i.tag, i.is_enum));
        let (build_sym, ext_sym) = self.emit_ctor_schema_bridges(&ctor, tag, is_enum);
        let nm = self
            .rt
            .emit_utf16_literal(self.mw, &mut self.fw, &ctor.name);
        let out = self.fw.fresh_reg("scase");
        let en_i8 = u8::from(is_enum);
        self.fw.emit(&format!(
            "{out} = call ptr @flick_schema_case(ptr {}, i32 {tag}, i8 {en_i8}, ptr {}, ptr @{build_sym}, ptr @{ext_sym})",
            nm.repr, items_p.repr
        ));
        Ok(Some(LlvmVal::new(LlvmType::Ptr, out)))
    }

    /// Wraps any unary Flick closure `P -> R` into canonical boxed `(ptr, ptr) -> ptr`.
    pub(super) fn box_schema_unary_cl(&mut self, cl: &LlvmVal, ty: Option<&TypeRef>) -> LlvmVal {
        let Some(ty) = ty else {
            return self.coerce(cl.clone(), LlvmType::Ptr);
        };
        let mut cur = ty;
        while let IrType::Forall { body, .. } = &**cur {
            cur = body;
        }
        let IrType::Fun { param, result, .. } = &**cur else {
            return self.coerce(cl.clone(), LlvmType::Ptr);
        };
        let pty = self.catalog.resolve_type(self.program, param);
        let rty = self.catalog.resolve_type(self.program, result);
        let cl_p = self.coerce(cl.clone(), LlvmType::Ptr);
        let sym = self.fresh_tramp_name("sch_cl", "<schema:cl>");
        let saved_fw = mem::take(&mut self.fw);
        self.fw.start_block("entry");
        let env = LlvmVal::new(LlvmType::Ptr, "%cl");
        let inner = self.rt.emit_load_aggregate_field(
            &mut self.fw,
            self.catalog,
            &env,
            &[LlvmType::Ptr, LlvmType::Ptr],
            1,
        );
        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &inner);
        let arg = self.emit_unbox_large_agg_if_needed(LlvmVal::new(LlvmType::Ptr, "%arg"), param);
        let coerced_arg = self.coerce(arg, pty);
        let res = lower_closure_call(self, &inner, &[coerced_arg], rty);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &inner);
        let boxed = self.emit_box_large_agg_if_needed(res, Some(result));
        self.fw.emit_term(&format!("ret ptr {}", boxed.repr));
        let body_buf = mem::replace(&mut self.fw, saved_fw).into_body();
        self.mw.push_function(&format!(
            "define internal ptr @{sym}(ptr %cl, ptr %arg) {{\n{body_buf}}}"
        ));
        let entry = LlvmVal::new(LlvmType::Ptr, format!("@{sym}"));
        self.rt.emit_closure_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            &entry,
            slice::from_ref(&cl_p),
        )
    }

    pub(super) fn emit_list_pack_fn(&mut self, elem_ref: &TypeRef) -> Option<String> {
        let (_, _, elem_kind) = collection_elem_layout(
            self.program,
            self.catalog,
            Some(elem_ref),
            self.rt.profile.pointer_bits,
        );
        if elem_kind == 1 {
            return None;
        }
        let sym = self.fresh_tramp_name("lpack", "<schema:lpack>");
        let saved_fw = mem::take(&mut self.fw);
        self.fw.start_block("entry");
        let out = self.emit_unbox_list_if_needed(LlvmVal::new(LlvmType::Ptr, "%arr"), elem_ref);
        self.fw.emit_term(&format!("ret ptr {}", out.repr));
        let body_buf = mem::replace(&mut self.fw, saved_fw).into_body();
        self.mw.push_function(&format!(
            "define internal ptr @{sym}(ptr %arr) {{\n{body_buf}}}"
        ));
        Some(sym)
    }
}
