//! C99 JSON/FLN runtime extern declarations and shared IR builder helpers.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use flick_ir::TypeRef;

use super::expr::FnLower;
use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::runtime_calls::{RuntimeEmitter, TAG_ADT, TAG_LIST};
use super::types::LlvmType;

pub(super) fn push_ascii(mw: &mut ModuleWriter, fw: &mut FuncWriter, jbuf: &str, text: &str) {
    let (g, len) = mw.intern_utf8(text.as_bytes());
    fw.emit(&format!(
        "call void @flick_jbuf_push_ascii(ptr {jbuf}, ptr {g}, i32 {len})"
    ));
}

impl RuntimeEmitter {
    #[expect(
        clippy::too_many_lines,
        reason = "static extern declaration table for C99 JSON/FLN runtime"
    )]
    pub fn require_json(&mut self, mw: &mut ModuleWriter) {
        self.require_utf16(mw);
        self.require_array(mw);
        self.usage.mark_json();
        for (sym, decl) in [
            (
                "flick_jbuf_init",
                "declare void @flick_jbuf_init(ptr, ptr, i32) nounwind",
            ),
            (
                "flick_jbuf_dispose",
                "declare void @flick_jbuf_dispose(ptr) nounwind",
            ),
            (
                "flick_jbuf_push_ascii",
                "declare void @flick_jbuf_push_ascii(ptr, ptr nocapture readonly, i32) nounwind",
            ),
            (
                "flick_jbuf_push_i64",
                "declare void @flick_jbuf_push_i64(ptr, i64) nounwind",
            ),
            (
                "flick_jbuf_push_u64",
                "declare void @flick_jbuf_push_u64(ptr, i64) nounwind",
            ),
            (
                "flick_jbuf_push_f64",
                "declare i1 @flick_jbuf_push_f64(ptr, double) nounwind",
            ),
            (
                "flick_jbuf_push_fln_f64",
                "declare i1 @flick_jbuf_push_fln_f64(ptr, double) nounwind",
            ),
            (
                "flick_jbuf_push_bool",
                "declare void @flick_jbuf_push_bool(ptr, i1) nounwind",
            ),
            (
                "flick_jbuf_push_json_str",
                "declare void @flick_jbuf_push_json_str(ptr, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_jbuf_push_fln_str",
                "declare void @flick_jbuf_push_fln_str(ptr, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_jbuf_push_utf16_raw",
                "declare void @flick_jbuf_push_utf16_raw(ptr, ptr nocapture readonly) nounwind",
            ),
            (
                "flick_jbuf_finish_utf16",
                "declare noalias ptr @flick_jbuf_finish_utf16(ptr) nounwind",
            ),
            (
                "flick_jbuf_finish_json",
                "declare noalias ptr @flick_jbuf_finish_json(ptr) nounwind",
            ),
            (
                "flick_json_parse",
                "declare noalias ptr @flick_json_parse(ptr nocapture readonly, ptr) nounwind",
            ),
            (
                "flick_json_stringify",
                "declare ptr @flick_json_stringify(ptr) nounwind",
            ),
            (
                "flick_json_root",
                "declare i32 @flick_json_root(ptr) nounwind",
            ),
            (
                "flick_json_node_kind",
                "declare i32 @flick_json_node_kind(ptr nocapture readonly, i32) nounwind willreturn",
            ),
            (
                "flick_json_node_bool",
                "declare i1 @flick_json_node_bool(ptr nocapture readonly, i32) nounwind willreturn",
            ),
            (
                "flick_json_node_f64",
                "declare double @flick_json_node_f64(ptr nocapture readonly, i32) nounwind willreturn",
            ),
            (
                "flick_json_node_i32",
                "declare i1 @flick_json_node_i32(ptr nocapture readonly, i32, ptr) nounwind willreturn",
            ),
            (
                "flick_json_node_i64",
                "declare i1 @flick_json_node_i64(ptr nocapture readonly, i32, ptr) nounwind willreturn",
            ),
            (
                "flick_json_node_utf16",
                "declare noalias ptr @flick_json_node_utf16(ptr nocapture readonly, i32) nounwind",
            ),
            (
                "flick_json_node_len",
                "declare i32 @flick_json_node_len(ptr nocapture readonly, i32) nounwind willreturn",
            ),
            (
                "flick_json_array_elem",
                "declare i32 @flick_json_array_elem(ptr nocapture readonly, i32, i32) nounwind willreturn",
            ),
            (
                "flick_json_obj_key",
                "declare i32 @flick_json_obj_key(ptr nocapture readonly, i32, i32) nounwind willreturn",
            ),
            (
                "flick_json_obj_val",
                "declare i32 @flick_json_obj_val(ptr nocapture readonly, i32, i32) nounwind willreturn",
            ),
            (
                "flick_json_key_eq_ascii",
                "declare i1 @flick_json_key_eq_ascii(ptr nocapture readonly, i32, ptr nocapture readonly, i32) nounwind willreturn",
            ),
            (
                "flick_json_obj_find_ascii",
                "declare i32 @flick_json_obj_find_ascii(ptr nocapture readonly, i32, ptr nocapture readonly, i32) nounwind willreturn",
            ),
            (
                "flick_fln_parse",
                "declare noalias ptr @flick_fln_parse(ptr nocapture readonly) nounwind",
            ),
            (
                "flick_fln_root",
                "declare i32 @flick_fln_root(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_fln_node_kind",
                "declare i32 @flick_fln_node_kind(ptr nocapture readonly, i32) nounwind willreturn",
            ),
            (
                "flick_fln_node_bool",
                "declare i1 @flick_fln_node_bool(ptr nocapture readonly, i32) nounwind willreturn",
            ),
            (
                "flick_fln_node_i64",
                "declare i64 @flick_fln_node_i64(ptr nocapture readonly, i32) nounwind willreturn",
            ),
            (
                "flick_fln_node_f64",
                "declare double @flick_fln_node_f64(ptr nocapture readonly, i32) nounwind willreturn",
            ),
            (
                "flick_fln_node_utf16",
                "declare noalias ptr @flick_fln_node_utf16(ptr nocapture readonly, i32) nounwind",
            ),
            (
                "flick_fln_node_len",
                "declare i32 @flick_fln_node_len(ptr nocapture readonly, i32) nounwind willreturn",
            ),
            (
                "flick_fln_child",
                "declare i32 @flick_fln_child(ptr nocapture readonly, i32, i32) nounwind willreturn",
            ),
            (
                "flick_fln_rec_key",
                "declare i32 @flick_fln_rec_key(ptr nocapture readonly, i32, i32) nounwind willreturn",
            ),
            (
                "flick_fln_rec_val",
                "declare i32 @flick_fln_rec_val(ptr nocapture readonly, i32, i32) nounwind willreturn",
            ),
            (
                "flick_fln_key_eq_ascii",
                "declare i1 @flick_fln_key_eq_ascii(ptr nocapture readonly, i32, ptr nocapture readonly, i32) nounwind willreturn",
            ),
            (
                "flick_fln_con_eq_ascii",
                "declare i1 @flick_fln_con_eq_ascii(ptr nocapture readonly, i32, ptr nocapture readonly, i32) nounwind willreturn",
            ),
        ] {
            mw.declare_extern(sym, decl);
        }
    }
}

impl FnLower<'_> {
    /// Constructs `Result.Ok(payload)` or `Result.Err(payload)` matching `ret_ty`'s ABI.
    pub(super) fn emit_schema_result(
        &mut self,
        is_ok: bool,
        payload: LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        let name = if is_ok { "Ok" } else { "Err" };
        let fallback = u32::from(is_ok);
        self.emit_result_ctor(name, fallback, payload, ret_ty)
    }

    /// Constructs a `SchemaError [{ message; path }]` object from dynamic strings.
    pub(super) fn emit_schema_error_obj_vals(
        &mut self,
        msg_str: LlvmVal,
        path_str: LlvmVal,
    ) -> LlvmVal {
        self.rt.require_array(self.mw);
        let str_ty = TypeRef::new(flick_ir::IrType::Named {
            module: "Prelude".into(),
            name: "String".into(),
            args: Vec::new(),
        });
        let issue_ty = TypeRef::new(flick_ir::IrType::Record {
            fields: vec![("message".into(), str_ty.clone()), ("path".into(), str_ty)],
            tail: None,
        });
        let (elem_ty, elem_size, elem_kind) = super::collections::collection_elem_layout(
            self.program,
            self.catalog,
            Some(&issue_ty),
            self.rt.profile.pointer_bits,
        );
        let list = super::collections_agg::emit_array_new_layout(
            self.catalog,
            self.mw,
            self.rt,
            &mut self.fw,
            "1",
            "1",
            elem_ty,
            elem_size,
            elem_kind,
            TAG_LIST,
            "se.list",
        );
        if let LlvmType::Agg(agg_id) = elem_ty {
            let issue_val = super::unboxed::emit_construct_unboxed(
                self.catalog,
                &mut self.fw,
                agg_id,
                0,
                &[msg_str, path_str],
            );
            let data = self.fw.fresh_reg("se.data");
            self.fw
                .emit(&format!("{data} = call ptr @flick_array_data(ptr {list})"));
            super::collections::emit_raw_data_store(
                self,
                &data,
                &LlvmVal::new(LlvmType::I32, "0"),
                &issue_val,
                elem_size,
            );
        } else {
            let issue_obj = self.rt.emit_heap_aggregate(
                self.mw,
                &mut self.fw,
                self.catalog,
                TAG_ADT,
                0,
                &[msg_str, path_str],
            );
            self.fw.emit(&format!(
                "call void @flick_array_store_ptr(ptr {list}, i32 0, ptr {})",
                issue_obj.repr
            ));
        }
        let se_tag = self
            .registry
            .lookup("Prelude", "SchemaError")
            .map_or(0x10000, |c| c.tag);
        self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            se_tag,
            &[LlvmVal::new(LlvmType::Ptr, list)],
        )
    }

    /// Constructs a `SchemaError [{ message; path }]` object.
    pub(super) fn emit_schema_error_obj(&mut self, msg_str: LlvmVal, path: &str) -> LlvmVal {
        let path_str = self.rt.emit_utf16_literal(self.mw, &mut self.fw, path);
        self.emit_schema_error_obj_vals(msg_str, path_str)
    }

    /// Constructs `Result.Err (SchemaError [{ message; path }])` from dynamic strings.
    pub(super) fn emit_schema_error_result_vals(
        &mut self,
        msg_str: LlvmVal,
        path_str: LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        let se_obj = self.emit_schema_error_obj_vals(msg_str, path_str);
        self.emit_schema_result(false, se_obj, ret_ty)
    }

    /// Constructs `Result.Err (SchemaError [{ message; path }])`.
    pub(super) fn emit_schema_error_result(
        &mut self,
        msg_str: LlvmVal,
        path: &str,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        let se_obj = self.emit_schema_error_obj(msg_str, path);
        self.emit_schema_result(false, se_obj, ret_ty)
    }

    #[expect(dead_code, reason = "kept for static fast-path codec emission")]
    fn emit_static_json_codec_global(
        &mut self,
        plan: &super::schema_plan::NativeSchemaPlan,
    ) -> LlvmVal {
        self.rt.require_rc(self.mw);
        self.rt.require_json(self.mw);
        let enc_box =
            super::schema_json_enc::ensure_json_encoder_boxed(self.catalog, self.mw, self.rt, plan);
        let dec_box =
            super::schema_json_dec::ensure_json_decoder_boxed(self.catalog, self.mw, self.rt, plan);
        let sym = format!("__flick_jcodec_{}", plan.short_hash());
        if self.mw.emitted_helpers.insert(sym.clone()) {
            let sz = self.rt.profile.header_bytes() + 24;
            let _ = writeln!(
                self.mw.globals,
                "@{sym} = internal constant {{ %flick_header, i32, ptr, ptr }} {{ %flick_header {{ i32 -1, i16 {TAG_ADT}, i16 1, i32 {sz}, i32 0, ptr null }}, i32 0, ptr @{enc_box}, ptr @{dec_box} }}"
            );
        }
        LlvmVal::new(LlvmType::Ptr, format!("@{sym}"))
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "option encoder supports unboxed OptionTag and boxed Ptr"
)]
pub(super) fn emit_json_enc_option(
    catalog: &super::unboxed::UnboxedCatalog,
    mw: &mut super::ir_writer::ModuleWriter,
    rt: &mut super::runtime_calls::RuntimeEmitter,
    fw: &mut super::ir_writer::FuncWriter,
    inner: &super::schema_plan::NativeSchemaPlan,
    inner_ty: LlvmType,
    opt_ty: LlvmType,
    val: &LlvmVal,
    jbuf: &str,
    tagged: bool,
    rec_fns: &BTreeMap<String, String>,
) -> String {
    let l_some = fw.fresh_label("jo.some");
    let l_null = fw.fresh_label("jo.null");
    let l_end = fw.fresh_label("jo.end");
    let ok_slot = fw.fresh_reg("jo.ok");
    fw.emit_alloca(&ok_slot, "i1");
    fw.emit(&format!("store i1 true, ptr {ok_slot}"));
    let (is_some, payload) = if let LlvmType::Agg(id) = val.ty {
        let flag = fw.fresh_reg("jo.flg");
        let pay = fw.fresh_reg("jo.pay");
        fw.emit(&format!(
            "{flag} = extractvalue {} {}, 0",
            val.ty.ir_name(),
            val.repr
        ));
        fw.emit(&format!(
            "{pay} = extractvalue {} {}, 1",
            val.ty.ir_name(),
            val.repr
        ));
        let pty = match &catalog.get(id).kind {
            super::unboxed::AggKind::OptionTag { payload_ty, .. } => *payload_ty,
            _ => inner_ty,
        };
        (flag, Some(LlvmVal::new(pty, pay)))
    } else {
        let _ = opt_ty;
        let tag = rt.emit_load_ctor_tag(fw, val);
        let flg = fw.fresh_reg("jo.flg");
        fw.emit(&format!("{flg} = icmp eq i32 {}, 1", tag.repr));
        (flg, None)
    };
    fw.emit_term(&format!(
        "br i1 {is_some}, label %{l_some}, label %{l_null}"
    ));
    fw.start_block(&l_some);
    let (pv, rel_pv) = if let Some(v) = payload {
        (v, false)
    } else {
        let raw = rt.emit_load_aggregate_field(fw, catalog, val, &[LlvmType::Ptr], 0);
        if inner_ty == LlvmType::Ptr {
            (raw, false)
        } else {
            (
                super::unboxed::emit_unbox_value(catalog, mw, rt, fw, &raw, inner_ty, false),
                true,
            )
        }
    };
    if tagged {
        push_ascii(mw, fw, jbuf, "{\"_tag\":\"Some\",\"value\":");
    }
    let sok =
        super::schema_json_enc::emit_json_enc_body(catalog, mw, rt, fw, inner, &pv, jbuf, rec_fns);
    if tagged {
        push_ascii(mw, fw, jbuf, "}");
    }
    if rel_pv && catalog.is_managed(pv.ty) {
        super::ownership::emit_release_val(catalog, mw, rt, fw, &pv);
    }
    fw.emit(&format!("store i1 {sok}, ptr {ok_slot}"));
    fw.emit_term(&format!("br label %{l_end}"));
    fw.start_block(&l_null);
    push_ascii(
        mw,
        fw,
        jbuf,
        if tagged {
            "{\"_tag\":\"None\"}"
        } else {
            "null"
        },
    );
    fw.emit_term(&format!("br label %{l_end}"));
    fw.start_block(&l_end);
    let out = fw.fresh_reg("jo.res");
    fw.emit(&format!("{out} = load i1, ptr {ok_slot}"));
    out
}
