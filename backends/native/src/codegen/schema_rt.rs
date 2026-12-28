//! C99 JSON/FLN runtime extern declarations and shared IR builder helpers.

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

    /// Constructs a `SchemaError [{ message; path }]` object.
    pub(super) fn emit_schema_error_obj(&mut self, msg_str: LlvmVal, path: &str) -> LlvmVal {
        self.rt.require_array(self.mw);
        let path_str = self.rt.emit_utf16_literal(self.mw, &mut self.fw, path);
        let issue_obj = self.rt.emit_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            TAG_ADT,
            0,
            &[msg_str, path_str],
        );
        let ptr_sz = if self.rt.profile.pointer_bits == 32 {
            4
        } else {
            8
        };
        let list = self.fw.fresh_reg("se.list");
        self.fw.emit(&format!(
            "{list} = call ptr @flick_array_new(i32 1, i32 1, i32 {ptr_sz}, i32 1, i16 {TAG_LIST})"
        ));
        self.fw.emit(&format!(
            "call void @flick_array_store_ptr(ptr {list}, i32 0, ptr {})",
            issue_obj.repr
        ));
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
}
