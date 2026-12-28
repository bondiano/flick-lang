//! Monomorphized flat-arena JSON decoder emission for `flick/native`.

use std::fmt::Write as _;

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::ownership::{emit_release_val, emit_retain_val};
use super::runtime_calls::{RuntimeEmitter, TAG_ADT};
use super::schema_dec_common::{SchemaDecOps, emit_dec_list, emit_dec_record, emit_dec_tuple};
use super::schema_plan::NativeSchemaPlan;
use super::types::LlvmType;
use super::unboxed::{UnboxedCatalog, emit_construct_unboxed};

const JK_NULL: i32 = 0;
const JK_BOOL: i32 = 1;
const JK_NUMBER: i32 = 2;
const JK_STRING: i32 = 3;
const JK_ARRAY: i32 = 4;
const JK_OBJECT: i32 = 5;

const JSON_DEC_OPS: SchemaDecOps = SchemaDecOps {
    prefix: "jd",
    kind_list: JK_ARRAY,
    kind_record: JK_OBJECT,
    kind_tuple: JK_ARRAY,
    fn_node_len: "flick_json_node_len",
    fn_elem: "flick_json_array_elem",
    fn_rec_key: "flick_json_obj_key",
    fn_rec_val: "flick_json_obj_val",
    fn_key_eq: "flick_json_key_eq_ascii",
};

pub(super) fn ensure_json_decoder(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    plan: &NativeSchemaPlan,
) -> String {
    let name = format!("__flick_json_dec_{}", plan.short_hash());
    if !mw.emitted_helpers.insert(name.clone()) {
        return name;
    }
    let mut fw = FuncWriter::new();
    fw.start_block("entry");
    emit_json_dec_body(catalog, mw, rt, &mut fw, plan, "%doc", "%node", "%out");
    let mut def = String::new();
    let _ = writeln!(
        def,
        "define internal i1 @{name}(ptr %doc, i32 %node, ptr %out) nounwind {{\n{}}}",
        fw.buf
    );
    mw.push_function(&def);
    name
}

#[expect(
    clippy::too_many_lines,
    clippy::too_many_arguments,
    reason = "emits monomorphized flat-arena JSON decoder over NativeSchemaPlan"
)]
fn emit_json_dec_body(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    plan: &NativeSchemaPlan,
    doc: &str,
    node: &str,
    out: &str,
) {
    let kind = fw.fresh_reg("jdk");
    fw.emit(&format!(
        "{kind} = call i32 @flick_json_node_kind(ptr {doc}, i32 {node})"
    ));
    match plan {
        NativeSchemaPlan::Unit => {
            let ok = fw.fresh_reg("jdu");
            fw.emit(&format!("{ok} = icmp eq i32 {kind}, {JK_NULL}"));
            fw.emit(&format!("store i32 0, ptr {out}"));
            fw.emit_term(&format!("ret i1 {ok}"));
        }
        NativeSchemaPlan::Bool => {
            let ok = fw.fresh_reg("jdb.k");
            let l_ok = fw.fresh_label("jdb.ok");
            let l_bad = fw.fresh_label("jdb.bad");
            fw.emit(&format!("{ok} = icmp eq i32 {kind}, {JK_BOOL}"));
            fw.emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_bad}"));
            fw.start_block(&l_ok);
            let b = fw.fresh_reg("jdb.v");
            fw.emit(&format!(
                "{b} = call i1 @flick_json_node_bool(ptr {doc}, i32 {node})"
            ));
            fw.emit(&format!("store i1 {b}, ptr {out}"));
            fw.emit_term("ret i1 true");
            fw.start_block(&l_bad);
            fw.emit_term("ret i1 false");
        }
        NativeSchemaPlan::Int => {
            let ok = fw.fresh_reg("jdi.ok");
            fw.emit(&format!(
                "{ok} = call i1 @flick_json_node_i32(ptr {doc}, i32 {node}, ptr {out})"
            ));
            fw.emit_term(&format!("ret i1 {ok}"));
        }
        NativeSchemaPlan::Int8
        | NativeSchemaPlan::Int16
        | NativeSchemaPlan::Int64
        | NativeSchemaPlan::UInt8
        | NativeSchemaPlan::UInt16
        | NativeSchemaPlan::UInt32
        | NativeSchemaPlan::UInt64 => {
            let tmp = fw.fresh_reg("jdi64");
            fw.emit_alloca(&tmp, "i64");
            let ok = fw.fresh_reg("jdi64.ok");
            fw.emit(&format!(
                "{ok} = call i1 @flick_json_node_i64(ptr {doc}, i32 {node}, ptr {tmp})"
            ));
            let l_ok = fw.fresh_label("jdi64.ok");
            let l_bad = fw.fresh_label("jdi64.bad");
            fw.emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_bad}"));
            fw.start_block(&l_ok);
            let v64 = fw.fresh_reg("jdi64.v");
            fw.emit(&format!("{v64} = load i64, ptr {tmp}"));
            let lt = plan.llvm_type();
            if lt == LlvmType::I64 {
                fw.emit(&format!("store i64 {v64}, ptr {out}"));
            } else {
                let tr = fw.fresh_reg("jdi.tr");
                fw.emit(&format!("{tr} = trunc i64 {v64} to {}", lt.ir_name()));
                fw.emit(&format!("store {} {tr}, ptr {out}", lt.ir_name()));
            }
            fw.emit_term("ret i1 true");
            fw.start_block(&l_bad);
            fw.emit_term("ret i1 false");
        }
        NativeSchemaPlan::Float | NativeSchemaPlan::Float32 => {
            let ok = fw.fresh_reg("jdf.k");
            let l_ok = fw.fresh_label("jdf.ok");
            let l_bad = fw.fresh_label("jdf.bad");
            fw.emit(&format!("{ok} = icmp eq i32 {kind}, {JK_NUMBER}"));
            fw.emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_bad}"));
            fw.start_block(&l_ok);
            let d = fw.fresh_reg("jdf.v");
            fw.emit(&format!(
                "{d} = call double @flick_json_node_f64(ptr {doc}, i32 {node})"
            ));
            if matches!(plan, NativeSchemaPlan::Float32) {
                let f = fw.fresh_reg("jdf.f32");
                fw.emit(&format!("{f} = fptrunc double {d} to float"));
                fw.emit(&format!("store float {f}, ptr {out}"));
            } else {
                fw.emit(&format!("store double {d}, ptr {out}"));
            }
            fw.emit_term("ret i1 true");
            fw.start_block(&l_bad);
            fw.emit_term("ret i1 false");
        }
        NativeSchemaPlan::String => {
            let ok = fw.fresh_reg("jds.k");
            let l_ok = fw.fresh_label("jds.ok");
            let l_bad = fw.fresh_label("jds.bad");
            fw.emit(&format!("{ok} = icmp eq i32 {kind}, {JK_STRING}"));
            fw.emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_bad}"));
            fw.start_block(&l_ok);
            let s = fw.fresh_reg("jds.v");
            fw.emit(&format!(
                "{s} = call ptr @flick_json_node_utf16(ptr {doc}, i32 {node})"
            ));
            fw.emit(&format!("store ptr {s}, ptr {out}"));
            fw.emit_term("ret i1 true");
            fw.start_block(&l_bad);
            fw.emit_term("ret i1 false");
        }
        NativeSchemaPlan::BigInt => {
            rt.require_bigint(mw);
            let ok = fw.fresh_reg("jdbi.k");
            let l_ok = fw.fresh_label("jdbi.ok");
            let l_bad = fw.fresh_label("jdbi.bad");
            fw.emit(&format!("{ok} = icmp eq i32 {kind}, {JK_STRING}"));
            fw.emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_bad}"));
            fw.start_block(&l_ok);
            let s = fw.fresh_reg("jdbi.s");
            let bi = fw.fresh_reg("jdbi.b");
            let nn = fw.fresh_reg("jdbi.nn");
            fw.emit(&format!(
                "{s} = call ptr @flick_json_node_utf16(ptr {doc}, i32 {node})"
            ));
            fw.emit(&format!(
                "{bi} = call ptr @flick_bigint_parse_utf16(ptr {s})"
            ));
            emit_release_val(catalog, mw, rt, fw, &LlvmVal::new(LlvmType::Ptr, s));
            fw.emit(&format!("{nn} = icmp ne ptr {bi}, null"));
            fw.emit(&format!("store ptr {bi}, ptr {out}"));
            fw.emit_term(&format!("ret i1 {nn}"));
            fw.start_block(&l_bad);
            fw.emit_term("ret i1 false");
        }
        NativeSchemaPlan::Unknown => {
            emit_retain_val(catalog, mw, rt, fw, &LlvmVal::new(LlvmType::Ptr, doc));
            fw.emit(&format!("store ptr {doc}, ptr {out}"));
            fw.emit_term("ret i1 true");
        }
        NativeSchemaPlan::List {
            elem,
            elem_ty,
            elem_storage,
            elem_size,
            elem_kind,
        } => {
            let efn = ensure_json_decoder(catalog, mw, rt, elem);
            emit_dec_list(
                catalog,
                mw,
                rt,
                fw,
                &JSON_DEC_OPS,
                &efn,
                *elem_ty,
                *elem_storage,
                *elem_size,
                *elem_kind,
                doc,
                node,
                &kind,
                out,
            );
        }
        NativeSchemaPlan::Option {
            inner,
            inner_ty,
            opt_ty,
        } => {
            let ifn = ensure_json_decoder(catalog, mw, rt, inner);
            let is_null = fw.fresh_reg("jdo.null");
            let l_null = fw.fresh_label("jdo.null");
            let l_some = fw.fresh_label("jdo.some");
            fw.emit(&format!("{is_null} = icmp eq i32 {kind}, {JK_NULL}"));
            fw.emit_term(&format!(
                "br i1 {is_null}, label %{l_null}, label %{l_some}"
            ));
            fw.start_block(&l_null);
            let nv = match *opt_ty {
                LlvmType::Agg(id) => emit_construct_unboxed(catalog, fw, id, 0, &[]),
                _ => rt.emit_heap_aggregate(mw, fw, catalog, TAG_ADT, 0, &[]),
            };
            fw.emit(&format!(
                "store {} {}, ptr {out}",
                opt_ty.ir_name(),
                nv.repr
            ));
            fw.emit_term("ret i1 true");
            fw.start_block(&l_some);
            let isl = fw.fresh_reg("jdo.is");
            fw.emit_alloca(&isl, &inner_ty.ir_name());
            let iok = fw.fresh_reg("jdo.ok");
            fw.emit(&format!(
                "{iok} = call i1 @{ifn}(ptr {doc}, i32 {node}, ptr {isl})"
            ));
            let l_ok = fw.fresh_label("jdo.ok");
            let l_bad = fw.fresh_label("jdo.bad");
            fw.emit_term(&format!("br i1 {iok}, label %{l_ok}, label %{l_bad}"));
            fw.start_block(&l_ok);
            let iv = fw.fresh_reg("jdo.iv");
            fw.emit(&format!("{iv} = load {}, ptr {isl}", inner_ty.ir_name()));
            let ival = LlvmVal::new(*inner_ty, iv);
            let sv = match *opt_ty {
                LlvmType::Agg(id) => emit_construct_unboxed(catalog, fw, id, 1, &[ival]),
                _ => rt.emit_heap_aggregate(mw, fw, catalog, TAG_ADT, 1, &[ival]),
            };
            fw.emit(&format!(
                "store {} {}, ptr {out}",
                opt_ty.ir_name(),
                sv.repr
            ));
            fw.emit_term("ret i1 true");
            fw.start_block(&l_bad);
            fw.emit_term("ret i1 false");
        }
        NativeSchemaPlan::Record { fields, rec_ty } => {
            let fns: Vec<String> = fields
                .iter()
                .map(|(_, fp, _)| ensure_json_decoder(catalog, mw, rt, fp))
                .collect();
            emit_dec_record(
                catalog,
                mw,
                rt,
                fw,
                &JSON_DEC_OPS,
                fields,
                &fns,
                *rec_ty,
                doc,
                node,
                &kind,
                out,
            );
        }
        NativeSchemaPlan::Tuple { items, tup_ty } => {
            let fns: Vec<String> = items
                .iter()
                .map(|(p, _)| ensure_json_decoder(catalog, mw, rt, p))
                .collect();
            emit_dec_tuple(
                catalog,
                mw,
                rt,
                fw,
                &JSON_DEC_OPS,
                items,
                &fns,
                *tup_ty,
                doc,
                node,
                &kind,
                out,
            );
        }
        NativeSchemaPlan::Adt {
            variants,
            adt_ty,
            is_enum,
        } => {
            super::schema_json_adt::emit_json_dec_adt(
                catalog, mw, rt, fw, variants, *adt_ty, *is_enum, doc, node, &kind, out,
            );
        }
        NativeSchemaPlan::Result { .. } => fw.emit_term("ret i1 false"),
    }
}
