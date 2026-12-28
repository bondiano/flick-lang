//! Monomorphized flat-arena canonical FLN decoder emission for `flick/native`.

use std::fmt::Write as _;

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::runtime_calls::{RuntimeEmitter, TAG_ADT};
use super::schema_dec_common::{SchemaDecOps, emit_dec_list, emit_dec_record, emit_dec_tuple};
use super::schema_plan::NativeSchemaPlan;
use super::types::LlvmType;
use super::unboxed::{UnboxedCatalog, emit_construct_unboxed};

const FK_UNIT: i32 = 0;
const FK_BOOL: i32 = 1;
const FK_INT: i32 = 2;
const FK_FLOAT: i32 = 3;
const FK_STRING: i32 = 4;
const FK_LIST: i32 = 5;
const FK_TUPLE: i32 = 6;
const FK_RECORD: i32 = 7;
const FK_CON: i32 = 8;

const FLN_DEC_OPS: SchemaDecOps = SchemaDecOps {
    prefix: "fd",
    kind_list: FK_LIST,
    kind_record: FK_RECORD,
    kind_tuple: FK_TUPLE,
    fn_node_len: "flick_fln_node_len",
    fn_elem: "flick_fln_child",
    fn_rec_key: "flick_fln_rec_key",
    fn_rec_val: "flick_fln_rec_val",
    fn_key_eq: "flick_fln_key_eq_ascii",
};

pub(super) fn ensure_fln_fast_dec(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    plan: &NativeSchemaPlan,
) -> String {
    let name = format!("__flick_fln_dec_{}", plan.short_hash());
    if !mw.emitted_helpers.insert(name.clone()) {
        return name;
    }
    let mut fw = FuncWriter::new();
    fw.start_block("entry");
    emit_fln_dec_body(catalog, mw, rt, &mut fw, plan, "%doc", "%node", "%out");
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
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "fast flat-arena canonical FLN decoder"
)]
fn emit_fln_dec_body(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    plan: &NativeSchemaPlan,
    doc: &str,
    node: &str,
    out: &str,
) {
    let kind = fw.fresh_reg("fdk");
    fw.emit(&format!(
        "{kind} = call i32 @flick_fln_node_kind(ptr {doc}, i32 {node})"
    ));
    match plan {
        NativeSchemaPlan::Unit => {
            let ok = fw.fresh_reg("fdu");
            fw.emit(&format!("{ok} = icmp eq i32 {kind}, {FK_UNIT}"));
            fw.emit(&format!("store i32 0, ptr {out}"));
            fw.emit_term(&format!("ret i1 {ok}"));
        }
        NativeSchemaPlan::Bool => {
            let ok = fw.fresh_reg("fdb.k");
            let l_ok = fw.fresh_label("fdb.ok");
            let l_bad = fw.fresh_label("fdb.bad");
            fw.emit(&format!("{ok} = icmp eq i32 {kind}, {FK_BOOL}"));
            fw.emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_bad}"));
            fw.start_block(&l_ok);
            let b = fw.fresh_reg("fdb.v");
            fw.emit(&format!(
                "{b} = call i1 @flick_fln_node_bool(ptr {doc}, i32 {node})"
            ));
            fw.emit(&format!("store i1 {b}, ptr {out}"));
            fw.emit_term("ret i1 true");
            fw.start_block(&l_bad);
            fw.emit_term("ret i1 false");
        }
        NativeSchemaPlan::Int => {
            let ok = fw.fresh_reg("fdi.k");
            let l_ok = fw.fresh_label("fdi.ok");
            let l_bad = fw.fresh_label("fdi.bad");
            fw.emit(&format!("{ok} = icmp eq i32 {kind}, {FK_INT}"));
            fw.emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_bad}"));
            fw.start_block(&l_ok);
            let v64 = fw.fresh_reg("fdi.v64");
            let lo = fw.fresh_reg("fdi.lo");
            let hi = fw.fresh_reg("fdi.hi");
            let rng = fw.fresh_reg("fdi.rng");
            let v32 = fw.fresh_reg("fdi.v32");
            fw.emit(&format!(
                "{v64} = call i64 @flick_fln_node_i64(ptr {doc}, i32 {node})"
            ));
            fw.emit(&format!("{lo} = icmp sge i64 {v64}, -2147483648"));
            fw.emit(&format!("{hi} = icmp sle i64 {v64}, 2147483647"));
            fw.emit(&format!("{rng} = and i1 {lo}, {hi}"));
            fw.emit(&format!("{v32} = trunc i64 {v64} to i32"));
            fw.emit(&format!("store i32 {v32}, ptr {out}"));
            fw.emit_term(&format!("ret i1 {rng}"));
            fw.start_block(&l_bad);
            fw.emit_term("ret i1 false");
        }
        NativeSchemaPlan::Float => {
            let is_flt = fw.fresh_reg("fdf.f");
            let is_int = fw.fresh_reg("fdf.i");
            let l_flt = fw.fresh_label("fdf.flt");
            let l_ci = fw.fresh_label("fdf.ci");
            let l_int = fw.fresh_label("fdf.int");
            let l_bad = fw.fresh_label("fdf.bad");
            fw.emit(&format!("{is_flt} = icmp eq i32 {kind}, {FK_FLOAT}"));
            fw.emit_term(&format!("br i1 {is_flt}, label %{l_flt}, label %{l_ci}"));
            fw.start_block(&l_flt);
            let dv = fw.fresh_reg("fdf.dv");
            fw.emit(&format!(
                "{dv} = call double @flick_fln_node_f64(ptr {doc}, i32 {node})"
            ));
            fw.emit(&format!("store double {dv}, ptr {out}"));
            fw.emit_term("ret i1 true");
            fw.start_block(&l_ci);
            fw.emit(&format!("{is_int} = icmp eq i32 {kind}, {FK_INT}"));
            fw.emit_term(&format!("br i1 {is_int}, label %{l_int}, label %{l_bad}"));
            fw.start_block(&l_int);
            let iv = fw.fresh_reg("fdf.iv");
            let fd = fw.fresh_reg("fdf.fd");
            fw.emit(&format!(
                "{iv} = call i64 @flick_fln_node_i64(ptr {doc}, i32 {node})"
            ));
            fw.emit(&format!("{fd} = sitofp i64 {iv} to double"));
            fw.emit(&format!("store double {fd}, ptr {out}"));
            fw.emit_term("ret i1 true");
            fw.start_block(&l_bad);
            fw.emit_term("ret i1 false");
        }
        NativeSchemaPlan::String => {
            let ok = fw.fresh_reg("fds.k");
            let l_ok = fw.fresh_label("fds.ok");
            let l_bad = fw.fresh_label("fds.bad");
            fw.emit(&format!("{ok} = icmp eq i32 {kind}, {FK_STRING}"));
            fw.emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_bad}"));
            fw.start_block(&l_ok);
            let s = fw.fresh_reg("fds.s");
            fw.emit(&format!(
                "{s} = call ptr @flick_fln_node_utf16(ptr {doc}, i32 {node})"
            ));
            fw.emit(&format!("store ptr {s}, ptr {out}"));
            fw.emit_term("ret i1 true");
            fw.start_block(&l_bad);
            fw.emit_term("ret i1 false");
        }
        NativeSchemaPlan::List {
            elem,
            elem_ty,
            elem_storage,
            elem_size,
            elem_kind,
        } => {
            let efn = ensure_fln_fast_dec(catalog, mw, rt, elem);
            emit_dec_list(
                catalog,
                mw,
                rt,
                fw,
                &FLN_DEC_OPS,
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
            let ifn = ensure_fln_fast_dec(catalog, mw, rt, inner);
            let is_con = fw.fresh_reg("fdo.k");
            let l_con = fw.fresh_label("fdo.con");
            let l_bad = fw.fresh_label("fdo.bad");
            fw.emit(&format!("{is_con} = icmp eq i32 {kind}, {FK_CON}"));
            fw.emit_term(&format!("br i1 {is_con}, label %{l_con}, label %{l_bad}"));
            fw.start_block(&l_con);
            let nlen = fw.fresh_reg("fdo.al");
            fw.emit(&format!(
                "{nlen} = call i32 @flick_fln_node_len(ptr {doc}, i32 {node})"
            ));
            let (ng, nl) = mw.intern_utf8(b"None");
            let none_name = fw.fresh_reg("fdo.inn");
            let arity_zero = fw.fresh_reg("fdo.iz");
            let match_none = fw.fresh_reg("fdo.in");
            let l_none = fw.fresh_label("fdo.none");
            let l_chk_s = fw.fresh_label("fdo.cs");
            fw.emit(&format!(
                "{none_name} = call i1 @flick_fln_con_eq_ascii(ptr {doc}, i32 {node}, ptr {ng}, i32 {nl})"
            ));
            fw.emit(&format!("{arity_zero} = icmp eq i32 {nlen}, 0"));
            fw.emit(&format!("{match_none} = and i1 {none_name}, {arity_zero}"));
            fw.emit_term(&format!(
                "br i1 {match_none}, label %{l_none}, label %{l_chk_s}"
            ));
            fw.start_block(&l_none);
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
            fw.start_block(&l_chk_s);
            let (sg, sl) = mw.intern_utf8(b"Some");
            let some_name = fw.fresh_reg("fdo.isn");
            let arity_one = fw.fresh_reg("fdo.i1");
            let match_some = fw.fresh_reg("fdo.is");
            let l_some = fw.fresh_label("fdo.some");
            fw.emit(&format!(
                "{some_name} = call i1 @flick_fln_con_eq_ascii(ptr {doc}, i32 {node}, ptr {sg}, i32 {sl})"
            ));
            fw.emit(&format!("{arity_one} = icmp eq i32 {nlen}, 1"));
            fw.emit(&format!("{match_some} = and i1 {some_name}, {arity_one}"));
            fw.emit_term(&format!(
                "br i1 {match_some}, label %{l_some}, label %{l_bad}"
            ));
            fw.start_block(&l_some);
            let ch = fw.fresh_reg("fdo.ch");
            let isl = fw.fresh_reg("fdo.isl");
            fw.emit_alloca(&isl, &inner_ty.ir_name());
            fw.emit(&format!(
                "{ch} = call i32 @flick_fln_child(ptr {doc}, i32 {node}, i32 0)"
            ));
            let iok = fw.fresh_reg("fdo.iok");
            let l_ok = fw.fresh_label("fdo.ok");
            fw.emit(&format!(
                "{iok} = call i1 @{ifn}(ptr {doc}, i32 {ch}, ptr {isl})"
            ));
            fw.emit_term(&format!("br i1 {iok}, label %{l_ok}, label %{l_bad}"));
            fw.start_block(&l_ok);
            let iv = fw.fresh_reg("fdo.iv");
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
                .map(|(_, fp, _)| ensure_fln_fast_dec(catalog, mw, rt, fp))
                .collect();
            emit_dec_record(
                catalog,
                mw,
                rt,
                fw,
                &FLN_DEC_OPS,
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
                .map(|(p, _)| ensure_fln_fast_dec(catalog, mw, rt, p))
                .collect();
            emit_dec_tuple(
                catalog,
                mw,
                rt,
                fw,
                &FLN_DEC_OPS,
                items,
                &fns,
                *tup_ty,
                doc,
                node,
                &kind,
                out,
            );
        }
        _ => fw.emit_term("ret i1 false"),
    }
}
