//! Shared monomorphized flat-arena list, record, and tuple decoder emitters
//! used by both JSON (`schema_json_dec`) and canonical FLN (`schema_fln_dec`).

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::{RuntimeEmitter, TAG_ADT, TAG_LIST};
use super::schema_plan::NativeSchemaPlan;
use super::types::LlvmType;
use super::unboxed::{UnboxedCatalog, emit_box_value, emit_construct_unboxed};

pub(super) struct SchemaDecOps {
    pub prefix: &'static str,
    pub kind_list: i32,
    pub kind_record: i32,
    pub kind_tuple: i32,
    pub fn_node_len: &'static str,
    pub fn_elem: &'static str,
    pub fn_rec_key: &'static str,
    pub fn_rec_val: &'static str,
    pub fn_key_eq: &'static str,
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "shared flat-arena list decoder emitter"
)]
pub(super) fn emit_dec_list(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    ops: &SchemaDecOps,
    elem_fn: &str,
    elem_ty: LlvmType,
    elem_storage: LlvmType,
    elem_size: u32,
    elem_kind: u32,
    doc: &str,
    node: &str,
    kind: &str,
    out: &str,
) {
    let p = ops.prefix;
    let ok = fw.fresh_reg(&format!("{p}l.k"));
    let l_ok = fw.fresh_label(&format!("{p}l.ok"));
    let l_bad = fw.fresh_label(&format!("{p}l.bad"));
    fw.emit(&format!("{ok} = icmp eq i32 {kind}, {}", ops.kind_list));
    fw.emit_term(&format!("br i1 {ok}, label %{l_ok}, label %{l_bad}"));
    fw.start_block(&l_ok);
    let len = fw.fresh_reg(&format!("{p}l.len"));
    fw.emit(&format!(
        "{len} = call i32 @{}(ptr {doc}, i32 {node})",
        ops.fn_node_len
    ));
    let arr = super::collections_agg::emit_array_new_layout(
        catalog,
        mw,
        rt,
        fw,
        &len,
        &len,
        elem_storage,
        elem_size,
        elem_kind,
        TAG_LIST,
        &format!("{p}l.arr"),
    );
    let data = fw.fresh_reg(&format!("{p}l.data"));
    fw.emit(&format!("{data} = call ptr @flick_array_data(ptr {arr})"));
    let i_slot = fw.fresh_reg(&format!("{p}l.ip"));
    let e_slot = fw.fresh_reg(&format!("{p}l.ep"));
    fw.emit_alloca(&i_slot, "i32");
    fw.emit_alloca(&e_slot, &elem_ty.ir_name());
    fw.emit(&format!("store i32 0, ptr {i_slot}"));
    let l_cond = fw.fresh_label(&format!("{p}l.c"));
    let l_body = fw.fresh_label(&format!("{p}l.b"));
    let l_st = fw.fresh_label(&format!("{p}l.st"));
    let l_abort = fw.fresh_label(&format!("{p}l.ab"));
    let l_end = fw.fresh_label(&format!("{p}l.end"));
    fw.emit_term(&format!("br label %{l_cond}"));
    fw.start_block(&l_cond);
    let i = fw.fresh_reg(&format!("{p}l.i"));
    let lt = fw.fresh_reg(&format!("{p}l.lt"));
    fw.emit(&format!("{i} = load i32, ptr {i_slot}"));
    fw.emit(&format!("{lt} = icmp slt i32 {i}, {len}"));
    fw.emit_term(&format!("br i1 {lt}, label %{l_body}, label %{l_end}"));
    fw.start_block(&l_body);
    let ch = fw.fresh_reg(&format!("{p}l.ch"));
    let eok = fw.fresh_reg(&format!("{p}l.eok"));
    fw.emit(&format!(
        "{ch} = call i32 @{}(ptr {doc}, i32 {node}, i32 {i})",
        ops.fn_elem
    ));
    fw.emit(&format!(
        "{eok} = call i1 @{elem_fn}(ptr {doc}, i32 {ch}, ptr {e_slot})"
    ));
    fw.emit_term(&format!("br i1 {eok}, label %{l_st}, label %{l_abort}"));
    fw.start_block(&l_st);
    let ev = fw.fresh_reg(&format!("{p}l.ev"));
    fw.emit(&format!("{ev} = load {}, ptr {e_slot}", elem_ty.ir_name()));
    let ev_val = LlvmVal::new(elem_ty, ev);
    if elem_kind == 1 {
        let boxed = if elem_ty == LlvmType::Ptr {
            ev_val
        } else {
            emit_box_value(catalog, mw, rt, fw, &ev_val)
        };
        fw.emit(&format!(
            "call void @flick_array_store_ptr(ptr {arr}, i32 {i}, ptr {})",
            boxed.repr
        ));
    } else {
        let sz = rt.profile.usize_ir();
        let ix = if sz == "i64" {
            let r = fw.fresh_reg(&format!("{p}l.ix"));
            fw.emit(&format!("{r} = zext i32 {i} to i64"));
            r
        } else {
            i.clone()
        };
        let off = fw.fresh_reg(&format!("{p}l.off"));
        let dst = fw.fresh_reg(&format!("{p}l.dst"));
        fw.emit(&format!("{off} = mul nuw {sz} {ix}, {elem_size}"));
        fw.emit(&format!(
            "{dst} = getelementptr inbounds i8, ptr {data}, {sz} {off}"
        ));
        if elem_storage == LlvmType::I1 {
            let b8 = fw.fresh_reg(&format!("{p}l.b8"));
            fw.emit(&format!("{b8} = zext i1 {} to i8", ev_val.repr));
            fw.emit(&format!("store i8 {b8}, ptr {dst}, align 1"));
        } else {
            fw.emit(&format!(
                "store {} {}, ptr {dst}",
                elem_storage.ir_name(),
                ev_val.repr
            ));
        }
    }
    let ni = fw.fresh_reg(&format!("{p}l.ni"));
    fw.emit(&format!("{ni} = add i32 {i}, 1"));
    fw.emit(&format!("store i32 {ni}, ptr {i_slot}"));
    fw.emit_term(&format!("br label %{l_cond}"));
    fw.start_block(&l_abort);
    emit_release_val(
        catalog,
        mw,
        rt,
        fw,
        &LlvmVal::new(LlvmType::Ptr, arr.clone()),
    );
    fw.emit_term("ret i1 false");
    fw.start_block(&l_end);
    fw.emit(&format!("store ptr {arr}, ptr {out}"));
    fw.emit_term("ret i1 true");
    fw.start_block(&l_bad);
    fw.emit_term("ret i1 false");
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "shared bitmask-validated record/object decoder emitter"
)]
pub(super) fn emit_dec_record(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    ops: &SchemaDecOps,
    fields: &[(String, NativeSchemaPlan, LlvmType)],
    field_fns: &[String],
    rec_ty: LlvmType,
    doc: &str,
    node: &str,
    kind: &str,
    out: &str,
) {
    let p = ops.prefix;
    let is_rec = fw.fresh_reg(&format!("{p}r.k"));
    let l_enter = fw.fresh_label(&format!("{p}r.rec"));
    let l_fe = fw.fresh_label(&format!("{p}r.fe"));
    fw.emit(&format!(
        "{is_rec} = icmp eq i32 {kind}, {}",
        ops.kind_record
    ));
    fw.emit_term(&format!("br i1 {is_rec}, label %{l_enter}, label %{l_fe}"));
    fw.start_block(&l_enter);
    let nf = fields.len();
    let n = fw.fresh_reg(&format!("{p}r.n"));
    fw.emit(&format!(
        "{n} = call i32 @{}(ptr {doc}, i32 {node})",
        ops.fn_node_len
    ));
    let mask_slot = fw.fresh_reg(&format!("{p}r.m"));
    let i_slot = fw.fresh_reg(&format!("{p}r.ip"));
    fw.emit_alloca(&mask_slot, "i64");
    fw.emit_alloca(&i_slot, "i32");
    fw.emit(&format!("store i64 0, ptr {mask_slot}"));
    fw.emit(&format!("store i32 0, ptr {i_slot}"));
    let mut fslots = Vec::with_capacity(nf);
    for (idx, (_, _, fty)) in fields.iter().enumerate() {
        let sl = fw.fresh_reg(&format!("{p}r.f{idx}"));
        fw.emit_alloca(&sl, &fty.ir_name());
        fw.emit(&format!(
            "store {} {}, ptr {sl}",
            fty.ir_name(),
            fty.zero_lit()
        ));
        fslots.push(sl);
    }
    let l_cond = fw.fresh_label(&format!("{p}r.c"));
    let l_body = fw.fresh_label(&format!("{p}r.b"));
    let l_ni = fw.fresh_label(&format!("{p}r.ni"));
    let l_chk = fw.fresh_label(&format!("{p}r.chk"));
    let l_cln = fw.fresh_label(&format!("{p}r.cln"));
    fw.emit_term(&format!("br label %{l_cond}"));
    fw.start_block(&l_cond);
    let i = fw.fresh_reg(&format!("{p}r.i"));
    let lt = fw.fresh_reg(&format!("{p}r.lt"));
    fw.emit(&format!("{i} = load i32, ptr {i_slot}"));
    fw.emit(&format!("{lt} = icmp slt i32 {i}, {n}"));
    fw.emit_term(&format!("br i1 {lt}, label %{l_body}, label %{l_chk}"));
    fw.start_block(&l_body);
    let kn = fw.fresh_reg(&format!("{p}r.kn"));
    let vn = fw.fresh_reg(&format!("{p}r.vn"));
    fw.emit(&format!(
        "{kn} = call i32 @{}(ptr {doc}, i32 {node}, i32 {i})",
        ops.fn_rec_key
    ));
    fw.emit(&format!(
        "{vn} = call i32 @{}(ptr {doc}, i32 {node}, i32 {i})",
        ops.fn_rec_val
    ));
    for (idx, ((label, _, _), dfn)) in fields.iter().zip(field_fns).enumerate() {
        let (kg, kl) = mw.intern_utf8(label.as_bytes());
        let eq = fw.fresh_reg(&format!("{p}r.eq{idx}"));
        let l_hit = fw.fresh_label(&format!("{p}r.h{idx}"));
        let l_miss = fw.fresh_label(&format!("{p}r.m{idx}"));
        fw.emit(&format!(
            "{eq} = call i1 @{}(ptr {doc}, i32 {kn}, ptr {kg}, i32 {kl})",
            ops.fn_key_eq
        ));
        fw.emit_term(&format!("br i1 {eq}, label %{l_hit}, label %{l_miss}"));
        fw.start_block(&l_hit);
        let bit = 1u64 << idx;
        let cm = fw.fresh_reg(&format!("{p}r.cm{idx}"));
        let al = fw.fresh_reg(&format!("{p}r.al{idx}"));
        let dp = fw.fresh_reg(&format!("{p}r.dp{idx}"));
        let l_dec = fw.fresh_label(&format!("{p}r.d{idx}"));
        fw.emit(&format!("{cm} = load i64, ptr {mask_slot}"));
        fw.emit(&format!("{al} = and i64 {cm}, {bit}"));
        fw.emit(&format!("{dp} = icmp ne i64 {al}, 0"));
        fw.emit_term(&format!("br i1 {dp}, label %{l_cln}, label %{l_dec}"));
        fw.start_block(&l_dec);
        let dok = fw.fresh_reg(&format!("{p}r.dok{idx}"));
        let l_set = fw.fresh_label(&format!("{p}r.s{idx}"));
        fw.emit(&format!(
            "{dok} = call i1 @{dfn}(ptr {doc}, i32 {vn}, ptr {})",
            fslots[idx]
        ));
        fw.emit_term(&format!("br i1 {dok}, label %{l_set}, label %{l_cln}"));
        fw.start_block(&l_set);
        let nm = fw.fresh_reg(&format!("{p}r.nm{idx}"));
        fw.emit(&format!("{nm} = or i64 {cm}, {bit}"));
        fw.emit(&format!("store i64 {nm}, ptr {mask_slot}"));
        fw.emit_term(&format!("br label %{l_ni}"));
        fw.start_block(&l_miss);
    }
    fw.emit_term(&format!("br label %{l_cln}"));
    fw.start_block(&l_ni);
    let ni = fw.fresh_reg(&format!("{p}r.nxi"));
    fw.emit(&format!("{ni} = add i32 {i}, 1"));
    fw.emit(&format!("store i32 {ni}, ptr {i_slot}"));
    fw.emit_term(&format!("br label %{l_cond}"));
    fw.start_block(&l_chk);
    let want: u64 = if nf == 64 { u64::MAX } else { (1u64 << nf) - 1 };
    let fm = fw.fresh_reg(&format!("{p}r.fm"));
    let all_ok = fw.fresh_reg(&format!("{p}r.all"));
    let l_bld = fw.fresh_label(&format!("{p}r.bld"));
    fw.emit(&format!("{fm} = load i64, ptr {mask_slot}"));
    fw.emit(&format!("{all_ok} = icmp eq i64 {fm}, {want}"));
    fw.emit_term(&format!("br i1 {all_ok}, label %{l_bld}, label %{l_cln}"));
    fw.start_block(&l_bld);
    let mut vals = Vec::with_capacity(nf);
    for (idx, (_, _, fty)) in fields.iter().enumerate() {
        let lv = fw.fresh_reg(&format!("{p}r.lv{idx}"));
        fw.emit(&format!(
            "{lv} = load {}, ptr {}",
            fty.ir_name(),
            fslots[idx]
        ));
        vals.push(LlvmVal::new(*fty, lv));
    }
    let built = match rec_ty {
        LlvmType::Agg(id) => emit_construct_unboxed(catalog, fw, id, 0, &vals),
        _ => rt.emit_heap_aggregate(mw, fw, catalog, TAG_ADT, 0, &vals),
    };
    fw.emit(&format!(
        "store {} {}, ptr {out}",
        rec_ty.ir_name(),
        built.repr
    ));
    fw.emit_term("ret i1 true");
    fw.start_block(&l_cln);
    let cln_m = fw.fresh_reg(&format!("{p}r.clm"));
    fw.emit(&format!("{cln_m} = load i64, ptr {mask_slot}"));
    for (idx, (_, _, fty)) in fields.iter().enumerate() {
        if !catalog.is_managed(*fty) {
            continue;
        }
        let bit = 1u64 << idx;
        let has = fw.fresh_reg(&format!("{p}r.ch{idx}"));
        let hb = fw.fresh_reg(&format!("{p}r.cb{idx}"));
        let l_rel = fw.fresh_label(&format!("{p}r.cr{idx}"));
        let l_skip = fw.fresh_label(&format!("{p}r.cs{idx}"));
        fw.emit(&format!("{has} = and i64 {cln_m}, {bit}"));
        fw.emit(&format!("{hb} = icmp ne i64 {has}, 0"));
        fw.emit_term(&format!("br i1 {hb}, label %{l_rel}, label %{l_skip}"));
        fw.start_block(&l_rel);
        let v = fw.fresh_reg(&format!("{p}r.cv{idx}"));
        fw.emit(&format!(
            "{v} = load {}, ptr {}",
            fty.ir_name(),
            fslots[idx]
        ));
        emit_release_val(catalog, mw, rt, fw, &LlvmVal::new(*fty, v));
        fw.emit_term(&format!("br label %{l_skip}"));
        fw.start_block(&l_skip);
    }
    fw.emit_term("ret i1 false");
    fw.start_block(&l_fe);
    fw.emit_term("ret i1 false");
}

#[expect(
    clippy::too_many_arguments,
    reason = "shared fixed-arity tuple decoder emitter"
)]
pub(super) fn emit_dec_tuple(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    ops: &SchemaDecOps,
    items: &[(NativeSchemaPlan, LlvmType)],
    item_fns: &[String],
    tup_ty: LlvmType,
    doc: &str,
    node: &str,
    kind: &str,
    out: &str,
) {
    let p = ops.prefix;
    let is_t = fw.fresh_reg(&format!("{p}t.k"));
    let l_len = fw.fresh_label(&format!("{p}t.len"));
    let l_bad = fw.fresh_label(&format!("{p}t.bad"));
    fw.emit(&format!("{is_t} = icmp eq i32 {kind}, {}", ops.kind_tuple));
    fw.emit_term(&format!("br i1 {is_t}, label %{l_len}, label %{l_bad}"));
    fw.start_block(&l_len);
    let len = fw.fresh_reg(&format!("{p}t.n"));
    let eq = fw.fresh_reg(&format!("{p}t.eq"));
    let l_go = fw.fresh_label(&format!("{p}t.go"));
    fw.emit(&format!(
        "{len} = call i32 @{}(ptr {doc}, i32 {node})",
        ops.fn_node_len
    ));
    fw.emit(&format!("{eq} = icmp eq i32 {len}, {}", items.len()));
    fw.emit_term(&format!("br i1 {eq}, label %{l_go}, label %{l_bad}"));
    fw.start_block(&l_go);
    let mut vals = Vec::with_capacity(items.len());
    for (idx, ((_, ity), dfn)) in items.iter().zip(item_fns).enumerate() {
        let sl = fw.fresh_reg(&format!("{p}t.s{idx}"));
        fw.emit_alloca(&sl, &ity.ir_name());
        let ch = fw.fresh_reg(&format!("{p}t.c{idx}"));
        let ok = fw.fresh_reg(&format!("{p}t.o{idx}"));
        let l_nx = fw.fresh_label(&format!("{p}t.n{idx}"));
        let l_abort = fw.fresh_label(&format!("{p}t.a{idx}"));
        fw.emit(&format!(
            "{ch} = call i32 @{}(ptr {doc}, i32 {node}, i32 {idx})",
            ops.fn_elem
        ));
        fw.emit(&format!(
            "{ok} = call i1 @{dfn}(ptr {doc}, i32 {ch}, ptr {sl})"
        ));
        fw.emit_term(&format!("br i1 {ok}, label %{l_nx}, label %{l_abort}"));
        fw.start_block(&l_abort);
        for prev in &vals {
            emit_release_val(catalog, mw, rt, fw, prev);
        }
        fw.emit_term("ret i1 false");
        fw.start_block(&l_nx);
        let lv = fw.fresh_reg(&format!("{p}t.v{idx}"));
        fw.emit(&format!("{lv} = load {}, ptr {sl}", ity.ir_name()));
        vals.push(LlvmVal::new(*ity, lv));
    }
    let built = match tup_ty {
        LlvmType::Agg(id) => emit_construct_unboxed(catalog, fw, id, 0, &vals),
        _ => rt.emit_heap_aggregate(mw, fw, catalog, TAG_ADT, 0, &vals),
    };
    fw.emit(&format!(
        "store {} {}, ptr {out}",
        tup_ty.ir_name(),
        built.repr
    ));
    fw.emit_term("ret i1 true");
    fw.start_block(&l_bad);
    fw.emit_term("ret i1 false");
}
