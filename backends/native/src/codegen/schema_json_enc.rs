//! Monomorphized zero-reflection streaming JSON encoder emission for `flick/native`.

use std::fmt::Write as _;

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::RuntimeEmitter;
use super::schema_json_adt::emit_json_enc_adt;
use super::schema_plan::NativeSchemaPlan;
use super::schema_rt::push_ascii;
use super::types::LlvmType;
use super::unboxed::{AggKind, UnboxedCatalog, emit_extract_unboxed_field, emit_unbox_value};

pub(super) fn ensure_json_encoder(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    plan: &NativeSchemaPlan,
) -> String {
    let name = format!("__flick_json_enc_{}", plan.short_hash());
    if !mw.emitted_helpers.insert(name.clone()) {
        return name;
    }
    let val_ty = plan.llvm_type();
    let mut fw = FuncWriter::new();
    fw.start_block("entry");
    let ok = emit_json_enc_body(
        catalog,
        mw,
        rt,
        &mut fw,
        plan,
        &LlvmVal::new(val_ty, "%val"),
        "%jbuf",
    );
    fw.emit_term(&format!("ret i1 {ok}"));
    let mut def = String::new();
    let _ = writeln!(
        def,
        "define internal i1 @{name}({} %val, ptr %jbuf) nounwind {{\n{}}}",
        val_ty.ir_name(),
        fw.buf
    );
    mw.push_function(&def);
    name
}

#[expect(
    clippy::too_many_lines,
    reason = "emits monomorphized streaming JSON encoder over every NativeSchemaPlan variant"
)]
pub(super) fn emit_json_enc_body(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    plan: &NativeSchemaPlan,
    val: &LlvmVal,
    jbuf: &str,
) -> String {
    match plan {
        NativeSchemaPlan::Unit => {
            push_ascii(mw, fw, jbuf, "null");
            "true".into()
        }
        NativeSchemaPlan::Bool => {
            fw.emit(&format!(
                "call void @flick_jbuf_push_bool(ptr {jbuf}, i1 {})",
                val.repr
            ));
            "true".into()
        }
        NativeSchemaPlan::Int | NativeSchemaPlan::Int8 | NativeSchemaPlan::Int16 => {
            let ext = fw.fresh_reg("jsext");
            fw.emit(&format!(
                "{ext} = sext {} {} to i64",
                val.ty.ir_name(),
                val.repr
            ));
            fw.emit(&format!(
                "call void @flick_jbuf_push_i64(ptr {jbuf}, i64 {ext})"
            ));
            "true".into()
        }
        NativeSchemaPlan::Int64 => {
            fw.emit(&format!(
                "call void @flick_jbuf_push_i64(ptr {jbuf}, i64 {})",
                val.repr
            ));
            "true".into()
        }
        NativeSchemaPlan::UInt8 | NativeSchemaPlan::UInt16 | NativeSchemaPlan::UInt32 => {
            let ext = fw.fresh_reg("jzext");
            fw.emit(&format!(
                "{ext} = zext {} {} to i64",
                val.ty.ir_name(),
                val.repr
            ));
            fw.emit(&format!(
                "call void @flick_jbuf_push_u64(ptr {jbuf}, i64 {ext})"
            ));
            "true".into()
        }
        NativeSchemaPlan::UInt64 => {
            fw.emit(&format!(
                "call void @flick_jbuf_push_u64(ptr {jbuf}, i64 {})",
                val.repr
            ));
            "true".into()
        }
        NativeSchemaPlan::Float => {
            let ok = fw.fresh_reg("jfok");
            fw.emit(&format!(
                "{ok} = call i1 @flick_jbuf_push_f64(ptr {jbuf}, double {})",
                val.repr
            ));
            ok
        }
        NativeSchemaPlan::Float32 => {
            let d = fw.fresh_reg("jfext");
            let ok = fw.fresh_reg("jfok");
            fw.emit(&format!("{d} = fpext float {} to double", val.repr));
            fw.emit(&format!(
                "{ok} = call i1 @flick_jbuf_push_f64(ptr {jbuf}, double {d})"
            ));
            ok
        }
        NativeSchemaPlan::String => {
            fw.emit(&format!(
                "call void @flick_jbuf_push_json_str(ptr {jbuf}, ptr {})",
                val.repr
            ));
            "true".into()
        }
        NativeSchemaPlan::BigInt => {
            rt.require_bigint(mw);
            let s = fw.fresh_reg("jbis");
            fw.emit(&format!(
                "{s} = call ptr @flick_bigint_to_utf16(ptr {})",
                val.repr
            ));
            fw.emit(&format!(
                "call void @flick_jbuf_push_json_str(ptr {jbuf}, ptr {s})"
            ));
            emit_release_val(catalog, mw, rt, fw, &LlvmVal::new(LlvmType::Ptr, s));
            "true".into()
        }
        NativeSchemaPlan::Unknown => {
            let s = fw.fresh_reg("junks");
            fw.emit(&format!(
                "{s} = call ptr @flick_json_stringify(ptr {})",
                val.repr
            ));
            fw.emit(&format!(
                "call void @flick_jbuf_push_utf16_raw(ptr {jbuf}, ptr {s})"
            ));
            emit_release_val(catalog, mw, rt, fw, &LlvmVal::new(LlvmType::Ptr, s));
            "true".into()
        }
        NativeSchemaPlan::List {
            elem,
            elem_ty,
            elem_storage,
            elem_size,
            elem_kind,
        } => emit_json_enc_list(
            catalog,
            mw,
            rt,
            fw,
            elem,
            *elem_ty,
            *elem_storage,
            *elem_size,
            *elem_kind,
            val,
            jbuf,
        ),
        NativeSchemaPlan::Option {
            inner,
            inner_ty,
            opt_ty,
        } => emit_json_enc_option(catalog, mw, rt, fw, inner, *inner_ty, *opt_ty, val, jbuf),
        NativeSchemaPlan::Record { fields, .. } => {
            let ftypes: Vec<LlvmType> = fields.iter().map(|(_, _, t)| *t).collect();
            push_ascii(mw, fw, jbuf, "{");
            let l_fail = fw.fresh_label("jr.fail");
            let l_end = fw.fresh_label("jr.end");
            let ok_slot = fw.fresh_reg("jr.ok");
            fw.emit_alloca(&ok_slot, "i1");
            fw.emit(&format!("store i1 true, ptr {ok_slot}"));
            for (idx, (label, fplan, _)) in fields.iter().enumerate() {
                let prefix = if idx == 0 {
                    format!("\"{label}\":")
                } else {
                    format!(",\"{label}\":")
                };
                push_ascii(mw, fw, jbuf, &prefix);
                let fv = match val.ty {
                    LlvmType::Agg(id) => emit_extract_unboxed_field(catalog, fw, val, id, 0, idx),
                    _ => rt.emit_load_aggregate_field(fw, catalog, val, &ftypes, idx),
                };
                let fok = emit_json_enc_body(catalog, mw, rt, fw, fplan, &fv, jbuf);
                if fok != "true" {
                    let l_next = fw.fresh_label("jr.nx");
                    fw.emit_term(&format!("br i1 {fok}, label %{l_next}, label %{l_fail}"));
                    fw.start_block(&l_next);
                }
            }
            push_ascii(mw, fw, jbuf, "}");
            fw.emit_term(&format!("br label %{l_end}"));
            fw.start_block(&l_fail);
            fw.emit(&format!("store i1 false, ptr {ok_slot}"));
            fw.emit_term(&format!("br label %{l_end}"));
            fw.start_block(&l_end);
            let out = fw.fresh_reg("jr.res");
            fw.emit(&format!("{out} = load i1, ptr {ok_slot}"));
            out
        }
        NativeSchemaPlan::Tuple { items, .. } => {
            let ftypes: Vec<LlvmType> = items.iter().map(|(_, t)| *t).collect();
            push_ascii(mw, fw, jbuf, "[");
            for (idx, (ip, _)) in items.iter().enumerate() {
                if idx > 0 {
                    push_ascii(mw, fw, jbuf, ",");
                }
                let iv = match val.ty {
                    LlvmType::Agg(id) => emit_extract_unboxed_field(catalog, fw, val, id, 0, idx),
                    _ => rt.emit_load_aggregate_field(fw, catalog, val, &ftypes, idx),
                };
                let _ = emit_json_enc_body(catalog, mw, rt, fw, ip, &iv, jbuf);
            }
            push_ascii(mw, fw, jbuf, "]");
            "true".into()
        }
        NativeSchemaPlan::Result {
            err,
            ok,
            err_ty,
            ok_ty,
            ..
        } => emit_json_enc_result(catalog, mw, rt, fw, err, ok, *err_ty, *ok_ty, val, jbuf),
        NativeSchemaPlan::Adt {
            variants, is_enum, ..
        } => emit_json_enc_adt(catalog, mw, rt, fw, variants, *is_enum, val, jbuf),
    }
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "list loop encoder needs element ABI layout"
)]
fn emit_json_enc_list(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    elem: &NativeSchemaPlan,
    elem_ty: LlvmType,
    elem_storage: LlvmType,
    elem_size: u32,
    elem_kind: u32,
    val: &LlvmVal,
    jbuf: &str,
) -> String {
    push_ascii(mw, fw, jbuf, "[");
    let len = fw.fresh_reg("jl.len");
    let data = fw.fresh_reg("jl.data");
    fw.emit(&format!(
        "{len} = call i32 @flick_array_len(ptr {})",
        val.repr
    ));
    fw.emit(&format!(
        "{data} = call ptr @flick_array_data(ptr {})",
        val.repr
    ));
    let i_slot = fw.fresh_reg("jl.ip");
    let ok_slot = fw.fresh_reg("jl.okp");
    fw.emit_alloca(&i_slot, "i32");
    fw.emit_alloca(&ok_slot, "i1");
    fw.emit(&format!("store i32 0, ptr {i_slot}"));
    fw.emit(&format!("store i1 true, ptr {ok_slot}"));
    let l_cond = fw.fresh_label("jl.cond");
    let l_body = fw.fresh_label("jl.body");
    let l_comma = fw.fresh_label("jl.comma");
    let l_enc = fw.fresh_label("jl.enc");
    let l_fail = fw.fresh_label("jl.fail");
    let l_exit = fw.fresh_label("jl.end");
    fw.emit_term(&format!("br label %{l_cond}"));
    fw.start_block(&l_cond);
    let i = fw.fresh_reg("jl.i");
    let lt = fw.fresh_reg("jl.lt");
    fw.emit(&format!("{i} = load i32, ptr {i_slot}"));
    fw.emit(&format!("{lt} = icmp slt i32 {i}, {len}"));
    fw.emit_term(&format!("br i1 {lt}, label %{l_body}, label %{l_exit}"));
    fw.start_block(&l_body);
    let gt0 = fw.fresh_reg("jl.gt0");
    fw.emit(&format!("{gt0} = icmp sgt i32 {i}, 0"));
    fw.emit_term(&format!("br i1 {gt0}, label %{l_comma}, label %{l_enc}"));
    fw.start_block(&l_comma);
    push_ascii(mw, fw, jbuf, ",");
    fw.emit_term(&format!("br label %{l_enc}"));
    fw.start_block(&l_enc);
    let sz = rt.profile.usize_ir();
    let ix = if sz == "i64" {
        let r = fw.fresh_reg("jl.ix");
        fw.emit(&format!("{r} = zext i32 {i} to i64"));
        r
    } else {
        i.clone()
    };
    let off = fw.fresh_reg("jl.off");
    let slot = fw.fresh_reg("jl.slot");
    fw.emit(&format!("{off} = mul nuw {sz} {ix}, {elem_size}"));
    fw.emit(&format!(
        "{slot} = getelementptr inbounds i8, ptr {data}, {sz} {off}"
    ));
    let (ev, drop_unboxed) = if elem_kind == 1 {
        let ep = fw.fresh_reg("jl.ep");
        fw.emit(&format!("{ep} = load ptr, ptr {slot}"));
        let pval = LlvmVal::new(LlvmType::Ptr, ep);
        if elem_ty == LlvmType::Ptr {
            (pval, false)
        } else {
            (
                emit_unbox_value(catalog, mw, rt, fw, &pval, elem_ty, false),
                true,
            )
        }
    } else if elem_storage == LlvmType::I1 {
        let b8 = fw.fresh_reg("jl.b8");
        let b1 = fw.fresh_reg("jl.b1");
        fw.emit(&format!("{b8} = load i8, ptr {slot}, align 1"));
        fw.emit(&format!("{b1} = trunc i8 {b8} to i1"));
        (LlvmVal::new(LlvmType::I1, b1), false)
    } else {
        let r = fw.fresh_reg("jl.ev");
        fw.emit(&format!(
            "{r} = load {}, ptr {slot}",
            elem_storage.ir_name()
        ));
        (LlvmVal::new(elem_storage, r), false)
    };
    let eok = emit_json_enc_body(catalog, mw, rt, fw, elem, &ev, jbuf);
    if drop_unboxed {
        emit_release_val(catalog, mw, rt, fw, &ev);
    }
    let ni = fw.fresh_reg("jl.ni");
    fw.emit(&format!("{ni} = add i32 {i}, 1"));
    fw.emit(&format!("store i32 {ni}, ptr {i_slot}"));
    if eok == "true" {
        fw.emit_term(&format!("br label %{l_cond}"));
    } else {
        fw.emit_term(&format!("br i1 {eok}, label %{l_cond}, label %{l_fail}"));
    }
    fw.start_block(&l_fail);
    fw.emit(&format!("store i1 false, ptr {ok_slot}"));
    fw.emit_term(&format!("br label %{l_exit}"));
    fw.start_block(&l_exit);
    let out = fw.fresh_reg("jl.res");
    fw.emit(&format!("{out} = load i1, ptr {ok_slot}"));
    let l_cl = fw.fresh_label("jl.cl");
    let l_ret = fw.fresh_label("jl.ret");
    fw.emit_term(&format!("br i1 {out}, label %{l_cl}, label %{l_ret}"));
    fw.start_block(&l_cl);
    push_ascii(mw, fw, jbuf, "]");
    fw.emit_term(&format!("br label %{l_ret}"));
    fw.start_block(&l_ret);
    out
}

#[expect(
    clippy::too_many_arguments,
    reason = "option encoder supports unboxed OptionTag and boxed Ptr"
)]
fn emit_json_enc_option(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    inner: &NativeSchemaPlan,
    inner_ty: LlvmType,
    opt_ty: LlvmType,
    val: &LlvmVal,
    jbuf: &str,
) -> String {
    let l_some = fw.fresh_label("jo.some");
    let l_null = fw.fresh_label("jo.null");
    let l_end = fw.fresh_label("jo.end");
    let ok_slot = fw.fresh_reg("jo.ok");
    fw.emit_alloca(&ok_slot, "i1");
    fw.emit(&format!("store i1 true, ptr {ok_slot}"));
    let (is_some, payload) = if let LlvmType::Agg(id) = opt_ty {
        let flag = fw.fresh_reg("jo.flg");
        let pay = fw.fresh_reg("jo.pay");
        fw.emit(&format!(
            "{flag} = extractvalue {} {}, 0",
            opt_ty.ir_name(),
            val.repr
        ));
        fw.emit(&format!(
            "{pay} = extractvalue {} {}, 1",
            opt_ty.ir_name(),
            val.repr
        ));
        let pty = match &catalog.get(id).kind {
            AggKind::OptionTag { payload_ty, .. } => *payload_ty,
            _ => inner_ty,
        };
        (flag, Some(LlvmVal::new(pty, pay)))
    } else {
        let tag = rt.emit_load_ctor_tag(fw, val);
        let flg = fw.fresh_reg("jo.flg");
        fw.emit(&format!("{flg} = icmp eq i32 {}, 1", tag.repr));
        (flg, None)
    };
    fw.emit_term(&format!(
        "br i1 {is_some}, label %{l_some}, label %{l_null}"
    ));
    fw.start_block(&l_some);
    let pv =
        payload.unwrap_or_else(|| rt.emit_load_aggregate_field(fw, catalog, val, &[inner_ty], 0));
    let sok = emit_json_enc_body(catalog, mw, rt, fw, inner, &pv, jbuf);
    fw.emit(&format!("store i1 {sok}, ptr {ok_slot}"));
    fw.emit_term(&format!("br label %{l_end}"));
    fw.start_block(&l_null);
    push_ascii(mw, fw, jbuf, "null");
    fw.emit_term(&format!("br label %{l_end}"));
    fw.start_block(&l_end);
    let out = fw.fresh_reg("jo.res");
    fw.emit(&format!("{out} = load i1, ptr {ok_slot}"));
    out
}

#[expect(
    clippy::too_many_arguments,
    reason = "result encoder handles Err/Ok JSON tags"
)]
fn emit_json_enc_result(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    err: &NativeSchemaPlan,
    ok: &NativeSchemaPlan,
    err_ty: LlvmType,
    ok_ty: LlvmType,
    val: &LlvmVal,
    jbuf: &str,
) -> String {
    let l_ok = fw.fresh_label("jres.ok");
    let l_err = fw.fresh_label("jres.err");
    let l_end = fw.fresh_label("jres.end");
    let ok_slot = fw.fresh_reg("jres.okp");
    fw.emit_alloca(&ok_slot, "i1");
    let is_ok = if let LlvmType::Agg(id) = val.ty {
        let t = fw.fresh_reg("jres.t");
        if matches!(catalog.get(id).kind, AggKind::OptionTag { .. }) {
            fw.emit(&format!(
                "{t} = extractvalue {} {}, 0",
                val.ty.ir_name(),
                val.repr
            ));
            t
        } else {
            let cmp = fw.fresh_reg("jres.c");
            fw.emit(&format!(
                "{t} = extractvalue {} {}, 0",
                val.ty.ir_name(),
                val.repr
            ));
            fw.emit(&format!("{cmp} = icmp eq i32 {t}, 1"));
            cmp
        }
    } else {
        let t = rt.emit_load_ctor_tag(fw, val);
        let c = fw.fresh_reg("jres.c");
        fw.emit(&format!("{c} = icmp eq i32 {}, 1", t.repr));
        c
    };
    fw.emit_term(&format!("br i1 {is_ok}, label %{l_ok}, label %{l_err}"));
    fw.start_block(&l_ok);
    push_ascii(mw, fw, jbuf, "{\"_tag\":\"Ok\",\"ok\":");
    let ov = match val.ty {
        LlvmType::Agg(id) => emit_extract_unboxed_field(catalog, fw, val, id, 1, 0),
        _ => rt.emit_load_aggregate_field(fw, catalog, val, &[ok_ty], 0),
    };
    let o_ok = emit_json_enc_body(catalog, mw, rt, fw, ok, &ov, jbuf);
    push_ascii(mw, fw, jbuf, "}");
    fw.emit(&format!("store i1 {o_ok}, ptr {ok_slot}"));
    fw.emit_term(&format!("br label %{l_end}"));
    fw.start_block(&l_err);
    push_ascii(mw, fw, jbuf, "{\"_tag\":\"Err\",\"err\":");
    let ev = match val.ty {
        LlvmType::Agg(id) => emit_extract_unboxed_field(catalog, fw, val, id, 0, 0),
        _ => rt.emit_load_aggregate_field(fw, catalog, val, &[err_ty], 0),
    };
    let e_ok = emit_json_enc_body(catalog, mw, rt, fw, err, &ev, jbuf);
    push_ascii(mw, fw, jbuf, "}");
    fw.emit(&format!("store i1 {e_ok}, ptr {ok_slot}"));
    fw.emit_term(&format!("br label %{l_end}"));
    fw.start_block(&l_end);
    let out = fw.fresh_reg("jres.res");
    fw.emit(&format!("{out} = load i1, ptr {ok_slot}"));
    out
}
