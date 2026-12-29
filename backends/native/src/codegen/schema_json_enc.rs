//! Monomorphized zero-reflection streaming JSON encoder emission for `flick/native`.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::RuntimeEmitter;
use super::schema_json_adt::{emit_json_enc_adt, emit_json_enc_result, emit_json_heap_rec_field};
use super::schema_plan::NativeSchemaPlan;
use super::schema_rt::push_ascii;
use super::types::LlvmType;
use super::unboxed::{UnboxedCatalog, emit_extract_unboxed_field, emit_unbox_value};

pub(super) fn ensure_json_encoder(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    plan: &NativeSchemaPlan,
) -> String {
    let mut rec_fns = BTreeMap::new();
    let name = format!("__flick_json_enc_{}", plan.short_hash());
    if !mw.emitted_helpers.insert(name.clone()) {
        return name;
    }
    if let NativeSchemaPlan::Adt {
        rec_key: Some(k), ..
    } = plan
    {
        rec_fns.insert(k.clone(), name.clone());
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
        &rec_fns,
    );
    fw.emit_term(&format!("ret i1 {ok}"));
    let mut def = String::new();
    let _ = writeln!(
        def,
        "define internal i1 @{name}({} %val, ptr %jbuf) nounwind {{\n{}}}",
        val_ty.ir_name(),
        fw
    );
    mw.push_function(&def);
    name
}

pub(super) fn ensure_json_encoder_boxed(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    plan: &NativeSchemaPlan,
) -> String {
    let enc_fn = ensure_json_encoder(catalog, mw, rt, plan);
    let val_ty = plan.llvm_type();
    if val_ty == LlvmType::Ptr {
        return enc_fn;
    }
    let name = format!("__flick_json_enc_box_{}", plan.short_hash());
    if !mw.emitted_helpers.insert(name.clone()) {
        return name;
    }
    let mut fw = FuncWriter::new();
    fw.start_block("entry");
    let unb = emit_unbox_value(
        catalog,
        mw,
        rt,
        &mut fw,
        &LlvmVal::new(LlvmType::Ptr, "%bval"),
        val_ty,
        false,
    );
    let ok = fw.fresh_reg("jeb.ok");
    fw.emit(&format!(
        "{ok} = call i1 @{enc_fn}({} {}, ptr %jbuf)",
        val_ty.ir_name(),
        unb.repr
    ));
    if catalog.is_managed(val_ty) {
        emit_release_val(catalog, mw, rt, &mut fw, &unb);
    }
    fw.emit_term(&format!("ret i1 {ok}"));
    mw.push_function(&format!(
        "define internal i1 @{name}(ptr %bval, ptr %jbuf) nounwind {{\n{fw}}}"
    ));
    name
}

#[expect(
    clippy::too_many_lines,
    clippy::too_many_arguments,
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
    rec_fns: &BTreeMap<String, String>,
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
            rec_fns,
        ),
        NativeSchemaPlan::Option {
            inner,
            inner_ty,
            opt_ty,
        } => super::schema_rt::emit_json_enc_option(
            catalog, mw, rt, fw, inner, *inner_ty, *opt_ty, val, jbuf, false, rec_fns,
        ),
        NativeSchemaPlan::TaggedOption {
            inner,
            inner_ty,
            opt_ty,
        } => super::schema_rt::emit_json_enc_option(
            catalog, mw, rt, fw, inner, *inner_ty, *opt_ty, val, jbuf, true, rec_fns,
        ),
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
                let (fv, rel_fv) = match val.ty {
                    LlvmType::Agg(id) => (
                        emit_extract_unboxed_field(catalog, fw, val, id, 0, idx),
                        false,
                    ),
                    _ => emit_json_heap_rec_field(catalog, mw, rt, fw, val, label, &ftypes, idx),
                };
                let fok = emit_json_enc_body(catalog, mw, rt, fw, fplan, &fv, jbuf, rec_fns);
                if rel_fv && catalog.is_managed(fv.ty) {
                    emit_release_val(catalog, mw, rt, fw, &fv);
                }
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
            rt.require_array(mw);
            push_ascii(mw, fw, jbuf, "[");
            for (idx, (ip, _)) in items.iter().enumerate() {
                if idx > 0 {
                    push_ascii(mw, fw, jbuf, ",");
                }
                let (iv, rel_iv) = match val.ty {
                    LlvmType::Agg(id) => (
                        emit_extract_unboxed_field(catalog, fw, val, id, 0, idx),
                        false,
                    ),
                    _ if items.len() <= super::unboxed::MAX_UNBOXED_FIELDS => {
                        let ptr_tys = vec![LlvmType::Ptr; items.len()];
                        let raw = rt.emit_load_aggregate_field(fw, catalog, val, &ptr_tys, idx);
                        let it = ftypes[idx];
                        if it == LlvmType::Ptr {
                            (raw, false)
                        } else {
                            (emit_unbox_value(catalog, mw, rt, fw, &raw, it, false), true)
                        }
                    }
                    _ => (
                        rt.emit_load_aggregate_field(fw, catalog, val, &ftypes, idx),
                        false,
                    ),
                };
                let _ = emit_json_enc_body(catalog, mw, rt, fw, ip, &iv, jbuf, rec_fns);
                if rel_iv && catalog.is_managed(iv.ty) {
                    emit_release_val(catalog, mw, rt, fw, &iv);
                }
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
        } => emit_json_enc_result(
            catalog, mw, rt, fw, err, ok, *err_ty, *ok_ty, val, jbuf, rec_fns,
        ),
        NativeSchemaPlan::Adt {
            variants, is_enum, ..
        } => emit_json_enc_adt(catalog, mw, rt, fw, variants, *is_enum, val, jbuf, rec_fns),
        NativeSchemaPlan::RecRef { key, .. } => {
            if let Some(target_fn) = rec_fns.get(key) {
                let r = fw.fresh_reg("jrec.ok");
                fw.emit(&format!(
                    "{r} = call i1 @{target_fn}({} {}, ptr {jbuf})",
                    val.ty.ir_name(),
                    val.repr
                ));
                r
            } else {
                "false".into()
            }
        }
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
    rec_fns: &BTreeMap<String, String>,
) -> String {
    rt.require_array(mw);
    push_ascii(mw, fw, jbuf, "[");
    let len = fw.fresh_reg("jl.len");
    let data = fw.fresh_reg("jl.data");
    let ek = fw.fresh_reg("jl.ek");
    fw.emit(&format!(
        "{len} = call i32 @flick_array_len(ptr {})",
        val.repr
    ));
    fw.emit(&format!(
        "{data} = call ptr @flick_array_data(ptr {})",
        val.repr
    ));
    if elem_kind != 1 {
        fw.emit(&format!(
            "{ek} = call i32 @flick_array_elem_kind(ptr {})",
            val.repr
        ));
    }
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
    let (ev, drop_cond) = if elem_kind == 1 {
        let ep = fw.fresh_reg("jl.ep");
        fw.emit(&format!(
            "{ep} = call ptr @flick_array_load_ptr_retained(ptr {}, i32 {i})",
            val.repr
        ));
        let pval = LlvmVal::new(LlvmType::Ptr, ep);
        let v = if elem_ty == LlvmType::Ptr {
            pval
        } else {
            emit_unbox_value(catalog, mw, rt, fw, &pval, elem_ty, true)
        };
        (v, Some("true".to_owned()))
    } else {
        let is_box = fw.fresh_reg("jl.isb");
        fw.emit(&format!("{is_box} = icmp eq i32 {ek}, 1"));
        let l_raw = fw.fresh_label("jl.raw");
        let l_box = fw.fresh_label("jl.box");
        let l_got = fw.fresh_label("jl.got");
        fw.emit_term(&format!("br i1 {is_box}, label %{l_box}, label %{l_raw}"));
        fw.start_block(&l_raw);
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
        let rv = if elem_storage == LlvmType::I1 {
            let b8 = fw.fresh_reg("jl.b8");
            let b1 = fw.fresh_reg("jl.b1");
            fw.emit(&format!("{b8} = load i8, ptr {slot}, align 1"));
            fw.emit(&format!("{b1} = trunc i8 {b8} to i1"));
            LlvmVal::new(LlvmType::I1, b1)
        } else {
            let r = fw.fresh_reg("jl.ev");
            fw.emit(&format!(
                "{r} = load {}, ptr {slot}",
                elem_storage.ir_name()
            ));
            LlvmVal::new(elem_storage, r)
        };
        let raw_end = fw.current_block.clone();
        fw.emit_term(&format!("br label %{l_got}"));
        fw.start_block(&l_box);
        let bp = fw.fresh_reg("jl.bp");
        fw.emit(&format!(
            "{bp} = call ptr @flick_array_load_ptr_retained(ptr {}, i32 {i})",
            val.repr
        ));
        let bv = emit_unbox_value(
            catalog,
            mw,
            rt,
            fw,
            &LlvmVal::new(LlvmType::Ptr, bp),
            elem_storage,
            true,
        );
        let box_end = fw.current_block.clone();
        fw.emit_term(&format!("br label %{l_got}"));
        fw.start_block(&l_got);
        let merged = fw.fresh_reg("jl.mv");
        fw.emit(&format!(
            "{merged} = phi {} [ {}, %{raw_end} ], [ {}, %{box_end} ]",
            elem_storage.ir_name(),
            rv.repr,
            bv.repr
        ));
        (LlvmVal::new(elem_storage, merged), Some(is_box))
    };
    let eok = emit_json_enc_body(catalog, mw, rt, fw, elem, &ev, jbuf, rec_fns);
    if catalog.is_managed(ev.ty)
        && let Some(cond) = drop_cond
    {
        if cond == "true" {
            emit_release_val(catalog, mw, rt, fw, &ev);
        } else {
            let l_rel = fw.fresh_label("jl.rel");
            let l_rdn = fw.fresh_label("jl.rdn");
            fw.emit_term(&format!("br i1 {cond}, label %{l_rel}, label %{l_rdn}"));
            fw.start_block(&l_rel);
            emit_release_val(catalog, mw, rt, fw, &ev);
            fw.emit_term(&format!("br label %{l_rdn}"));
            fw.start_block(&l_rdn);
        }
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
