//! Monomorphized streaming canonical single-line FLN encoder emission.

use std::fmt::Write as _;

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::RuntimeEmitter;
use super::schema_plan::NativeSchemaPlan;
use super::schema_rt::push_ascii;
use super::types::LlvmType;
use super::unboxed::{AggKind, UnboxedCatalog, emit_extract_unboxed_field, emit_unbox_value};

pub(super) fn ensure_fln_text_enc(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    plan: &NativeSchemaPlan,
) -> String {
    let name = format!("__flick_fln_enc_{}", plan.short_hash());
    if !mw.emitted_helpers.insert(name.clone()) {
        return name;
    }
    let val_ty = plan.llvm_type();
    let mut fw = FuncWriter::new();
    fw.start_block("entry");
    let ok = emit_fln_enc_body(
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
    reason = "emits monomorphized canonical single-line FLN encoder matching Fln.try_stringify"
)]
fn emit_fln_enc_body(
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
            push_ascii(mw, fw, jbuf, "()");
            "true".into()
        }
        NativeSchemaPlan::Bool => {
            fw.emit(&format!(
                "call void @flick_jbuf_push_bool(ptr {jbuf}, i1 {})",
                val.repr
            ));
            "true".into()
        }
        NativeSchemaPlan::Int
        | NativeSchemaPlan::Int8
        | NativeSchemaPlan::Int16
        | NativeSchemaPlan::Int64 => {
            let v64 = if val.ty == LlvmType::I64 {
                val.repr.clone()
            } else {
                let r = fw.fresh_reg("fsext");
                fw.emit(&format!(
                    "{r} = sext {} {} to i64",
                    val.ty.ir_name(),
                    val.repr
                ));
                r
            };
            fw.emit(&format!(
                "call void @flick_jbuf_push_i64(ptr {jbuf}, i64 {v64})"
            ));
            match plan {
                NativeSchemaPlan::Int8 => push_ascii(mw, fw, jbuf, "i8"),
                NativeSchemaPlan::Int16 => push_ascii(mw, fw, jbuf, "i16"),
                NativeSchemaPlan::Int64 => push_ascii(mw, fw, jbuf, "i64"),
                _ => {}
            }
            "true".into()
        }
        NativeSchemaPlan::UInt8
        | NativeSchemaPlan::UInt16
        | NativeSchemaPlan::UInt32
        | NativeSchemaPlan::UInt64 => {
            let v64 = if val.ty == LlvmType::I64 {
                val.repr.clone()
            } else {
                let r = fw.fresh_reg("fzext");
                fw.emit(&format!(
                    "{r} = zext {} {} to i64",
                    val.ty.ir_name(),
                    val.repr
                ));
                r
            };
            fw.emit(&format!(
                "call void @flick_jbuf_push_u64(ptr {jbuf}, i64 {v64})"
            ));
            match plan {
                NativeSchemaPlan::UInt8 => push_ascii(mw, fw, jbuf, "u8"),
                NativeSchemaPlan::UInt16 => push_ascii(mw, fw, jbuf, "u16"),
                NativeSchemaPlan::UInt32 => push_ascii(mw, fw, jbuf, "u32"),
                NativeSchemaPlan::UInt64 => push_ascii(mw, fw, jbuf, "u64"),
                _ => {}
            }
            "true".into()
        }
        NativeSchemaPlan::Float => {
            let ok = fw.fresh_reg("ffok");
            fw.emit(&format!(
                "{ok} = call i1 @flick_jbuf_push_fln_f64(ptr {jbuf}, double {})",
                val.repr
            ));
            ok
        }
        NativeSchemaPlan::Float32 => {
            let d = fw.fresh_reg("ffext");
            let ok = fw.fresh_reg("ffok");
            fw.emit(&format!("{d} = fpext float {} to double", val.repr));
            fw.emit(&format!(
                "{ok} = call i1 @flick_jbuf_push_fln_f64(ptr {jbuf}, double {d})"
            ));
            push_ascii(mw, fw, jbuf, "f32");
            ok
        }
        NativeSchemaPlan::String => {
            fw.emit(&format!(
                "call void @flick_jbuf_push_fln_str(ptr {jbuf}, ptr {})",
                val.repr
            ));
            "true".into()
        }
        NativeSchemaPlan::BigInt => {
            rt.require_bigint(mw);
            let s = fw.fresh_reg("fbis");
            fw.emit(&format!(
                "{s} = call ptr @flick_bigint_to_utf16(ptr {})",
                val.repr
            ));
            fw.emit(&format!(
                "call void @flick_jbuf_push_utf16_raw(ptr {jbuf}, ptr {s})"
            ));
            emit_release_val(catalog, mw, rt, fw, &LlvmVal::new(LlvmType::Ptr, s));
            push_ascii(mw, fw, jbuf, "n");
            "true".into()
        }
        NativeSchemaPlan::List {
            elem,
            elem_ty,
            elem_storage,
            elem_size,
            elem_kind,
        } => {
            push_ascii(mw, fw, jbuf, "[");
            let len = fw.fresh_reg("fl.len");
            let data = fw.fresh_reg("fl.data");
            fw.emit(&format!(
                "{len} = call i32 @flick_array_len(ptr {})",
                val.repr
            ));
            fw.emit(&format!(
                "{data} = call ptr @flick_array_data(ptr {})",
                val.repr
            ));
            let i_slot = fw.fresh_reg("fl.ip");
            let ok_slot = fw.fresh_reg("fl.ok");
            fw.emit_alloca(&i_slot, "i32");
            fw.emit_alloca(&ok_slot, "i1");
            fw.emit(&format!("store i32 0, ptr {i_slot}"));
            fw.emit(&format!("store i1 true, ptr {ok_slot}"));
            let l_cond = fw.fresh_label("fl.c");
            let l_body = fw.fresh_label("fl.b");
            let l_sep = fw.fresh_label("fl.s");
            let l_enc = fw.fresh_label("fl.e");
            let l_fail = fw.fresh_label("fl.f");
            let l_exit = fw.fresh_label("fl.end");
            fw.emit_term(&format!("br label %{l_cond}"));
            fw.start_block(&l_cond);
            let i = fw.fresh_reg("fl.i");
            let lt = fw.fresh_reg("fl.lt");
            fw.emit(&format!("{i} = load i32, ptr {i_slot}"));
            fw.emit(&format!("{lt} = icmp slt i32 {i}, {len}"));
            fw.emit_term(&format!("br i1 {lt}, label %{l_body}, label %{l_exit}"));
            fw.start_block(&l_body);
            let gt0 = fw.fresh_reg("fl.g");
            fw.emit(&format!("{gt0} = icmp sgt i32 {i}, 0"));
            fw.emit_term(&format!("br i1 {gt0}, label %{l_sep}, label %{l_enc}"));
            fw.start_block(&l_sep);
            push_ascii(mw, fw, jbuf, ", ");
            fw.emit_term(&format!("br label %{l_enc}"));
            fw.start_block(&l_enc);
            let sz = rt.profile.usize_ir();
            let ix = if sz == "i64" {
                let r = fw.fresh_reg("fl.ix");
                fw.emit(&format!("{r} = zext i32 {i} to i64"));
                r
            } else {
                i.clone()
            };
            let off = fw.fresh_reg("fl.off");
            let slot = fw.fresh_reg("fl.sl");
            fw.emit(&format!("{off} = mul nuw {sz} {ix}, {elem_size}"));
            fw.emit(&format!(
                "{slot} = getelementptr inbounds i8, ptr {data}, {sz} {off}"
            ));
            let (ev, drop_u) = if *elem_kind == 1 {
                let ep = fw.fresh_reg("fl.ep");
                fw.emit(&format!("{ep} = load ptr, ptr {slot}"));
                let pv = LlvmVal::new(LlvmType::Ptr, ep);
                if *elem_ty == LlvmType::Ptr {
                    (pv, false)
                } else {
                    (
                        emit_unbox_value(catalog, mw, rt, fw, &pv, *elem_ty, false),
                        true,
                    )
                }
            } else if *elem_storage == LlvmType::I1 {
                let b8 = fw.fresh_reg("fl.b8");
                let b1 = fw.fresh_reg("fl.b1");
                fw.emit(&format!("{b8} = load i8, ptr {slot}, align 1"));
                fw.emit(&format!("{b1} = trunc i8 {b8} to i1"));
                (LlvmVal::new(LlvmType::I1, b1), false)
            } else {
                let r = fw.fresh_reg("fl.ev");
                fw.emit(&format!(
                    "{r} = load {}, ptr {slot}",
                    elem_storage.ir_name()
                ));
                (LlvmVal::new(*elem_storage, r), false)
            };
            let eok = emit_fln_enc_body(catalog, mw, rt, fw, elem, &ev, jbuf);
            if drop_u {
                emit_release_val(catalog, mw, rt, fw, &ev);
            }
            let ni = fw.fresh_reg("fl.ni");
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
            let out = fw.fresh_reg("fl.res");
            fw.emit(&format!("{out} = load i1, ptr {ok_slot}"));
            let l_cl = fw.fresh_label("fl.cl");
            let l_ret = fw.fresh_label("fl.r");
            fw.emit_term(&format!("br i1 {out}, label %{l_cl}, label %{l_ret}"));
            fw.start_block(&l_cl);
            push_ascii(mw, fw, jbuf, "]");
            fw.emit_term(&format!("br label %{l_ret}"));
            fw.start_block(&l_ret);
            out
        }
        NativeSchemaPlan::Option {
            inner,
            inner_ty,
            opt_ty,
        } => {
            let l_some = fw.fresh_label("fo.s");
            let l_none = fw.fresh_label("fo.n");
            let l_end = fw.fresh_label("fo.end");
            let ok_slot = fw.fresh_reg("fo.ok");
            fw.emit_alloca(&ok_slot, "i1");
            fw.emit(&format!("store i1 true, ptr {ok_slot}"));
            let (is_some, payload) = if let LlvmType::Agg(id) = *opt_ty {
                let fl = fw.fresh_reg("fo.fl");
                let py = fw.fresh_reg("fo.py");
                fw.emit(&format!(
                    "{fl} = extractvalue {} {}, 0",
                    opt_ty.ir_name(),
                    val.repr
                ));
                fw.emit(&format!(
                    "{py} = extractvalue {} {}, 1",
                    opt_ty.ir_name(),
                    val.repr
                ));
                let pty = match &catalog.get(id).kind {
                    AggKind::OptionTag { payload_ty, .. } => *payload_ty,
                    _ => *inner_ty,
                };
                (fl, Some(LlvmVal::new(pty, py)))
            } else {
                let t = rt.emit_load_ctor_tag(fw, val);
                let fl = fw.fresh_reg("fo.fl");
                fw.emit(&format!("{fl} = icmp eq i32 {}, 1", t.repr));
                (fl, None)
            };
            fw.emit_term(&format!(
                "br i1 {is_some}, label %{l_some}, label %{l_none}"
            ));
            fw.start_block(&l_some);
            let pv = payload
                .unwrap_or_else(|| rt.emit_load_aggregate_field(fw, catalog, val, &[*inner_ty], 0));
            let need_p = matches!(
                inner.as_ref(),
                NativeSchemaPlan::Option { .. } | NativeSchemaPlan::Adt { .. }
            );
            push_ascii(mw, fw, jbuf, if need_p { "Some (" } else { "Some " });
            let sok = emit_fln_enc_body(catalog, mw, rt, fw, inner, &pv, jbuf);
            if need_p {
                push_ascii(mw, fw, jbuf, ")");
            }
            fw.emit(&format!("store i1 {sok}, ptr {ok_slot}"));
            fw.emit_term(&format!("br label %{l_end}"));
            fw.start_block(&l_none);
            push_ascii(mw, fw, jbuf, "None");
            fw.emit_term(&format!("br label %{l_end}"));
            fw.start_block(&l_end);
            let out = fw.fresh_reg("fo.res");
            fw.emit(&format!("{out} = load i1, ptr {ok_slot}"));
            out
        }
        NativeSchemaPlan::Record { fields, .. } => {
            if fields.is_empty() {
                push_ascii(mw, fw, jbuf, "{}");
                return "true".into();
            }
            let ftypes: Vec<LlvmType> = fields.iter().map(|(_, _, t)| *t).collect();
            push_ascii(mw, fw, jbuf, "{ ");
            let l_fail = fw.fresh_label("fr.fail");
            let l_end = fw.fresh_label("fr.end");
            let ok_slot = fw.fresh_reg("fr.ok");
            fw.emit_alloca(&ok_slot, "i1");
            fw.emit(&format!("store i1 true, ptr {ok_slot}"));
            for (idx, (label, fp, _)) in fields.iter().enumerate() {
                let prefix = if idx == 0 {
                    format!("{label} = ")
                } else {
                    format!("; {label} = ")
                };
                push_ascii(mw, fw, jbuf, &prefix);
                let fv = match val.ty {
                    LlvmType::Agg(id) => emit_extract_unboxed_field(catalog, fw, val, id, 0, idx),
                    _ => rt.emit_load_aggregate_field(fw, catalog, val, &ftypes, idx),
                };
                let fok = emit_fln_enc_body(catalog, mw, rt, fw, fp, &fv, jbuf);
                if fok != "true" {
                    let l_nx = fw.fresh_label("fr.nx");
                    fw.emit_term(&format!("br i1 {fok}, label %{l_nx}, label %{l_fail}"));
                    fw.start_block(&l_nx);
                }
            }
            push_ascii(mw, fw, jbuf, " }");
            fw.emit_term(&format!("br label %{l_end}"));
            fw.start_block(&l_fail);
            fw.emit(&format!("store i1 false, ptr {ok_slot}"));
            fw.emit_term(&format!("br label %{l_end}"));
            fw.start_block(&l_end);
            let out = fw.fresh_reg("fr.res");
            fw.emit(&format!("{out} = load i1, ptr {ok_slot}"));
            out
        }
        NativeSchemaPlan::Tuple { items, .. } => {
            let ftypes: Vec<LlvmType> = items.iter().map(|(_, t)| *t).collect();
            push_ascii(mw, fw, jbuf, "(");
            for (idx, (ip, _)) in items.iter().enumerate() {
                if idx > 0 {
                    push_ascii(mw, fw, jbuf, ", ");
                }
                let iv = match val.ty {
                    LlvmType::Agg(id) => emit_extract_unboxed_field(catalog, fw, val, id, 0, idx),
                    _ => rt.emit_load_aggregate_field(fw, catalog, val, &ftypes, idx),
                };
                let _ = emit_fln_enc_body(catalog, mw, rt, fw, ip, &iv, jbuf);
            }
            push_ascii(mw, fw, jbuf, if items.len() == 1 { ",)" } else { ")" });
            "true".into()
        }
        _ => "false".into(),
    }
}
