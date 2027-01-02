//! Cross-layout coercion between compatible unboxed aggregate representations.

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::runtime_calls::RuntimeEmitter;
use super::types::{AggId, LlvmType};
use super::unboxed::{AggKind, UnboxedCatalog};
use super::unboxed_emit::{emit_box_value, emit_construct_unboxed, emit_unbox_value};

/// Coerces an unboxed aggregate between two compatible [`AggId`] layouts.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "reconstructs Product, OptionTag, TaggedUniform, and TaggedPacked field-by-field"
)]
pub fn emit_coerce_agg(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    val: &LlvmVal,
    from_id: AggId,
    to_id: AggId,
) -> LlvmVal {
    if from_id == to_id {
        return val.clone();
    }
    let from_layout = catalog.get(from_id).clone();
    let to_layout = catalog.get(to_id).clone();
    let from_name = LlvmType::Agg(from_id).ir_name();
    let to_ty = LlvmType::Agg(to_id);
    let to_name = to_ty.ir_name();

    match (&from_layout.kind, &to_layout.kind) {
        (AggKind::Product, AggKind::Product)
            if from_layout.fields.len() == to_layout.fields.len() =>
        {
            let fields: Vec<LlvmVal> = from_layout
                .fields
                .iter()
                .zip(&to_layout.fields)
                .enumerate()
                .map(|(i, (&fty, &tty))| {
                    let r = fw.fresh_reg("ac.f");
                    fw.emit(&format!("{r} = extractvalue {from_name} {}, {i}", val.repr));
                    emit_coerce_any(catalog, mw, rt, fw, &LlvmVal::new(fty, r), tty)
                })
                .collect();
            emit_construct_unboxed(catalog, fw, to_id, 0, &fields)
        }
        (
            AggKind::OptionTag {
                payload_ty: from_pay,
                ..
            },
            AggKind::OptionTag {
                payload_tag,
                payload_ty: to_pay,
                ..
            },
        ) => {
            let slot = fw.fresh_reg("ac.oslot");
            fw.emit_alloca(&slot, &to_name);
            fw.emit(&format!("store {to_name} zeroinitializer, ptr {slot}"));
            let flag = fw.fresh_reg("ac.flag");
            let lbl_pay = fw.fresh_label("ac.pay");
            let lbl_done = fw.fresh_label("ac.done");
            fw.emit(&format!(
                "{flag} = extractvalue {from_name} {}, 0",
                val.repr
            ));
            fw.emit_term(&format!(
                "br i1 {flag}, label %{lbl_pay}, label %{lbl_done}"
            ));
            fw.start_block(&lbl_pay);
            let raw_p = fw.fresh_reg("ac.p");
            fw.emit(&format!(
                "{raw_p} = extractvalue {from_name} {}, 1",
                val.repr
            ));
            let coerced_p = emit_coerce_any(
                catalog,
                mw,
                rt,
                fw,
                &LlvmVal::new(*from_pay, raw_p),
                *to_pay,
            );
            let built = emit_construct_unboxed(catalog, fw, to_id, *payload_tag, &[coerced_p]);
            fw.emit(&format!("store {to_name} {}, ptr {slot}", built.repr));
            fw.emit_term(&format!("br label %{lbl_done}"));
            fw.start_block(&lbl_done);
            let out = fw.fresh_reg("ac.ores");
            fw.emit(&format!("{out} = load {to_name}, ptr {slot}"));
            LlvmVal::new(to_ty, out)
        }
        (AggKind::TaggedUniform { ctor_arities }, AggKind::TaggedUniform { .. })
            if from_layout.fields.len() == to_layout.fields.len() =>
        {
            let slot = fw.fresh_reg("ac.tslot");
            fw.emit_alloca(&slot, &to_name);
            fw.emit(&format!("store {to_name} zeroinitializer, ptr {slot}"));
            let tag = fw.fresh_reg("ac.tag");
            fw.emit(&format!("{tag} = extractvalue {from_name} {}, 0", val.repr));
            let lbl_done = fw.fresh_label("ac.tdone");
            for (&ctor_tag, &arity) in ctor_arities {
                let is_t = fw.fresh_reg("ac.ist");
                let lbl_arm = fw.fresh_label("ac.tarm");
                let lbl_next = fw.fresh_label("ac.tnext");
                fw.emit(&format!("{is_t} = icmp eq i32 {tag}, {ctor_tag}"));
                fw.emit_term(&format!(
                    "br i1 {is_t}, label %{lbl_arm}, label %{lbl_next}"
                ));
                fw.start_block(&lbl_arm);
                let mut fields = Vec::with_capacity(arity);
                for fidx in 0..arity {
                    let fty = from_layout.fields[fidx + 1];
                    let tty = to_layout.fields[fidx + 1];
                    let raw = fw.fresh_reg("ac.tf");
                    fw.emit(&format!(
                        "{raw} = extractvalue {from_name} {}, {}",
                        val.repr,
                        fidx + 1
                    ));
                    fields.push(emit_coerce_any(
                        catalog,
                        mw,
                        rt,
                        fw,
                        &LlvmVal::new(fty, raw),
                        tty,
                    ));
                }
                let built = emit_construct_unboxed(catalog, fw, to_id, ctor_tag, &fields);
                fw.emit(&format!("store {to_name} {}, ptr {slot}", built.repr));
                fw.emit_term(&format!("br label %{lbl_done}"));
                fw.start_block(&lbl_next);
            }
            fw.emit_term(&format!("br label %{lbl_done}"));
            fw.start_block(&lbl_done);
            let out = fw.fresh_reg("ac.tres");
            fw.emit(&format!("{out} = load {to_name}, ptr {slot}"));
            LlvmVal::new(to_ty, out)
        }
        _ => {
            let boxed = emit_box_value(catalog, mw, rt, fw, val);
            emit_unbox_value(catalog, mw, rt, fw, &boxed, to_ty, true)
        }
    }
}

fn emit_coerce_any(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    val: &LlvmVal,
    target: LlvmType,
) -> LlvmVal {
    if val.ty == target {
        return val.clone();
    }
    match (val.ty, target) {
        (LlvmType::Agg(a), LlvmType::Agg(b)) => emit_coerce_agg(catalog, mw, rt, fw, val, a, b),
        (_, LlvmType::Ptr) => emit_box_value(catalog, mw, rt, fw, val),
        (LlvmType::Ptr, t) => emit_unbox_value(catalog, mw, rt, fw, val, t, true),
        (a, b) if a.int_bits().is_some() && b.int_bits().is_some() => {
            let ab = a.int_bits().unwrap_or(32);
            let bb = b.int_bits().unwrap_or(32);
            let r = fw.fresh_reg("ac.cast");
            let op = if ab < bb { "sext" } else { "trunc" };
            fw.emit(&format!(
                "{r} = {op} {} {} to {}",
                a.ir_name(),
                val.repr,
                b.ir_name()
            ));
            LlvmVal::new(b, r)
        }
        _ => val.clone(),
    }
}
