//! Structural equality for unboxed aggregates.

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::runtime_calls::{RuntimeEmitter, TAG_UTF16};
use super::types::{AggId, LlvmType};
use super::unboxed::{AggKind, UnboxedCatalog};
use super::unboxed_emit::emit_extract_unboxed_field;

/// Emits structural equality (`SameValueZero` on floats, UTF-16 equality on strings,
/// recursive field comparison on unboxed aggregates) for `LlvmType::Agg` values.
#[must_use]
pub fn emit_unboxed_eq(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    lhs: &LlvmVal,
    rhs: &LlvmVal,
    negate: bool,
) -> LlvmVal {
    let eq = emit_val_eq_inner(catalog, mw, rt, fw, lhs, rhs);
    if negate {
        let ne = fw.fresh_reg("agne");
        fw.emit(&format!("{ne} = xor i1 {}, true", eq.repr));
        LlvmVal::new(LlvmType::I1, ne)
    } else {
        eq
    }
}

fn emit_val_eq_inner(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    lhs: &LlvmVal,
    rhs: &LlvmVal,
) -> LlvmVal {
    let ir = lhs.ty.ir_name();
    match lhs.ty {
        LlvmType::I1 | LlvmType::I8 | LlvmType::I16 | LlvmType::I32 | LlvmType::I64 => {
            let cmp = fw.fresh_reg("aeq.i");
            fw.emit(&format!("{cmp} = icmp eq {ir} {}, {}", lhs.repr, rhs.repr));
            LlvmVal::new(LlvmType::I1, cmp)
        }
        LlvmType::F32 | LlvmType::F64 => {
            let oeq = fw.fresh_reg("aeq.feq");
            let a_nan = fw.fresh_reg("aeq.an");
            let b_nan = fw.fresh_reg("aeq.bn");
            let both_nan = fw.fresh_reg("aeq.nan");
            let svz = fw.fresh_reg("aeq.svz");
            fw.emit(&format!("{oeq} = fcmp oeq {ir} {}, {}", lhs.repr, rhs.repr));
            fw.emit(&format!(
                "{a_nan} = fcmp uno {ir} {}, {}",
                lhs.repr, lhs.repr
            ));
            fw.emit(&format!(
                "{b_nan} = fcmp uno {ir} {}, {}",
                rhs.repr, rhs.repr
            ));
            fw.emit(&format!("{both_nan} = and i1 {a_nan}, {b_nan}"));
            fw.emit(&format!("{svz} = or i1 {oeq}, {both_nan}"));
            LlvmVal::new(LlvmType::I1, svz)
        }
        LlvmType::Ptr => emit_ptr_eq(mw, rt, fw, lhs, rhs),
        LlvmType::Agg(agg_id) => emit_agg_eq(catalog, mw, rt, fw, agg_id, lhs, rhs),
    }
}

fn emit_ptr_eq(
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    lhs: &LlvmVal,
    rhs: &LlvmVal,
) -> LlvmVal {
    let slot = fw.fresh_reg("peq.slot");
    fw.emit_alloca(&slot, "i1");
    fw.emit(&format!("store i1 false, ptr {slot}"));
    let same = fw.fresh_reg("peq.same");
    let lbl_true = fw.fresh_label("peq.true");
    let lbl_chk_null = fw.fresh_label("peq.null");
    let lbl_chk_tag = fw.fresh_label("peq.tag");
    let lbl_str = fw.fresh_label("peq.str");
    let lbl_done = fw.fresh_label("peq.done");
    fw.emit(&format!("{same} = icmp eq ptr {}, {}", lhs.repr, rhs.repr));
    fw.emit_term(&format!(
        "br i1 {same}, label %{lbl_true}, label %{lbl_chk_null}"
    ));

    fw.start_block(&lbl_true);
    fw.emit(&format!("store i1 true, ptr {slot}"));
    fw.emit_term(&format!("br label %{lbl_done}"));

    fw.start_block(&lbl_chk_null);
    let ln = fw.fresh_reg("peq.ln");
    let rn = fw.fresh_reg("peq.rn");
    let any_n = fw.fresh_reg("peq.anyn");
    fw.emit(&format!("{ln} = icmp eq ptr {}, null", lhs.repr));
    fw.emit(&format!("{rn} = icmp eq ptr {}, null", rhs.repr));
    fw.emit(&format!("{any_n} = or i1 {ln}, {rn}"));
    fw.emit_term(&format!(
        "br i1 {any_n}, label %{lbl_done}, label %{lbl_chk_tag}"
    ));

    fw.start_block(&lbl_chk_tag);
    rt.require_rc(mw);
    let lt_ptr = fw.fresh_reg("peq.ltp");
    let rt_ptr = fw.fresh_reg("peq.rtp");
    let lt = fw.fresh_reg("peq.lt");
    let rtv = fw.fresh_reg("peq.rt");
    let l_str = fw.fresh_reg("peq.ls");
    let r_str = fw.fresh_reg("peq.rs");
    let both_str = fw.fresh_reg("peq.bs");
    fw.emit(&format!(
        "{lt_ptr} = getelementptr inbounds %flick_header, ptr {}, i32 0, i32 1",
        lhs.repr
    ));
    fw.emit(&format!(
        "{rt_ptr} = getelementptr inbounds %flick_header, ptr {}, i32 0, i32 1",
        rhs.repr
    ));
    fw.emit(&format!("{lt} = load i16, ptr {lt_ptr}"));
    fw.emit(&format!("{rtv} = load i16, ptr {rt_ptr}"));
    fw.emit(&format!("{l_str} = icmp eq i16 {lt}, {TAG_UTF16}"));
    fw.emit(&format!("{r_str} = icmp eq i16 {rtv}, {TAG_UTF16}"));
    fw.emit(&format!("{both_str} = and i1 {l_str}, {r_str}"));
    fw.emit_term(&format!(
        "br i1 {both_str}, label %{lbl_str}, label %{lbl_done}"
    ));

    fw.start_block(&lbl_str);
    let seq = rt.emit_utf16_eq(mw, fw, lhs, rhs, false);
    fw.emit(&format!("store i1 {}, ptr {slot}", seq.repr));
    fw.emit_term(&format!("br label %{lbl_done}"));

    fw.start_block(&lbl_done);
    let out = fw.fresh_reg("peq.res");
    fw.emit(&format!("{out} = load i1, ptr {slot}"));
    LlvmVal::new(LlvmType::I1, out)
}

#[expect(
    clippy::too_many_lines,
    reason = "emits short-circuit structural equality over Product, OptionTag, TaggedUniform, and TaggedPacked"
)]
fn emit_agg_eq(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    agg_id: AggId,
    lhs: &LlvmVal,
    rhs: &LlvmVal,
) -> LlvmVal {
    let layout = catalog.get(agg_id);
    let agg_name = LlvmType::Agg(agg_id).ir_name();
    let slot = fw.fresh_reg("aeq.slot");
    fw.emit_alloca(&slot, "i1");
    fw.emit(&format!("store i1 false, ptr {slot}"));
    let lbl_done = fw.fresh_label("aeq.done");

    match &layout.kind {
        AggKind::Product => {
            for (idx, &fty) in layout.fields.iter().enumerate() {
                let lf = fw.fresh_reg("aeq.lf");
                let rf = fw.fresh_reg("aeq.rf");
                fw.emit(&format!(
                    "{lf} = extractvalue {agg_name} {}, {idx}",
                    lhs.repr
                ));
                fw.emit(&format!(
                    "{rf} = extractvalue {agg_name} {}, {idx}",
                    rhs.repr
                ));
                let feq = emit_val_eq_inner(
                    catalog,
                    mw,
                    rt,
                    fw,
                    &LlvmVal::new(fty, lf),
                    &LlvmVal::new(fty, rf),
                );
                let lbl_next = fw.fresh_label("aeq.next");
                fw.emit_term(&format!(
                    "br i1 {}, label %{lbl_next}, label %{lbl_done}",
                    feq.repr
                ));
                fw.start_block(&lbl_next);
            }
            fw.emit(&format!("store i1 true, ptr {slot}"));
            fw.emit_term(&format!("br label %{lbl_done}"));
        }
        AggKind::OptionTag { payload_ty, .. } => {
            let lt = fw.fresh_reg("aeq.lt");
            let rt_tag = fw.fresh_reg("aeq.rt");
            let same_tag = fw.fresh_reg("aeq.st");
            let lbl_same = fw.fresh_label("aeq.same");
            let lbl_payload = fw.fresh_label("aeq.some");
            let lbl_empty = fw.fresh_label("aeq.none");
            fw.emit(&format!("{lt} = extractvalue {agg_name} {}, 0", lhs.repr));
            fw.emit(&format!(
                "{rt_tag} = extractvalue {agg_name} {}, 0",
                rhs.repr
            ));
            fw.emit(&format!("{same_tag} = icmp eq i1 {lt}, {rt_tag}"));
            fw.emit_term(&format!(
                "br i1 {same_tag}, label %{lbl_same}, label %{lbl_done}"
            ));

            fw.start_block(&lbl_same);
            fw.emit_term(&format!(
                "br i1 {lt}, label %{lbl_payload}, label %{lbl_empty}"
            ));

            fw.start_block(&lbl_empty);
            fw.emit(&format!("store i1 true, ptr {slot}"));
            fw.emit_term(&format!("br label %{lbl_done}"));

            fw.start_block(&lbl_payload);
            let lp = fw.fresh_reg("aeq.lp");
            let rp = fw.fresh_reg("aeq.rp");
            fw.emit(&format!("{lp} = extractvalue {agg_name} {}, 1", lhs.repr));
            fw.emit(&format!("{rp} = extractvalue {agg_name} {}, 1", rhs.repr));
            let peq = emit_val_eq_inner(
                catalog,
                mw,
                rt,
                fw,
                &LlvmVal::new(*payload_ty, lp),
                &LlvmVal::new(*payload_ty, rp),
            );
            fw.emit(&format!("store i1 {}, ptr {slot}", peq.repr));
            fw.emit_term(&format!("br label %{lbl_done}"));
        }
        AggKind::TaggedUniform { ctor_arities } => {
            let lt = fw.fresh_reg("aeq.lt");
            let rt_tag = fw.fresh_reg("aeq.rt");
            let same_tag = fw.fresh_reg("aeq.st");
            let lbl_same = fw.fresh_label("aeq.same");
            fw.emit(&format!("{lt} = extractvalue {agg_name} {}, 0", lhs.repr));
            fw.emit(&format!(
                "{rt_tag} = extractvalue {agg_name} {}, 0",
                rhs.repr
            ));
            fw.emit(&format!("{same_tag} = icmp eq i32 {lt}, {rt_tag}"));
            fw.emit_term(&format!(
                "br i1 {same_tag}, label %{lbl_same}, label %{lbl_done}"
            ));

            fw.start_block(&lbl_same);
            for (&tag, &arity) in ctor_arities {
                let is_tag = fw.fresh_reg("aeq.ist");
                let lbl_arm = fw.fresh_label("aeq.arm");
                let lbl_other = fw.fresh_label("aeq.oth");
                fw.emit(&format!("{is_tag} = icmp eq i32 {lt}, {tag}"));
                fw.emit_term(&format!(
                    "br i1 {is_tag}, label %{lbl_arm}, label %{lbl_other}"
                ));
                fw.start_block(&lbl_arm);
                for fidx in 0..arity {
                    let fty = layout.fields[fidx + 1];
                    let lf = fw.fresh_reg("aeq.lf");
                    let rf = fw.fresh_reg("aeq.rf");
                    fw.emit(&format!(
                        "{lf} = extractvalue {agg_name} {}, {}",
                        lhs.repr,
                        fidx + 1
                    ));
                    fw.emit(&format!(
                        "{rf} = extractvalue {agg_name} {}, {}",
                        rhs.repr,
                        fidx + 1
                    ));
                    let feq = emit_val_eq_inner(
                        catalog,
                        mw,
                        rt,
                        fw,
                        &LlvmVal::new(fty, lf),
                        &LlvmVal::new(fty, rf),
                    );
                    let lbl_next = fw.fresh_label("aeq.fn");
                    fw.emit_term(&format!(
                        "br i1 {}, label %{lbl_next}, label %{lbl_done}",
                        feq.repr
                    ));
                    fw.start_block(&lbl_next);
                }
                fw.emit(&format!("store i1 true, ptr {slot}"));
                fw.emit_term(&format!("br label %{lbl_done}"));
                fw.start_block(&lbl_other);
            }
            fw.emit_term(&format!("br label %{lbl_done}"));
        }
        AggKind::TaggedPacked { ctor_fields } => {
            let lt = fw.fresh_reg("aeq.lt");
            let rt_tag = fw.fresh_reg("aeq.rt");
            let same_tag = fw.fresh_reg("aeq.st");
            let lbl_same = fw.fresh_label("aeq.same");
            fw.emit(&format!("{lt} = extractvalue {agg_name} {}, 0", lhs.repr));
            fw.emit(&format!(
                "{rt_tag} = extractvalue {agg_name} {}, 0",
                rhs.repr
            ));
            fw.emit(&format!("{same_tag} = icmp eq i32 {lt}, {rt_tag}"));
            fw.emit_term(&format!(
                "br i1 {same_tag}, label %{lbl_same}, label %{lbl_done}"
            ));

            fw.start_block(&lbl_same);
            for (&tag, ftypes) in ctor_fields {
                let is_tag = fw.fresh_reg("aeq.ist");
                let lbl_arm = fw.fresh_label("aeq.arm");
                let lbl_other = fw.fresh_label("aeq.oth");
                fw.emit(&format!("{is_tag} = icmp eq i32 {lt}, {tag}"));
                fw.emit_term(&format!(
                    "br i1 {is_tag}, label %{lbl_arm}, label %{lbl_other}"
                ));
                fw.start_block(&lbl_arm);
                for fidx in 0..ftypes.len() {
                    let lf = emit_extract_unboxed_field(catalog, fw, lhs, agg_id, tag, fidx);
                    let rf = emit_extract_unboxed_field(catalog, fw, rhs, agg_id, tag, fidx);
                    let feq = emit_val_eq_inner(catalog, mw, rt, fw, &lf, &rf);
                    let lbl_next = fw.fresh_label("aeq.fn");
                    fw.emit_term(&format!(
                        "br i1 {}, label %{lbl_next}, label %{lbl_done}",
                        feq.repr
                    ));
                    fw.start_block(&lbl_next);
                }
                fw.emit(&format!("store i1 true, ptr {slot}"));
                fw.emit_term(&format!("br label %{lbl_done}"));
                fw.start_block(&lbl_other);
            }
            fw.emit_term(&format!("br label %{lbl_done}"));
        }
    }

    fw.start_block(&lbl_done);
    let out = fw.fresh_reg("aeq.res");
    fw.emit(&format!("{out} = load i1, ptr {slot}"));
    LlvmVal::new(LlvmType::I1, out)
}
