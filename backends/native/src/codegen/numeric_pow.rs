//! Full-width wrapping integer binary exponentiation matching `numeric-policy.md`.

use super::ir_writer::FuncWriter;
use super::numeric::LlvmVal;
use super::types::LlvmType;

/// Emits full-width wrapping binary exponentiation matching `numeric-policy.md`.
pub(super) fn emit_int_pow(
    fw: &mut FuncWriter,
    ty: LlvmType,
    signed: bool,
    lhs: &str,
    rhs: &str,
) -> LlvmVal {
    let ir = ty.ir_name();
    let acc_slot = fw.fresh_reg("pow.acc");
    let base_slot = fw.fresh_reg("pow.base");
    let exp_slot = fw.fresh_reg("pow.exp");
    fw.emit_alloca(&acc_slot, &ir);
    fw.emit_alloca(&base_slot, &ir);
    fw.emit_alloca(&exp_slot, &ir);
    fw.emit(&format!("store {ir} 1, ptr {acc_slot}"));
    fw.emit(&format!("store {ir} {lhs}, ptr {base_slot}"));
    fw.emit(&format!("store {ir} {rhs}, ptr {exp_slot}"));

    let lbl_loop = fw.fresh_label("pow.loop");
    let lbl_body = fw.fresh_label("pow.body");
    let lbl_done = fw.fresh_label("pow.done");

    if signed {
        let is_neg = fw.fresh_reg("pow.neg");
        let lbl_neg = fw.fresh_label("pow.handle_neg");
        fw.emit(&format!("{is_neg} = icmp slt {ir} {rhs}, 0"));
        fw.emit_term(&format!(
            "br i1 {is_neg}, label %{lbl_neg}, label %{lbl_loop}"
        ));

        fw.start_block(&lbl_neg);
        let is_one = fw.fresh_reg("pow.isone");
        let is_m1 = fw.fresh_reg("pow.ism1");
        let exp_odd = fw.fresh_reg("pow.odd");
        let exp_bit = fw.fresh_reg("pow.bit");
        let m1_val = fw.fresh_reg("pow.m1val");
        let neg_res1 = fw.fresh_reg("pow.nres1");
        let neg_res = fw.fresh_reg("pow.nres");
        fw.emit(&format!("{is_one} = icmp eq {ir} {lhs}, 1"));
        fw.emit(&format!("{is_m1} = icmp eq {ir} {lhs}, -1"));
        fw.emit(&format!("{exp_bit} = and {ir} {rhs}, 1"));
        fw.emit(&format!("{exp_odd} = icmp ne {ir} {exp_bit}, 0"));
        fw.emit(&format!("{m1_val} = select i1 {exp_odd}, {ir} -1, {ir} 1"));
        fw.emit(&format!(
            "{neg_res1} = select i1 {is_m1}, {ir} {m1_val}, {ir} 0"
        ));
        fw.emit(&format!(
            "{neg_res} = select i1 {is_one}, {ir} 1, {ir} {neg_res1}"
        ));
        fw.emit(&format!("store {ir} {neg_res}, ptr {acc_slot}"));
        fw.emit_term(&format!("br label %{lbl_done}"));
    } else {
        fw.emit_term(&format!("br label %{lbl_loop}"));
    }

    fw.start_block(&lbl_loop);
    let e_cur = fw.fresh_reg("pow.e");
    let cond = fw.fresh_reg("pow.cond");
    fw.emit(&format!("{e_cur} = load {ir}, ptr {exp_slot}"));
    fw.emit(&format!("{cond} = icmp ne {ir} {e_cur}, 0"));
    fw.emit_term(&format!(
        "br i1 {cond}, label %{lbl_body}, label %{lbl_done}"
    ));

    fw.start_block(&lbl_body);
    let b_cur = fw.fresh_reg("pow.b");
    let a_cur = fw.fresh_reg("pow.a");
    let low = fw.fresh_reg("pow.low");
    let is_odd = fw.fresh_reg("pow.isodd");
    let a_mul = fw.fresh_reg("pow.amul");
    let a_next = fw.fresh_reg("pow.anext");
    let b_next = fw.fresh_reg("pow.bnext");
    let e_next = fw.fresh_reg("pow.enext");
    fw.emit(&format!("{b_cur} = load {ir}, ptr {base_slot}"));
    fw.emit(&format!("{a_cur} = load {ir}, ptr {acc_slot}"));
    fw.emit(&format!("{low} = and {ir} {e_cur}, 1"));
    fw.emit(&format!("{is_odd} = icmp ne {ir} {low}, 0"));
    fw.emit(&format!("{a_mul} = mul {ir} {a_cur}, {b_cur}"));
    fw.emit(&format!(
        "{a_next} = select i1 {is_odd}, {ir} {a_mul}, {ir} {a_cur}"
    ));
    fw.emit(&format!("{b_next} = mul {ir} {b_cur}, {b_cur}"));
    fw.emit(&format!("{e_next} = lshr {ir} {e_cur}, 1"));
    fw.emit(&format!("store {ir} {a_next}, ptr {acc_slot}"));
    fw.emit(&format!("store {ir} {b_next}, ptr {base_slot}"));
    fw.emit(&format!("store {ir} {e_next}, ptr {exp_slot}"));
    fw.emit_term(&format!("br label %{lbl_loop}"));

    fw.start_block(&lbl_done);
    let out = fw.fresh_reg("pow.out");
    fw.emit(&format!("{out} = load {ir}, ptr {acc_slot}"));
    LlvmVal::new(ty, out)
}
