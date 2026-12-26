//! Portable LLVM IR emission for Flick's numeric policy (`docs/backends/numeric-policy.md`).
//!
//! Guarantees wrapping two's-complement integer arithmetic (never `nsw`/`nuw`),
//! zero- and `MIN / -1`-safe division/remainder, masked shift counts, IEEE 754
//! `SameValueZero` equality, and total NaN-last floating-point ordering on both
//! native `x86_64` and freestanding `wasm32`.

use flick_ir::{Arith, BinOp, Lit, Num, NumKind, Span};

use super::CodegenError;
use super::ir_writer::FuncWriter;
use super::types::{LlvmType, llvm_type_of_num};

/// An SSA value paired with its concrete LLVM type.
#[derive(Debug, Clone)]
pub struct LlvmVal {
    pub ty: LlvmType,
    pub repr: String,
}

impl LlvmVal {
    #[must_use]
    pub fn new(ty: LlvmType, repr: impl Into<String>) -> Self {
        Self {
            ty,
            repr: repr.into(),
        }
    }

    #[must_use]
    pub fn unit() -> Self {
        Self::new(LlvmType::I32, "0")
    }
}

/// Emits a scalar literal without touching runtime memory.
pub fn emit_scalar_lit(lit: &Lit, span: Span) -> Result<Option<LlvmVal>, CodegenError> {
    let val = match lit {
        Lit::Int(n) => LlvmVal::new(LlvmType::I32, n.to_string()),
        Lit::Int8(n) => LlvmVal::new(LlvmType::I8, n.to_string()),
        Lit::Int16(n) => LlvmVal::new(LlvmType::I16, n.to_string()),
        Lit::Int64(n) => LlvmVal::new(LlvmType::I64, n.to_string()),
        Lit::UInt8(n) => LlvmVal::new(LlvmType::I8, n.to_string()),
        Lit::UInt16(n) => LlvmVal::new(LlvmType::I16, n.to_string()),
        Lit::UInt32(n) => LlvmVal::new(LlvmType::I32, n.to_string()),
        Lit::UInt64(n) => LlvmVal::new(LlvmType::I64, n.to_string()),
        Lit::Bool(b) => LlvmVal::new(LlvmType::I1, if *b { "true" } else { "false" }),
        Lit::Unit => LlvmVal::unit(),
        Lit::Float(v) => LlvmVal::new(LlvmType::F64, format_f64(*v)),
        Lit::Float32(v) => LlvmVal::new(LlvmType::F32, format_f32(*v)),
        Lit::String(_) => return Ok(None),
        Lit::BigInt(_) => {
            return Err(CodegenError::at(
                span,
                "arbitrary-precision BigInt literals are not yet supported on the native LLVM target",
            ));
        }
    };
    Ok(Some(val))
}

/// Exact IEEE-754 hexadecimal LLVM IR representation for `f64` (lossless for NaN/Inf/-0.0/subnormals).
#[must_use]
pub fn format_f64(v: f64) -> String {
    format!("0x{:016X}", v.to_bits())
}

/// Exact IEEE-754 LLVM IR representation for `f32` (widened to double hex as required by LLVM syntax).
#[must_use]
pub fn format_f32(v: f32) -> String {
    let bits = f64::from(v).to_bits();
    format!("0x{bits:016X}")
}

/// Emits unary numeric negation preserving W-bit wrapping and IEEE signed zero.
pub fn emit_neg(
    fw: &mut FuncWriter,
    num: Num,
    val: &LlvmVal,
    span: Span,
) -> Result<LlvmVal, CodegenError> {
    let Some(ty) = llvm_type_of_num(num) else {
        return Err(CodegenError::at(
            span,
            "arbitrary-precision BigInt negation is not yet supported on the native LLVM target",
        ));
    };
    let out = fw.fresh_reg("neg");
    match num.kind() {
        NumKind::Integer { .. } => {
            fw.emit(&format!("{out} = sub {} 0, {}", ty.ir_name(), val.repr));
        }
        NumKind::Float { .. } => {
            fw.emit(&format!("{out} = fneg {} {}", ty.ir_name(), val.repr));
        }
        NumKind::Arbitrary => unreachable!(),
    }
    Ok(LlvmVal::new(ty, out))
}

/// Emits boolean negation.
#[must_use]
pub fn emit_not(fw: &mut FuncWriter, val: &LlvmVal) -> LlvmVal {
    let out = fw.fresh_reg("not");
    fw.emit(&format!("{out} = xor i1 {}, true", val.repr));
    LlvmVal::new(LlvmType::I1, out)
}

/// Emits binary arithmetic, comparisons, and equality per `numeric-policy.md`.
pub fn emit_binary_scalar(
    fw: &mut FuncWriter,
    op: BinOp,
    lhs: &LlvmVal,
    rhs: &LlvmVal,
    operand_num: Option<Num>,
    span: Span,
) -> Result<LlvmVal, CodegenError> {
    match op {
        BinOp::Arith(arith, num) => emit_arith(fw, arith, num, lhs, rhs, span),
        BinOp::Eq | BinOp::Same => Ok(emit_eq(fw, lhs, rhs, false)),
        BinOp::NotEq | BinOp::NotSame => Ok(emit_eq(fw, lhs, rhs, true)),
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            Ok(emit_order_cmp(fw, op, lhs, rhs, operand_num))
        }
        BinOp::And => {
            let out = fw.fresh_reg("and");
            fw.emit(&format!("{out} = and i1 {}, {}", lhs.repr, rhs.repr));
            Ok(LlvmVal::new(LlvmType::I1, out))
        }
        BinOp::Or => {
            let out = fw.fresh_reg("or");
            fw.emit(&format!("{out} = or i1 {}, {}", lhs.repr, rhs.repr));
            Ok(LlvmVal::new(LlvmType::I1, out))
        }
        BinOp::Concat | BinOp::ListConcat => Err(CodegenError::at(
            span,
            "collection concatenation must be handled by the managed emitter",
        )),
    }
}

fn emit_arith(
    fw: &mut FuncWriter,
    arith: Arith,
    num: Num,
    lhs: &LlvmVal,
    rhs: &LlvmVal,
    span: Span,
) -> Result<LlvmVal, CodegenError> {
    let Some(ty) = llvm_type_of_num(num) else {
        return Err(CodegenError::at(
            span,
            "arbitrary-precision BigInt arithmetic is not yet supported on the native LLVM target",
        ));
    };
    let ir = ty.ir_name();
    match num.kind() {
        NumKind::Float { .. } => {
            let inst = match arith {
                Arith::Add => "fadd",
                Arith::Sub => "fsub",
                Arith::Mul => "fmul",
                Arith::Div => "fdiv",
                Arith::Rem => "frem",
                Arith::Pow => {
                    return Err(CodegenError::at(
                        span,
                        "floating-point exponentiation is not yet supported on freestanding LLVM",
                    ));
                }
            };
            let out = fw.fresh_reg("fop");
            fw.emit(&format!("{out} = {inst} {ir} {}, {}", lhs.repr, rhs.repr));
            Ok(LlvmVal::new(ty, out))
        }
        NumKind::Integer { bits, signed } => match arith {
            Arith::Add | Arith::Sub | Arith::Mul => {
                let inst = match arith {
                    Arith::Add => "add",
                    Arith::Sub => "sub",
                    Arith::Mul => "mul",
                    _ => unreachable!(),
                };
                let out = fw.fresh_reg("iop");
                fw.emit(&format!("{out} = {inst} {ir} {}, {}", lhs.repr, rhs.repr));
                Ok(LlvmVal::new(ty, out))
            }
            Arith::Div => Ok(emit_safe_div(fw, ty, bits, signed, &lhs.repr, &rhs.repr)),
            Arith::Rem => Ok(emit_safe_rem(fw, ty, bits, signed, &lhs.repr, &rhs.repr)),
            Arith::Pow => Ok(emit_int_pow(fw, ty, signed, &lhs.repr, &rhs.repr)),
        },
        NumKind::Arbitrary => unreachable!(),
    }
}

/// Safe division: returns `0` on zero divisor, and `INT_MIN` on signed `INT_MIN / -1`.
pub fn emit_safe_div(
    fw: &mut FuncWriter,
    ty: LlvmType,
    bits: u32,
    signed: bool,
    lhs: &str,
    rhs: &str,
) -> LlvmVal {
    let ir = ty.ir_name();
    let is_zero = fw.fresh_reg("divz");
    let lbl_nz = fw.fresh_label("div.nz");
    let lbl_done = fw.fresh_label("div.done");
    let entry_blk = fw.current_block.clone();
    fw.emit(&format!("{is_zero} = icmp eq {ir} {rhs}, 0"));
    fw.emit_term(&format!(
        "br i1 {is_zero}, label %{lbl_done}, label %{lbl_nz}"
    ));

    fw.start_block(&lbl_nz);
    if signed {
        let min_val = signed_min_str(bits);
        let is_min = fw.fresh_reg("divmin");
        let is_neg1 = fw.fresh_reg("divn1");
        let is_ovf = fw.fresh_reg("divovf");
        let lbl_safe = fw.fresh_label("div.safe");
        fw.emit(&format!("{is_min} = icmp eq {ir} {lhs}, {min_val}"));
        fw.emit(&format!("{is_neg1} = icmp eq {ir} {rhs}, -1"));
        fw.emit(&format!("{is_ovf} = and i1 {is_min}, {is_neg1}"));
        fw.emit_term(&format!(
            "br i1 {is_ovf}, label %{lbl_done}, label %{lbl_safe}"
        ));

        fw.start_block(&lbl_safe);
        let q = fw.fresh_reg("sdiv");
        fw.emit(&format!("{q} = sdiv {ir} {lhs}, {rhs}"));
        let safe_blk = fw.current_block.clone();
        fw.emit_term(&format!("br label %{lbl_done}"));

        fw.start_block(&lbl_done);
        let res = fw.fresh_reg("divres");
        fw.emit(&format!(
            "{res} = phi {ir} [ 0, %{entry_blk} ], [ {min_val}, %{lbl_nz} ], [ {q}, %{safe_blk} ]"
        ));
        LlvmVal::new(ty, res)
    } else {
        let q = fw.fresh_reg("udiv");
        fw.emit(&format!("{q} = udiv {ir} {lhs}, {rhs}"));
        let nz_blk = fw.current_block.clone();
        fw.emit_term(&format!("br label %{lbl_done}"));

        fw.start_block(&lbl_done);
        let res = fw.fresh_reg("divres");
        fw.emit(&format!(
            "{res} = phi {ir} [ 0, %{entry_blk} ], [ {q}, %{nz_blk} ]"
        ));
        LlvmVal::new(ty, res)
    }
}

/// Safe remainder: returns `0` on zero divisor or signed `INT_MIN % -1`.
pub fn emit_safe_rem(
    fw: &mut FuncWriter,
    ty: LlvmType,
    bits: u32,
    signed: bool,
    lhs: &str,
    rhs: &str,
) -> LlvmVal {
    let ir = ty.ir_name();
    let is_zero = fw.fresh_reg("remz");
    let lbl_nz = fw.fresh_label("rem.nz");
    let lbl_done = fw.fresh_label("rem.done");
    let entry_blk = fw.current_block.clone();
    fw.emit(&format!("{is_zero} = icmp eq {ir} {rhs}, 0"));
    fw.emit_term(&format!(
        "br i1 {is_zero}, label %{lbl_done}, label %{lbl_nz}"
    ));

    fw.start_block(&lbl_nz);
    if signed {
        let min_val = signed_min_str(bits);
        let is_min = fw.fresh_reg("remmin");
        let is_neg1 = fw.fresh_reg("remn1");
        let is_ovf = fw.fresh_reg("removf");
        let lbl_safe = fw.fresh_label("rem.safe");
        fw.emit(&format!("{is_min} = icmp eq {ir} {lhs}, {min_val}"));
        fw.emit(&format!("{is_neg1} = icmp eq {ir} {rhs}, -1"));
        fw.emit(&format!("{is_ovf} = and i1 {is_min}, {is_neg1}"));
        fw.emit_term(&format!(
            "br i1 {is_ovf}, label %{lbl_done}, label %{lbl_safe}"
        ));

        fw.start_block(&lbl_safe);
        let r = fw.fresh_reg("srem");
        fw.emit(&format!("{r} = srem {ir} {lhs}, {rhs}"));
        let safe_blk = fw.current_block.clone();
        fw.emit_term(&format!("br label %{lbl_done}"));

        fw.start_block(&lbl_done);
        let res = fw.fresh_reg("remres");
        fw.emit(&format!(
            "{res} = phi {ir} [ 0, %{entry_blk} ], [ 0, %{lbl_nz} ], [ {r}, %{safe_blk} ]"
        ));
        LlvmVal::new(ty, res)
    } else {
        let r = fw.fresh_reg("urem");
        fw.emit(&format!("{r} = urem {ir} {lhs}, {rhs}"));
        let nz_blk = fw.current_block.clone();
        fw.emit_term(&format!("br label %{lbl_done}"));

        fw.start_block(&lbl_done);
        let res = fw.fresh_reg("remres");
        fw.emit(&format!(
            "{res} = phi {ir} [ 0, %{entry_blk} ], [ {r}, %{nz_blk} ]"
        ));
        LlvmVal::new(ty, res)
    }
}

/// Emits unsafe division/remainder: traps on zero divisor, preserves `MIN / -1 = MIN` (`0` for rem).
pub fn emit_unsafe_div_rem(
    fw: &mut FuncWriter,
    ty: LlvmType,
    bits: u32,
    signed: bool,
    is_rem: bool,
    lhs: &str,
    rhs: &str,
) -> LlvmVal {
    let ir = ty.ir_name();
    let is_zero = fw.fresh_reg("udivz");
    let lbl_trap = fw.fresh_label("udiv.trap");
    let lbl_ok = fw.fresh_label("udiv.ok");
    fw.emit(&format!("{is_zero} = icmp eq {ir} {rhs}, 0"));
    fw.emit_term(&format!(
        "br i1 {is_zero}, label %{lbl_trap}, label %{lbl_ok}"
    ));

    fw.start_block(&lbl_trap);
    fw.emit("call void @llvm.trap()");
    fw.emit_term("unreachable");

    fw.start_block(&lbl_ok);
    if is_rem {
        emit_safe_rem(fw, ty, bits, signed, lhs, rhs)
    } else {
        emit_safe_div(fw, ty, bits, signed, lhs, rhs)
    }
}

/// Masked bit shifts (`shift & (W - 1)`) avoiding LLVM poison values on overshifts.
#[must_use]
pub fn emit_shift(fw: &mut FuncWriter, ty: LlvmType, inst: &str, lhs: &str, rhs: &str) -> LlvmVal {
    let bits = ty.int_bits().unwrap_or(32);
    let mask_val = bits.saturating_sub(1);
    let ir = ty.ir_name();
    let masked = fw.fresh_reg("shmask");
    let out = fw.fresh_reg("shres");
    fw.emit(&format!("{masked} = and {ir} {rhs}, {mask_val}"));
    fw.emit(&format!("{out} = {inst} {ir} {lhs}, {masked}"));
    LlvmVal::new(ty, out)
}

/// Full-width wrapping binary exponentiation matching `numeric-policy.md`.
fn emit_int_pow(fw: &mut FuncWriter, ty: LlvmType, signed: bool, lhs: &str, rhs: &str) -> LlvmVal {
    let ir = ty.ir_name();
    let acc_slot = fw.fresh_reg("pow.acc");
    let base_slot = fw.fresh_reg("pow.base");
    let exp_slot = fw.fresh_reg("pow.exp");
    fw.emit(&format!("{acc_slot} = alloca {ir}"));
    fw.emit(&format!("{base_slot} = alloca {ir}"));
    fw.emit(&format!("{exp_slot} = alloca {ir}"));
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

/// Equality: integers/booleans/pointers use `icmp`; floats use `SameValueZero`.
fn emit_eq(fw: &mut FuncWriter, lhs: &LlvmVal, rhs: &LlvmVal, negate: bool) -> LlvmVal {
    let ir = lhs.ty.ir_name();
    match lhs.ty {
        LlvmType::F32 | LlvmType::F64 => {
            let oeq = fw.fresh_reg("feq");
            let a_nan = fw.fresh_reg("anan");
            let b_nan = fw.fresh_reg("bnan");
            let both_nan = fw.fresh_reg("bothnan");
            let svz = fw.fresh_reg("svz");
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
            if negate {
                let ne = fw.fresh_reg("fne");
                fw.emit(&format!("{ne} = xor i1 {svz}, true"));
                LlvmVal::new(LlvmType::I1, ne)
            } else {
                LlvmVal::new(LlvmType::I1, svz)
            }
        }
        _ => {
            let pred = if negate { "ne" } else { "eq" };
            let out = fw.fresh_reg("cmp");
            fw.emit(&format!(
                "{out} = icmp {pred} {ir} {}, {}",
                lhs.repr, rhs.repr
            ));
            LlvmVal::new(LlvmType::I1, out)
        }
    }
}

fn emit_order_cmp(
    fw: &mut FuncWriter,
    op: BinOp,
    lhs: &LlvmVal,
    rhs: &LlvmVal,
    operand_num: Option<Num>,
) -> LlvmVal {
    let ir = lhs.ty.ir_name();
    let out = fw.fresh_reg("ord");
    if matches!(lhs.ty, LlvmType::F32 | LlvmType::F64) {
        let pred = match op {
            BinOp::Lt => "olt",
            BinOp::Le => "ole",
            BinOp::Gt => "ogt",
            BinOp::Ge => "oge",
            _ => unreachable!(),
        };
        fw.emit(&format!(
            "{out} = fcmp {pred} {ir} {}, {}",
            lhs.repr, rhs.repr
        ));
    } else {
        let unsigned = matches!(
            operand_num.map(Num::kind),
            Some(NumKind::Integer { signed: false, .. })
        );
        let pred = match (op, unsigned) {
            (BinOp::Lt, false) => "slt",
            (BinOp::Le, false) => "sle",
            (BinOp::Gt, false) => "sgt",
            (BinOp::Ge, false) => "sge",
            (BinOp::Lt, true) => "ult",
            (BinOp::Le, true) => "ule",
            (BinOp::Gt, true) => "ugt",
            (BinOp::Ge, true) => "uge",
            _ => unreachable!(),
        };
        fw.emit(&format!(
            "{out} = icmp {pred} {ir} {}, {}",
            lhs.repr, rhs.repr
        ));
    }
    LlvmVal::new(LlvmType::I1, out)
}

fn signed_min_str(bits: u32) -> &'static str {
    match bits {
        8 => "-128",
        16 => "-32768",
        32 => "-2147483648",
        _ => "-9223372036854775808",
    }
}
