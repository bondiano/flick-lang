//! Primitive `Eq` (`equals`), `Hash` (`hash`), and `Ord` (`compare`) `"flick:rt"` kernels.

use flick_ir::{IrType, Lang, TypeRef};

use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::types::{LlvmType, lang_of};

impl FnLower<'_> {
    pub(super) fn try_lower_prim_instance_kernel(
        &mut self,
        fname: &str,
        evaled: &[LlvmVal],
        arg_ty: Option<&TypeRef>,
    ) -> Option<LlvmVal> {
        let expected_ty = arg_ty.map(|t| self.catalog.resolve_type(self.program, t));
        match fname {
            "equals" if evaled.len() == 2 => {
                if self.is_bigint_type(arg_ty) {
                    self.rt.require_bigint(self.mw);
                    let lp = self.coerce(evaled[0].clone(), LlvmType::Ptr);
                    let rp = self.coerce(evaled[1].clone(), LlvmType::Ptr);
                    let eq = self.fw.fresh_reg("bieq");
                    self.fw.emit(&format!(
                        "{eq} = call i1 @flick_bigint_eq(ptr {}, ptr {})",
                        lp.repr, rp.repr
                    ));
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rp);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lp);
                    return Some(LlvmVal::new(LlvmType::I1, eq));
                }
                let (a, b) = match expected_ty {
                    Some(t) if t.is_scalar() => (
                        self.coerce(evaled[0].clone(), t),
                        self.coerce(evaled[1].clone(), t),
                    ),
                    _ => (evaled[0].clone(), evaled[1].clone()),
                };
                Some(self.emit_prim_equals(&a, &b))
            }
            "hash" if evaled.len() == 1 => {
                if self.is_bigint_type(arg_ty) {
                    return Some(self.emit_bigint_hash_val(&evaled[0]));
                }
                let a = match expected_ty {
                    Some(t) if t.is_scalar() => self.coerce(evaled[0].clone(), t),
                    _ => evaled[0].clone(),
                };
                Some(self.emit_prim_hash(&a))
            }
            "compare" if evaled.len() == 2 => {
                if self.is_bigint_type(arg_ty) {
                    return Some(self.emit_bigint_compare_ord(&evaled[0], &evaled[1]));
                }
                let (a, b) = match expected_ty {
                    Some(t) if t.is_scalar() => (
                        self.coerce(evaled[0].clone(), t),
                        self.coerce(evaled[1].clone(), t),
                    ),
                    _ => (evaled[0].clone(), evaled[1].clone()),
                };
                Some(self.emit_prim_compare(&a, &b, arg_ty))
            }
            _ => None,
        }
    }

    fn emit_prim_equals(&mut self, a: &LlvmVal, b: &LlvmVal) -> LlvmVal {
        let b_coerced = self.coerce(b.clone(), a.ty);
        match a.ty {
            LlvmType::I1 | LlvmType::I8 | LlvmType::I16 | LlvmType::I32 | LlvmType::I64 => {
                let reg = self.fw.fresh_reg("peq");
                self.fw.emit(&format!(
                    "{reg} = icmp eq {} {}, {}",
                    a.ty.ir_name(),
                    a.repr,
                    b_coerced.repr
                ));
                LlvmVal::new(LlvmType::I1, reg)
            }
            LlvmType::F32 | LlvmType::F64 => {
                let oeq = self.fw.fresh_reg("foeq");
                let anan = self.fw.fresh_reg("fnana");
                let bnan = self.fw.fresh_reg("fnanb");
                let both_nan = self.fw.fresh_reg("fbnan");
                let res = self.fw.fresh_reg("pfeq");
                let tn = a.ty.ir_name();
                self.fw.emit(&format!(
                    "{oeq} = fcmp oeq {tn} {}, {}",
                    a.repr, b_coerced.repr
                ));
                self.fw
                    .emit(&format!("{anan} = fcmp uno {tn} {}, {}", a.repr, a.repr));
                self.fw.emit(&format!(
                    "{bnan} = fcmp uno {tn} {}, {}",
                    b_coerced.repr, b_coerced.repr
                ));
                self.fw.emit(&format!("{both_nan} = and i1 {anan}, {bnan}"));
                self.fw.emit(&format!("{res} = or i1 {oeq}, {both_nan}"));
                LlvmVal::new(LlvmType::I1, res)
            }
            LlvmType::Ptr => {
                let out = self
                    .rt
                    .emit_utf16_eq(self.mw, &mut self.fw, a, &b_coerced, false);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &b_coerced);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, a);
                out
            }
            LlvmType::Agg(_) => {
                let reg = self.fw.fresh_reg("aeq");
                self.fw.emit(&format!("{reg} = icmp eq i32 0, 1"));
                LlvmVal::new(LlvmType::I1, reg)
            }
        }
    }

    fn emit_prim_hash(&mut self, val: &LlvmVal) -> LlvmVal {
        let raw_u32 = match val.ty {
            LlvmType::I1 => {
                let reg = self.fw.fresh_reg("hbool");
                self.fw.emit(&format!(
                    "{reg} = select i1 {}, i32 1231, i32 1237",
                    val.repr
                ));
                reg
            }
            LlvmType::I8 | LlvmType::I16 => {
                let reg = self.fw.fresh_reg("hzext");
                self.fw.emit(&format!(
                    "{reg} = zext {} {} to i32",
                    val.ty.ir_name(),
                    val.repr
                ));
                reg
            }
            LlvmType::I32 => val.repr.clone(),
            LlvmType::I64 => {
                let lo = self.fw.fresh_reg("hlo");
                let hi64 = self.fw.fresh_reg("hhi64");
                let hi = self.fw.fresh_reg("hhi");
                let mixed = self.fw.fresh_reg("hx");
                self.fw
                    .emit(&format!("{lo} = trunc i64 {} to i32", val.repr));
                self.fw.emit(&format!("{hi64} = lshr i64 {}, 32", val.repr));
                self.fw.emit(&format!("{hi} = trunc i64 {hi64} to i32"));
                self.fw.emit(&format!("{mixed} = xor i32 {lo}, {hi}"));
                mixed
            }
            LlvmType::F32 | LlvmType::F64 => {
                let d = if val.ty == LlvmType::F64 {
                    val.repr.clone()
                } else {
                    let ext = self.fw.fresh_reg("hfext");
                    self.fw
                        .emit(&format!("{ext} = fpext float {} to double", val.repr));
                    ext
                };
                self.rt.usage.mark_numeric();
                self.mw.declare_extern(
                    "flick_hash_f64",
                    "declare i32 @flick_hash_f64(double) nounwind willreturn",
                );
                let out = self.fw.fresh_reg("hf64");
                self.fw
                    .emit(&format!("{out} = call i32 @flick_hash_f64(double {d})"));
                return LlvmVal::new(LlvmType::I32, out);
            }
            LlvmType::Ptr => self.emit_utf16_hash_u32(val),
            LlvmType::Agg(_) => "0".into(),
        };
        let hi_bits = self.fw.fresh_reg("hhi");
        let sh = self.fw.fresh_reg("hsh");
        let lo_bits = self.fw.fresh_reg("hlo");
        let res = self.fw.fresh_reg("hopt");
        self.fw
            .emit(&format!("{hi_bits} = and i32 {raw_u32}, -1073741825"));
        self.fw.emit(&format!("{sh} = lshr i32 {raw_u32}, 1"));
        self.fw
            .emit(&format!("{lo_bits} = and i32 {sh}, 1073741824"));
        self.fw
            .emit(&format!("{res} = or i32 {hi_bits}, {lo_bits}"));
        LlvmVal::new(LlvmType::I32, res)
    }

    fn emit_utf16_hash_u32(&mut self, val: &LlvmVal) -> String {
        self.rt.require_utf16(self.mw);
        let len = self.fw.fresh_reg("shlen");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_utf16_len(ptr {})",
            val.repr
        ));
        let h_slot = self.fw.fresh_reg("sh.h");
        let i_slot = self.fw.fresh_reg("sh.i");
        self.fw.emit_alloca(&h_slot, "i32");
        self.fw.emit_alloca(&i_slot, "i32");
        self.fw.emit(&format!("store i32 5381, ptr {h_slot}"));
        self.fw.emit(&format!("store i32 {len}, ptr {i_slot}"));
        let lbl_c = self.fw.fresh_label("sh.cond");
        let lbl_b = self.fw.fresh_label("sh.body");
        let lbl_d = self.fw.fresh_label("sh.done");
        self.fw.emit_term(&format!("br label %{lbl_c}"));
        self.fw.start_block(&lbl_c);
        let iv = self.fw.fresh_reg("sh.iv");
        self.fw.emit(&format!("{iv} = load i32, ptr {i_slot}"));
        let cmp = self.fw.fresh_reg("sh.cmp");
        self.fw.emit(&format!("{cmp} = icmp ugt i32 {iv}, 0"));
        self.fw
            .emit_term(&format!("br i1 {cmp}, label %{lbl_b}, label %{lbl_d}"));
        self.fw.start_block(&lbl_b);
        let idx = self.fw.fresh_reg("sh.idx");
        self.fw.emit(&format!("{idx} = sub i32 {iv}, 1"));
        let cu16 = self.fw.fresh_reg("sh.u16");
        self.fw.emit(&format!(
            "{cu16} = call zeroext i16 @flick_utf16_unit_at(ptr {}, i32 {idx})",
            val.repr
        ));
        let cu = self.fw.fresh_reg("sh.u32");
        self.fw.emit(&format!("{cu} = zext i16 {cu16} to i32"));
        let cur = self.fw.fresh_reg("sh.cur");
        self.fw.emit(&format!("{cur} = load i32, ptr {h_slot}"));
        let mul = self.fw.fresh_reg("sh.mul");
        self.fw.emit(&format!("{mul} = mul i32 {cur}, 33"));
        let nxt = self.fw.fresh_reg("sh.nxt");
        self.fw.emit(&format!("{nxt} = xor i32 {mul}, {cu}"));
        self.fw.emit(&format!("store i32 {nxt}, ptr {h_slot}"));
        self.fw.emit(&format!("store i32 {idx}, ptr {i_slot}"));
        self.fw.emit_term(&format!("br label %{lbl_c}"));
        self.fw.start_block(&lbl_d);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, val);
        let final_h = self.fw.fresh_reg("sh.fin");
        self.fw.emit(&format!("{final_h} = load i32, ptr {h_slot}"));
        final_h
    }

    fn emit_prim_compare(&mut self, a: &LlvmVal, b: &LlvmVal, ty: Option<&TypeRef>) -> LlvmVal {
        let b_coerced = self.coerce(b.clone(), a.ty);
        let unsigned = ty.is_some_and(|t| {
            matches!(
                &**t,
                IrType::Named { module, name, .. }
                    if matches!(
                        lang_of(self.program, module, name),
                        Some(Lang::UInt8 | Lang::UInt16 | Lang::UInt32 | Lang::UInt64)
                    )
            )
        });
        match a.ty {
            LlvmType::I1 | LlvmType::I8 | LlvmType::I16 | LlvmType::I32 | LlvmType::I64 => {
                let lt_op = if unsigned || a.ty == LlvmType::I1 {
                    "ult"
                } else {
                    "slt"
                };
                let gt_op = if unsigned || a.ty == LlvmType::I1 {
                    "ugt"
                } else {
                    "sgt"
                };
                let lt = self.fw.fresh_reg("clt");
                let gt = self.fw.fresh_reg("cgt");
                let eg = self.fw.fresh_reg("ceg");
                let res = self.fw.fresh_reg("pcmp");
                let tn = a.ty.ir_name();
                self.fw.emit(&format!(
                    "{lt} = icmp {lt_op} {tn} {}, {}",
                    a.repr, b_coerced.repr
                ));
                self.fw.emit(&format!(
                    "{gt} = icmp {gt_op} {tn} {}, {}",
                    a.repr, b_coerced.repr
                ));
                self.fw
                    .emit(&format!("{eg} = select i1 {gt}, i32 2, i32 1"));
                self.fw
                    .emit(&format!("{res} = select i1 {lt}, i32 0, i32 {eg}"));
                LlvmVal::new(LlvmType::I32, res)
            }
            LlvmType::F32 | LlvmType::F64 => self.emit_prim_compare_float(a, &b_coerced),
            LlvmType::Ptr => {
                self.rt.require_utf16(self.mw);
                let cmp = self.fw.fresh_reg("scmp");
                self.fw.emit(&format!(
                    "{cmp} = call i32 @flick_utf16_cmp(ptr {}, ptr {})",
                    a.repr, b_coerced.repr
                ));
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &b_coerced);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, a);
                let lt = self.fw.fresh_reg("slt");
                let gt = self.fw.fresh_reg("sgt");
                let eg = self.fw.fresh_reg("seg");
                let res = self.fw.fresh_reg("sord");
                self.fw.emit(&format!("{lt} = icmp slt i32 {cmp}, 0"));
                self.fw.emit(&format!("{gt} = icmp sgt i32 {cmp}, 0"));
                self.fw
                    .emit(&format!("{eg} = select i1 {gt}, i32 2, i32 1"));
                self.fw
                    .emit(&format!("{res} = select i1 {lt}, i32 0, i32 {eg}"));
                LlvmVal::new(LlvmType::I32, res)
            }
            LlvmType::Agg(_) => LlvmVal::new(LlvmType::I32, "1"),
        }
    }

    fn emit_prim_compare_float(&mut self, a: &LlvmVal, b: &LlvmVal) -> LlvmVal {
        // Total order matching Flick `Ord Float`: `NaN == NaN` is `EQ`,
        // `NaN > non-NaN` is `GT`, `non-NaN < NaN` is `LT`.
        let anan = self.fw.fresh_reg("fna");
        let bnan = self.fw.fresh_reg("fnb");
        let lt_ord = self.fw.fresh_reg("flt");
        let gt_ord = self.fw.fresh_reg("fgt");
        let lt_nan = self.fw.fresh_reg("fln");
        let gt_nan = self.fw.fresh_reg("fgn");
        let lt = self.fw.fresh_reg("flt2");
        let gt = self.fw.fresh_reg("fgt2");
        let eg = self.fw.fresh_reg("feg");
        let res = self.fw.fresh_reg("fcmp");
        let tn = a.ty.ir_name();
        self.fw
            .emit(&format!("{anan} = fcmp uno {tn} {}, {}", a.repr, a.repr));
        self.fw
            .emit(&format!("{bnan} = fcmp uno {tn} {}, {}", b.repr, b.repr));
        self.fw
            .emit(&format!("{lt_ord} = fcmp olt {tn} {}, {}", a.repr, b.repr));
        self.fw
            .emit(&format!("{gt_ord} = fcmp ogt {tn} {}, {}", a.repr, b.repr));
        let an = self.fw.fresh_reg("fan");
        let bn = self.fw.fresh_reg("fbn");
        self.fw.emit(&format!("{an} = xor i1 {anan}, true"));
        self.fw.emit(&format!("{bn} = xor i1 {bnan}, true"));
        self.fw.emit(&format!("{lt_nan} = and i1 {an}, {bnan}"));
        self.fw.emit(&format!("{gt_nan} = and i1 {anan}, {bn}"));
        self.fw.emit(&format!("{lt} = or i1 {lt_ord}, {lt_nan}"));
        self.fw.emit(&format!("{gt} = or i1 {gt_ord}, {gt_nan}"));
        self.fw
            .emit(&format!("{eg} = select i1 {gt}, i32 2, i32 1"));
        self.fw
            .emit(&format!("{res} = select i1 {lt}, i32 0, i32 {eg}"));
        LlvmVal::new(LlvmType::I32, res)
    }

    pub(super) fn unbox_scalar_if_ptr(
        &mut self,
        src: &LlvmVal,
        src_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        if src.ty == LlvmType::Ptr
            && let Some(sty) = src_ty
        {
            let expected = self.catalog.resolve_type(self.program, sty);
            if expected.is_scalar() {
                return self.coerce(src.clone(), expected);
            }
        }
        src.clone()
    }

    pub(super) fn emit_numeric_convert(
        &mut self,
        op: &str,
        src: &LlvmVal,
        src_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        if self.is_bigint_type(src_ty) {
            return self.emit_bigint_to_numeric(op, src);
        }
        let src_owned = self.unbox_scalar_if_ptr(src, src_ty);
        let src = &src_owned;
        let src_unsigned = src_ty.is_some_and(|t| {
            matches!(
                &**t,
                IrType::Named { module, name, .. }
                    if matches!(
                        lang_of(self.program, module, name),
                        Some(Lang::UInt8 | Lang::UInt16 | Lang::UInt32 | Lang::UInt64)
                    )
            )
        });
        let (target, target_unsigned) = match op {
            "toInt8" => (LlvmType::I8, false),
            "toInt16" => (LlvmType::I16, false),
            "toInt64" => (LlvmType::I64, false),
            "toUInt8" => (LlvmType::I8, true),
            "toUInt16" => (LlvmType::I16, true),
            "toUInt32" => (LlvmType::I32, true),
            "toUInt64" => (LlvmType::I64, true),
            "toFloat32" => (LlvmType::F32, false),
            "toFloat64" => (LlvmType::F64, false),
            _ => (LlvmType::I32, false),
        };
        if src.ty == target {
            return src.clone();
        }
        let r = self.fw.fresh_reg("cvt");
        match (src.ty, target) {
            (LlvmType::F32, LlvmType::F64) => {
                self.fw
                    .emit(&format!("{r} = fpext float {} to double", src.repr));
            }
            (LlvmType::F64, LlvmType::F32) => {
                self.fw
                    .emit(&format!("{r} = fptrunc double {} to float", src.repr));
            }
            (LlvmType::F32 | LlvmType::F64, t) if t.int_bits().is_some() => {
                if (op == "intTruncate" || op == "toInt32") && t == LlvmType::I32 {
                    let f64_val = if src.ty == LlvmType::F64 {
                        src.repr.clone()
                    } else {
                        let e = self.fw.fresh_reg("fext");
                        self.fw
                            .emit(&format!("{e} = fpext float {} to double", src.repr));
                        e
                    };
                    self.rt.usage.mark_numeric();
                    self.mw.declare_extern(
                        "flick_f64_to_i32_wrap",
                        "declare i32 @flick_f64_to_i32_wrap(double) nounwind willreturn",
                    );
                    self.fw.emit(&format!(
                        "{r} = call i32 @flick_f64_to_i32_wrap(double {f64_val})"
                    ));
                } else {
                    let inst = if target_unsigned { "fptoui" } else { "fptosi" };
                    self.fw.emit(&format!(
                        "{r} = {inst} {} {} to {}",
                        src.ty.ir_name(),
                        src.repr,
                        t.ir_name()
                    ));
                }
            }
            (s, LlvmType::F32 | LlvmType::F64) if s.int_bits().is_some() => {
                let inst = if src_unsigned { "uitofp" } else { "sitofp" };
                self.fw.emit(&format!(
                    "{r} = {inst} {} {} to {}",
                    s.ir_name(),
                    src.repr,
                    target.ir_name()
                ));
            }
            (s, t) if s.int_bits().is_some() && t.int_bits().is_some() => {
                let sb = s.int_bits().unwrap_or(32);
                let tb = t.int_bits().unwrap_or(32);
                let inst = if sb < tb {
                    if src_unsigned { "zext" } else { "sext" }
                } else {
                    "trunc"
                };
                self.fw.emit(&format!(
                    "{r} = {inst} {} {} to {}",
                    s.ir_name(),
                    src.repr,
                    t.ir_name()
                ));
            }
            _ => return self.coerce(src.clone(), target),
        }
        LlvmVal::new(target, r)
    }
}
