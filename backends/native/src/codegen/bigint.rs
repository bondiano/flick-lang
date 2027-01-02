//! Arbitrary-precision `BigInt` LLVM IR lowering and static literal interning
//! for `flick/native` (both native `x86_64` and freestanding wasm32).

use std::fmt::Write as _;

use flick_ir::{Arith, BinOp, IrType, Lang, Num, TypeRef};

use super::CodegenError;
use super::expr::FnLower;
use super::ir_writer::ModuleWriter;
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::runtime_calls::RuntimeEmitter;
use super::types::{LlvmType, lang_of};

/// C99 `FLICK_TAG_BIGINT` matching `runtime/include/flick_native_bigint.h`.
pub const TAG_BIGINT: u16 = 22;

fn parse_decimal_limbs(text: &str) -> (i32, Vec<u32>) {
    let t = text.trim();
    let t = t.strip_suffix('n').unwrap_or(t);
    let (neg, rest) = if let Some(r) = t.strip_prefix('-') {
        (true, r)
    } else {
        (false, t.strip_prefix('+').unwrap_or(t))
    };
    let (radix, digits) =
        if let Some(r) = rest.strip_prefix("0x").or_else(|| rest.strip_prefix("0X")) {
            (16u64, r)
        } else if let Some(r) = rest.strip_prefix("0b").or_else(|| rest.strip_prefix("0B")) {
            (2u64, r)
        } else if let Some(r) = rest.strip_prefix("0o").or_else(|| rest.strip_prefix("0O")) {
            (8u64, r)
        } else {
            (10u64, rest)
        };
    let mut limbs: Vec<u32> = Vec::new();
    for ch in digits.bytes() {
        let d = match ch {
            b'0'..=b'9' => u64::from(ch - b'0'),
            b'a'..=b'f' if radix == 16 => u64::from(ch - b'a' + 10),
            b'A'..=b'F' if radix == 16 => u64::from(ch - b'A' + 10),
            _ => continue,
        };
        if d >= radix {
            continue;
        }
        let mut carry = d;
        for limb in &mut limbs {
            let cur = u64::from(*limb) * radix + carry;
            *limb = u32::try_from(cur & 0xFFFF_FFFF).unwrap_or(0);
            carry = cur >> 32;
        }
        if carry > 0 {
            limbs.push(u32::try_from(carry & 0xFFFF_FFFF).unwrap_or(0));
        }
    }
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    if limbs.is_empty() {
        (0, Vec::new())
    } else {
        (if neg { -1 } else { 1 }, limbs)
    }
}

impl ModuleWriter {
    /// Interns an immortal static `FLICK_FLAG_STATIC` `flick_bigint_t` constant
    /// so `BigInt` literals incur zero runtime parsing, zero malloc, and zero RC writes.
    pub fn intern_static_bigint(&mut self, text: &str, header_bytes: u32) -> String {
        let (sign, limbs) = parse_decimal_limbs(text);
        let key = format!("__bi:{sign}:{limbs:?}");
        if let Some(existing) = self.utf8_pool.get(key.as_bytes()) {
            return existing.clone();
        }
        let id = self.utf8_pool.len();
        let name = format!("@.bi.{id}");
        let len_u32 = u32::try_from(limbs.len()).unwrap_or(u32::MAX);
        let stored_limbs: Vec<u32> = if limbs.is_empty() { vec![0] } else { limbs };
        let slots = stored_limbs.len();
        let mut elems = String::new();
        for (i, &l) in stored_limbs.iter().enumerate() {
            if i > 0 {
                elems.push_str(", ");
            }
            let _ = write!(elems, "i32 {}", l.cast_signed());
        }
        let total_size = header_bytes
            .saturating_add(8)
            .saturating_add(u32::try_from(slots).unwrap_or(1).saturating_mul(4));
        let align = if self.profile.pointer_bits == 32 {
            4
        } else {
            8
        };
        let _ = writeln!(
            self.globals,
            "{name} = private unnamed_addr constant {{ %flick_header, i32, i32, [{slots} x i32] }} {{ %flick_header {{ i32 1, i16 {TAG_BIGINT}, i16 1, i32 {total_size}, i32 0, ptr null }}, i32 {sign}, i32 {len_u32}, [{slots} x i32] [{elems}] }}, align {align}"
        );
        self.utf8_pool.insert(key.into_bytes(), name.clone());
        name
    }
}

impl RuntimeEmitter {
    pub fn require_bigint(&mut self, mw: &mut ModuleWriter) {
        self.require_utf16(mw);
        self.usage.mark_bigint();
        for (sym, decl) in [
            (
                "flick_bigint_from_i64",
                "declare noalias ptr @flick_bigint_from_i64(i64) nounwind willreturn",
            ),
            (
                "flick_bigint_from_u64",
                "declare noalias ptr @flick_bigint_from_u64(i64) nounwind willreturn",
            ),
            (
                "flick_bigint_from_f64",
                "declare ptr @flick_bigint_from_f64(double, ptr nocapture writeonly) nounwind willreturn",
            ),
            (
                "flick_bigint_to_f64",
                "declare double @flick_bigint_to_f64(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_bigint_to_f32",
                "declare float @flick_bigint_to_f32(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_bigint_to_i64_wrap",
                "declare i64 @flick_bigint_to_i64_wrap(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_bigint_to_u64_wrap",
                "declare i64 @flick_bigint_to_u64_wrap(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_bigint_to_utf16",
                "declare noalias ptr @flick_bigint_to_utf16(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_bigint_parse_utf16",
                "declare ptr @flick_bigint_parse_utf16(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_bigint_neg",
                "declare noalias ptr @flick_bigint_neg(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_bigint_cmp",
                "declare i32 @flick_bigint_cmp(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_bigint_eq",
                "declare i1 @flick_bigint_eq(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_bigint_hash",
                "declare i32 @flick_bigint_hash(ptr nocapture readonly) nounwind willreturn",
            ),
        ] {
            mw.declare_extern(sym, decl);
        }
        for op in [
            "add", "sub", "mul", "div", "rem", "pow", "bitand", "bitor", "bitxor", "shl", "shr",
        ] {
            let sym = format!("flick_bigint_{op}");
            let decl = format!(
                "declare noalias ptr @{sym}(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn"
            );
            mw.declare_extern(&sym, &decl);
        }
    }
}

impl FnLower<'_> {
    pub(super) fn is_bigint_type(&self, ty: Option<&TypeRef>) -> bool {
        ty.is_some_and(|t| {
            matches!(
                &**t,
                IrType::Named { module, name, .. }
                    if matches!(lang_of(self.program, module, name), Some(Lang::BigInt))
            )
        })
    }

    pub(super) fn emit_bigint_lit(&mut self, text: &str) -> LlvmVal {
        self.rt.require_bigint(self.mw);
        let global = self
            .mw
            .intern_static_bigint(text, self.rt.profile.header_bytes());
        LlvmVal::new(LlvmType::Ptr, global)
    }

    pub(super) fn emit_bigint_neg(&mut self, val: &LlvmVal) -> LlvmVal {
        self.rt.require_bigint(self.mw);
        let p = self.coerce(val.clone(), LlvmType::Ptr);
        let out = self.fw.fresh_reg("bineg");
        self.fw.emit(&format!(
            "{out} = call ptr @flick_bigint_neg(ptr {})",
            p.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &p);
        LlvmVal::new(LlvmType::Ptr, out)
    }

    /// Lowers binary arithmetic, bitwise, equality, and ordering operations on `BigInt`.
    pub(super) fn emit_bigint_binary(
        &mut self,
        op: BinOp,
        l: &LlvmVal,
        r: &LlvmVal,
        span: flick_ir::Span,
    ) -> Result<LlvmVal, CodegenError> {
        if self.fw.terminated {
            return Ok(LlvmVal::new(LlvmType::Ptr, "null"));
        }
        self.rt.require_bigint(self.mw);
        let lp = self.coerce(l.clone(), LlvmType::Ptr);
        let rp = self.coerce(r.clone(), LlvmType::Ptr);
        let out = match op {
            BinOp::Arith(arith, Num::BigInt) => {
                let sym = match arith {
                    Arith::Add => "flick_bigint_add",
                    Arith::Sub => "flick_bigint_sub",
                    Arith::Mul => "flick_bigint_mul",
                    Arith::Div => "flick_bigint_div",
                    Arith::Rem => "flick_bigint_rem",
                    Arith::Pow => "flick_bigint_pow",
                };
                let res = self.fw.fresh_reg("biop");
                self.fw.emit(&format!(
                    "{res} = call ptr @{sym}(ptr {}, ptr {})",
                    lp.repr, rp.repr
                ));
                if matches!(arith, Arith::Pow) {
                    let is_null = self.fw.fresh_reg("bipow.null");
                    let l_bad = self.fw.fresh_label("bipow.neg");
                    let l_ok = self.fw.fresh_label("bipow.ok");
                    self.fw
                        .emit(&format!("{is_null} = icmp eq ptr {res}, null"));
                    self.fw
                        .emit_term(&format!("br i1 {is_null}, label %{l_bad}, label %{l_ok}"));
                    self.fw.start_block(&l_bad);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rp);
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lp);
                    if self.rt.profile.supports_posix_host {
                        self.rt.require_posix(self.mw);
                        let msg = self.intern_cstr("RangeError: Exponent must be positive");
                        self.fw
                            .emit(&format!("call void @flick_defect_cstr(ptr {msg})"));
                    } else {
                        self.rt.require_trap(self.mw);
                        self.fw.emit("call void @llvm.trap()");
                    }
                    self.fw.emit_term("unreachable");
                    self.fw.start_block(&l_ok);
                }
                LlvmVal::new(LlvmType::Ptr, res)
            }
            BinOp::Eq | BinOp::NotEq | BinOp::Same | BinOp::NotSame => {
                let eq = self.fw.fresh_reg("bieq");
                self.fw.emit(&format!(
                    "{eq} = call i1 @flick_bigint_eq(ptr {}, ptr {})",
                    lp.repr, rp.repr
                ));
                if matches!(op, BinOp::NotEq | BinOp::NotSame) {
                    let ne = self.fw.fresh_reg("bine");
                    self.fw.emit(&format!("{ne} = xor i1 {eq}, true"));
                    LlvmVal::new(LlvmType::I1, ne)
                } else {
                    LlvmVal::new(LlvmType::I1, eq)
                }
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let c = self.fw.fresh_reg("bicmp");
                self.fw.emit(&format!(
                    "{c} = call i32 @flick_bigint_cmp(ptr {}, ptr {})",
                    lp.repr, rp.repr
                ));
                let pred = match op {
                    BinOp::Lt => "slt",
                    BinOp::Le => "sle",
                    BinOp::Gt => "sgt",
                    _ => "sge",
                };
                let b = self.fw.fresh_reg("bic");
                self.fw.emit(&format!("{b} = icmp {pred} i32 {c}, 0"));
                LlvmVal::new(LlvmType::I1, b)
            }
            _ => {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rp);
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lp);
                return Err(CodegenError::at(
                    span,
                    "unsupported binary operator on BigInt",
                ));
            }
        };
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rp);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lp);
        Ok(out)
    }

    pub(super) fn emit_int_to_bigint(
        &mut self,
        src: &LlvmVal,
        src_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_bigint(self.mw);
        let src_owned = self.unbox_scalar_if_ptr(src, src_ty);
        let src = &src_owned;
        let unsigned = src_ty.is_some_and(|t| {
            matches!(
                &**t,
                IrType::Named { module, name, .. }
                    if matches!(
                        lang_of(self.program, module, name),
                        Some(Lang::UInt8 | Lang::UInt16 | Lang::UInt32 | Lang::UInt64)
                    )
            )
        });
        let wide = if src.ty == LlvmType::I64 {
            src.clone()
        } else if let Some(bits) = src.ty.int_bits()
            && bits < 64
        {
            let ext = self.fw.fresh_reg("bi.ext");
            let op = if unsigned { "zext" } else { "sext" };
            self.fw.emit(&format!(
                "{ext} = {op} {} {} to i64",
                src.ty.ir_name(),
                src.repr
            ));
            LlvmVal::new(LlvmType::I64, ext)
        } else {
            self.coerce(src.clone(), LlvmType::I64)
        };
        let sym = if unsigned {
            "flick_bigint_from_u64"
        } else {
            "flick_bigint_from_i64"
        };
        let out = self.fw.fresh_reg("bi.from");
        self.fw
            .emit(&format!("{out} = call ptr @{sym}(i64 {})", wide.repr));
        LlvmVal::new(LlvmType::Ptr, out)
    }

    pub(super) fn emit_bigint_from_number(
        &mut self,
        fval: &LlvmVal,
        ret_ty: Option<&TypeRef>,
    ) -> LlvmVal {
        self.rt.require_bigint(self.mw);
        let f = self.coerce(fval.clone(), LlvmType::F64);
        let ok_slot = self.fw.fresh_reg("bif.okp");
        self.fw.emit_alloca(&ok_slot, "i32");
        self.fw.emit(&format!("store i32 0, ptr {ok_slot}"));
        let raw = self.fw.fresh_reg("bif.raw");
        self.fw.emit(&format!(
            "{raw} = call ptr @flick_bigint_from_f64(double {}, ptr {ok_slot})",
            f.repr
        ));
        let ok_i = self.fw.fresh_reg("bif.oki");
        let ok_b = self.fw.fresh_reg("bif.okb");
        self.fw.emit(&format!("{ok_i} = load i32, ptr {ok_slot}"));
        self.fw.emit(&format!("{ok_b} = icmp ne i32 {ok_i}, 0"));
        self.emit_cond_option(&ok_b, ret_ty, |_| LlvmVal::new(LlvmType::Ptr, raw.clone()))
    }

    pub(super) fn emit_bigint_to_string(&mut self, val: &LlvmVal) -> LlvmVal {
        self.rt.require_bigint(self.mw);
        let p = self.coerce(val.clone(), LlvmType::Ptr);
        let out = self.fw.fresh_reg("bistr");
        self.fw.emit(&format!(
            "{out} = call ptr @flick_bigint_to_utf16(ptr {})",
            p.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &p);
        LlvmVal::new(LlvmType::Ptr, out)
    }

    pub(super) fn emit_bigint_to_f64(&mut self, val: &LlvmVal) -> LlvmVal {
        self.rt.require_bigint(self.mw);
        let p = self.coerce(val.clone(), LlvmType::Ptr);
        let out = self.fw.fresh_reg("bif64");
        self.fw.emit(&format!(
            "{out} = call double @flick_bigint_to_f64(ptr {})",
            p.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &p);
        LlvmVal::new(LlvmType::F64, out)
    }

    pub(super) fn emit_bigint_to_numeric(&mut self, op: &str, val: &LlvmVal) -> LlvmVal {
        self.rt.require_bigint(self.mw);
        let p = self.coerce(val.clone(), LlvmType::Ptr);
        let out = match op {
            "toFloat64" | "toFloat32" => {
                let (ty, sym) = if op == "toFloat32" {
                    (LlvmType::F32, "flick_bigint_to_f32")
                } else {
                    (LlvmType::F64, "flick_bigint_to_f64")
                };
                let r = self.fw.fresh_reg("bif");
                self.fw.emit(&format!(
                    "{r} = call {} @{sym}(ptr {})",
                    ty.ir_name(),
                    p.repr
                ));
                LlvmVal::new(ty, r)
            }
            _ => {
                let w = self.fw.fresh_reg("biw");
                self.fw.emit(&format!(
                    "{w} = call i64 @flick_bigint_to_u64_wrap(ptr {})",
                    p.repr
                ));
                let target = match op {
                    "toInt8" | "toUInt8" => LlvmType::I8,
                    "toInt16" | "toUInt16" => LlvmType::I16,
                    "toInt64" | "toUInt64" => LlvmType::I64,
                    _ => LlvmType::I32,
                };
                if target == LlvmType::I64 {
                    LlvmVal::new(LlvmType::I64, w)
                } else {
                    let t = self.fw.fresh_reg("bitr");
                    self.fw
                        .emit(&format!("{t} = trunc i64 {w} to {}", target.ir_name()));
                    LlvmVal::new(target, t)
                }
            }
        };
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &p);
        out
    }

    pub(super) fn emit_bigint_compare_ord(&mut self, l: &LlvmVal, r: &LlvmVal) -> LlvmVal {
        self.rt.require_bigint(self.mw);
        let lp = self.coerce(l.clone(), LlvmType::Ptr);
        let rp = self.coerce(r.clone(), LlvmType::Ptr);
        let c = self.fw.fresh_reg("bicmp");
        self.fw.emit(&format!(
            "{c} = call i32 @flick_bigint_cmp(ptr {}, ptr {})",
            lp.repr, rp.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &rp);
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &lp);
        // Ordering enum tags: LT=0, EQ=1, GT=2 -> cmp + 1!
        let ord = self.fw.fresh_reg("biord");
        self.fw.emit(&format!("{ord} = add i32 {c}, 1"));
        LlvmVal::new(LlvmType::I32, ord)
    }

    pub(super) fn emit_bigint_hash_val(&mut self, v: &LlvmVal) -> LlvmVal {
        self.rt.require_bigint(self.mw);
        let p = self.coerce(v.clone(), LlvmType::Ptr);
        let h = self.fw.fresh_reg("bihash");
        self.fw.emit(&format!(
            "{h} = call i32 @flick_bigint_hash(ptr {})",
            p.repr
        ));
        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &p);
        LlvmVal::new(LlvmType::I32, h)
    }
}
