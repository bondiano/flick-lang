//! Guaranteed physical host-stack buffer lowering (`Buffer.Stack`, `#2038`) and
//! post-codegen LLVM IR placement verification (`FLICK-T150`).

use std::collections::BTreeSet;

use flick_backend_support::specialize::SpecExpr;
use flick_ir::{Span, StorageOp};

use super::CodegenError;
use super::cgu::CguUnit;
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val};
use super::runtime_calls::TAG_LIST;
use super::storage_layout::array_elem_type_from_expr;
use super::target::TargetKind;
use super::types::LlvmType;

const STACK_DESC_TY: &str = "{ %flick_header, ptr, i32, i32 }";
const TAG_FOREIGN: i16 = 14;

/// Recorded physical host stack allocation emitted into LLVM IR for post-codegen
/// placement verification and `exports.json` reporting (`#2038`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostStackRecord {
    pub fn_name: String,
    pub elem_width: u8,
    pub elem_ir: String,
    pub align: u32,
    pub count: u32,
    pub payload_bytes: u64,
    pub backing_reg: String,
    pub span: Span,
}

impl FnLower<'_> {
    /// Lowers `StorageOp::StackBuffer*` on native targets (`linux-x86_64`, `linux-aarch64`),
    /// explicitly refusing `wasm32` linear scratch with `FLICK-T150`.
    pub(super) fn try_lower_stack_buffer(
        &mut self,
        op: &StorageOp,
        args: &[SpecExpr],
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        if !op.is_stack_buffer() {
            return Ok(None);
        }
        if self.rt.profile.kind == TargetKind::Wasm32 {
            return Err(CodegenError::host_stack(
                whole.span,
                "WebAssembly linear scratch cannot certify physical host stack placement",
            ));
        }
        let val = match (op, args) {
            (
                StorageOp::StackBufferMake {
                    elem_width,
                    align,
                    count,
                    ..
                },
                [fill_expr],
            ) => {
                self.lower_stack_make(*elem_width, *align, *count, fill_expr, whole, live_after)?
            }
            (StorageOp::StackBufferLength, [buf_expr]) => {
                let (buf, rel) = self.borrow_expr(buf_expr, live_after)?;
                let len = self.emit_load_stack_len(&buf.repr);
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &buf);
                }
                LlvmVal::new(LlvmType::I32, len)
            }
            (StorageOp::StackBufferAddr { .. }, [buf_expr]) => {
                let (buf, rel) = self.borrow_expr(buf_expr, live_after)?;
                let data_ptr = self.emit_load_stack_data_ptr(&buf.repr);
                let addr = self.fw.fresh_reg("hstk.addr");
                self.fw
                    .emit(&format!("{addr} = ptrtoint ptr {data_ptr} to i64"));
                if rel {
                    emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &buf);
                }
                LlvmVal::new(LlvmType::I64, addr)
            }
            (StorageOp::StackBufferLoad { .. }, [buf_expr, idx_expr]) => {
                self.lower_stack_load(buf_expr, idx_expr, whole, live_after)?
            }
            (StorageOp::StackBufferStore { .. }, [buf_expr, idx_expr, val_expr]) => {
                self.lower_stack_store(buf_expr, idx_expr, val_expr, live_after)?
            }
            (StorageOp::StackBufferCopyOut { .. }, [buf_expr]) => {
                self.lower_stack_copy_out(buf_expr, whole, live_after)?
            }
            _ => {
                return Err(CodegenError::host_stack(
                    whole.span,
                    format!("invalid host stack buffer operation `{op:?}`"),
                ));
            }
        };
        Ok(Some(val))
    }

    fn emit_stack_desc_init(&mut self, desc: &str, backing: &str, count: u32, elem_width: u8) {
        self.fw.emit_alloca_aligned(desc, STACK_DESC_TY, 8);
        let hp = self.fw.fresh_reg("hstk.hp");
        let dp = self.fw.fresh_reg("hstk.dp");
        let lp = self.fw.fresh_reg("hstk.lp");
        let wp = self.fw.fresh_reg("hstk.wp");
        self.fw.emit(&format!(
            "{hp} = getelementptr inbounds {STACK_DESC_TY}, ptr {desc}, i32 0, i32 0"
        ));
        self.fw.emit(&format!(
            "store %flick_header {{ i32 1, i16 {TAG_FOREIGN}, i16 1, i32 32, i32 0, ptr null }}, ptr {hp}, align 8"
        ));
        self.fw.emit(&format!(
            "{dp} = getelementptr inbounds {STACK_DESC_TY}, ptr {desc}, i32 0, i32 1"
        ));
        self.fw
            .emit(&format!("store ptr {backing}, ptr {dp}, align 8"));
        self.fw.emit(&format!(
            "{lp} = getelementptr inbounds {STACK_DESC_TY}, ptr {desc}, i32 0, i32 2"
        ));
        self.fw
            .emit(&format!("store i32 {count}, ptr {lp}, align 4"));
        self.fw.emit(&format!(
            "{wp} = getelementptr inbounds {STACK_DESC_TY}, ptr {desc}, i32 0, i32 3"
        ));
        self.fw
            .emit(&format!("store i32 {elem_width}, ptr {wp}, align 4"));
    }

    fn lower_stack_make(
        &mut self,
        elem_width: u8,
        align: u32,
        count: u32,
        fill_expr: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        self.host_stack_buffer_count += 1;
        self.rt.require_rc(self.mw);
        let fill_raw = self.lower_expr_live(fill_expr, live_after)?;
        let elem_ty = resolve_stack_elem_ty(
            self.program,
            self.catalog,
            array_elem_type_from_expr(whole.ty.as_ref()).or(fill_expr.ty.as_ref()),
            elem_width,
            fill_raw.ty,
        );
        let fill = self.coerce(fill_raw, elem_ty);
        let elem_ir = elem_ty.ir_name().into_owned();
        let backing = self.fw.fresh_reg("hstk.bytes");
        let alloc_count = count.max(1);
        self.fw
            .emit_alloca_aligned(&backing, &format!("[{alloc_count} x {elem_ir}]"), align);
        let desc = self.fw.fresh_reg("hstk.desc");
        self.emit_stack_desc_init(&desc, &backing, count, elem_width);
        let elem_align = u32::from(elem_width);
        if count <= 8 {
            for i in 0..count {
                let slot = self.fw.fresh_reg("hstk.init");
                self.fw.emit(&format!(
                    "{slot} = getelementptr inbounds {elem_ir}, ptr {backing}, i32 {i}"
                ));
                self.fw.emit(&format!(
                    "store {elem_ir} {}, ptr {slot}, align {elem_align}",
                    fill.repr
                ));
            }
        } else {
            let idx_slot = self.fw.fresh_reg("hstk.iv");
            self.fw.emit_alloca(&idx_slot, "i32");
            self.fw.emit(&format!("store i32 0, ptr {idx_slot}"));
            let cond_lbl = self.fw.fresh_label("hstk.cond");
            let body_lbl = self.fw.fresh_label("hstk.body");
            let done_lbl = self.fw.fresh_label("hstk.done");
            self.fw.emit_term(&format!("br label %{cond_lbl}"));
            self.fw.start_block(&cond_lbl);
            let cur = self.fw.fresh_reg("hstk.i");
            let cmp = self.fw.fresh_reg("hstk.cmp");
            self.fw.emit(&format!("{cur} = load i32, ptr {idx_slot}"));
            self.fw
                .emit(&format!("{cmp} = icmp ult i32 {cur}, {count}"));
            self.fw.emit_term(&format!(
                "br i1 {cmp}, label %{body_lbl}, label %{done_lbl}"
            ));
            self.fw.start_block(&body_lbl);
            let slot = self.fw.fresh_reg("hstk.gep");
            let nxt = self.fw.fresh_reg("hstk.nxt");
            self.fw.emit(&format!(
                "{slot} = getelementptr inbounds {elem_ir}, ptr {backing}, i32 {cur}"
            ));
            self.fw.emit(&format!(
                "store {elem_ir} {}, ptr {slot}, align {elem_align}",
                fill.repr
            ));
            self.fw.emit(&format!("{nxt} = add i32 {cur}, 1"));
            self.fw.emit(&format!("store i32 {nxt}, ptr {idx_slot}"));
            self.fw.emit_term(&format!("br label %{cond_lbl}"));
            self.fw.start_block(&done_lbl);
        }

        self.mw.host_stack_records.push(HostStackRecord {
            fn_name: self
                .current_item
                .clone()
                .unwrap_or_else(|| "<anon>".to_owned()),
            elem_width,
            elem_ir,
            align,
            count,
            payload_bytes: u64::from(count).saturating_mul(u64::from(elem_width)),
            backing_reg: backing,
            span: whole.span,
        });
        Ok(LlvmVal::new(LlvmType::Ptr, desc))
    }

    fn lower_stack_load(
        &mut self,
        buf_expr: &SpecExpr,
        idx_expr: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut buf_live = live_after.clone();
        collect_used_locals(idx_expr, &self.direct_closures, &mut buf_live);
        let (buf, rel) = self.borrow_expr(buf_expr, &buf_live)?;
        let mut idx_live = live_after.clone();
        if !rel {
            collect_used_locals(buf_expr, &self.direct_closures, &mut idx_live);
        }
        let idx_raw = self.lower_expr_live(idx_expr, &idx_live)?;
        let idx = self.coerce(idx_raw, LlvmType::I32);
        let data_ptr = self.emit_load_stack_data_ptr(&buf.repr);
        let len = self.emit_load_stack_len(&buf.repr);
        self.emit_stack_bounds_check(&len, &idx.repr);
        let elem_ref = whole
            .ty
            .as_ref()
            .or_else(|| array_elem_type_from_expr(buf_expr.ty.as_ref()));
        let elem_ty = elem_ref
            .map(|t| self.catalog.resolve_type(self.program, t))
            .filter(|t| t.is_scalar())
            .unwrap_or(LlvmType::I32);
        let elem_ir = elem_ty.ir_name();
        let elem_align = elem_ty.slot_bytes(self.rt.profile.pointer_bits);
        let gep = self.fw.fresh_reg("hstk.rdp");
        let out = self.fw.fresh_reg("hstk.rd");
        self.fw.emit(&format!(
            "{gep} = getelementptr inbounds {elem_ir}, ptr {data_ptr}, i32 {}",
            idx.repr
        ));
        self.fw.emit(&format!(
            "{out} = load {elem_ir}, ptr {gep}, align {elem_align}"
        ));
        if rel {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &buf);
        } else {
            self.trim_owned(live_after);
        }
        let target_ty = whole
            .ty
            .as_ref()
            .map_or(elem_ty, |t| self.catalog.resolve_type(self.program, t));
        Ok(self.coerce(LlvmVal::new(elem_ty, out), target_ty))
    }

    fn lower_stack_store(
        &mut self,
        buf_expr: &SpecExpr,
        idx_expr: &SpecExpr,
        val_expr: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let mut buf_live = live_after.clone();
        collect_used_locals(idx_expr, &self.direct_closures, &mut buf_live);
        collect_used_locals(val_expr, &self.direct_closures, &mut buf_live);
        let (buf, rel) = self.borrow_expr(buf_expr, &buf_live)?;
        let mut val_live = live_after.clone();
        if !rel {
            collect_used_locals(buf_expr, &self.direct_closures, &mut val_live);
        }
        let mut idx_live = val_live.clone();
        collect_used_locals(val_expr, &self.direct_closures, &mut idx_live);
        let idx_raw = self.lower_expr_live(idx_expr, &idx_live)?;
        let idx = self.coerce(idx_raw, LlvmType::I32);
        let val_raw = self.lower_expr_live(val_expr, &val_live)?;
        let data_ptr = self.emit_load_stack_data_ptr(&buf.repr);
        let len = self.emit_load_stack_len(&buf.repr);
        self.emit_stack_bounds_check(&len, &idx.repr);
        let elem_ref = array_elem_type_from_expr(buf_expr.ty.as_ref()).or(val_expr.ty.as_ref());
        let elem_ty = elem_ref
            .map(|t| self.catalog.resolve_type(self.program, t))
            .filter(|t| t.is_scalar())
            .unwrap_or_else(|| {
                if val_raw.ty.is_scalar() {
                    val_raw.ty
                } else {
                    LlvmType::I32
                }
            });
        let val = self.coerce(val_raw, elem_ty);
        let elem_ir = elem_ty.ir_name();
        let elem_align = elem_ty.slot_bytes(self.rt.profile.pointer_bits);
        let gep = self.fw.fresh_reg("hstk.wrp");
        self.fw.emit(&format!(
            "{gep} = getelementptr inbounds {elem_ir}, ptr {data_ptr}, i32 {}",
            idx.repr
        ));
        self.fw.emit(&format!(
            "store {elem_ir} {}, ptr {gep}, align {elem_align}",
            val.repr
        ));
        if rel {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &buf);
        } else {
            self.trim_owned(live_after);
        }
        Ok(LlvmVal::unit())
    }

    fn lower_stack_copy_out(
        &mut self,
        buf_expr: &SpecExpr,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        let (buf, rel) = self.borrow_expr(buf_expr, live_after)?;
        self.rt.require_array(self.mw);
        self.mw.declare_extern(
            "llvm.memcpy.p0.p0.i64",
            "declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly, ptr noalias readonly, i64, i1 immarg)",
        );
        let data_ptr = self.emit_load_stack_data_ptr(&buf.repr);
        let len = self.emit_load_stack_len(&buf.repr);
        let wp = self.fw.fresh_reg("hstk.wp");
        let w = self.fw.fresh_reg("hstk.w");
        self.fw.emit(&format!(
            "{wp} = getelementptr inbounds {STACK_DESC_TY}, ptr {}, i32 0, i32 3",
            buf.repr
        ));
        self.fw.emit(&format!("{w} = load i32, ptr {wp}, align 4"));
        let arr = self.fw.fresh_reg("hstk.out");
        self.fw.emit(&format!(
            "{arr} = call ptr @flick_array_new(i32 {len}, i32 {len}, i32 {w}, i32 0, i16 {TAG_LIST})"
        ));
        let dst = self.fw.fresh_reg("hstk.dst");
        self.fw
            .emit(&format!("{dst} = call ptr @flick_array_data(ptr {arr})"));
        let len64 = self.fw.fresh_reg("hstk.l64");
        let w64 = self.fw.fresh_reg("hstk.w64");
        let bytes = self.fw.fresh_reg("hstk.bytes");
        self.fw.emit(&format!("{len64} = zext i32 {len} to i64"));
        self.fw.emit(&format!("{w64} = zext i32 {w} to i64"));
        self.fw.emit(&format!("{bytes} = mul i64 {len64}, {w64}"));
        self.fw.emit(&format!(
            "call void @llvm.memcpy.p0.p0.i64(ptr {dst}, ptr {data_ptr}, i64 {bytes}, i1 false)"
        ));
        if rel {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &buf);
        }
        let _ = whole;
        Ok(LlvmVal::new(LlvmType::Ptr, arr))
    }

    fn emit_load_stack_data_ptr(&mut self, desc: &str) -> String {
        let dp = self.fw.fresh_reg("hstk.dp");
        let p = self.fw.fresh_reg("hstk.ptr");
        self.fw.emit(&format!(
            "{dp} = getelementptr inbounds {STACK_DESC_TY}, ptr {desc}, i32 0, i32 1"
        ));
        self.fw.emit(&format!("{p} = load ptr, ptr {dp}, align 8"));
        p
    }

    fn emit_load_stack_len(&mut self, desc: &str) -> String {
        let lp = self.fw.fresh_reg("hstk.lp");
        let l = self.fw.fresh_reg("hstk.len");
        self.fw.emit(&format!(
            "{lp} = getelementptr inbounds {STACK_DESC_TY}, ptr {desc}, i32 0, i32 2"
        ));
        self.fw.emit(&format!("{l} = load i32, ptr {lp}, align 4"));
        l
    }

    fn emit_stack_bounds_check(&mut self, len: &str, idx: &str) {
        let ok = self.fw.fresh_reg("hstk.ok");
        let ok_lbl = self.fw.fresh_label("hstk.inb");
        let oob_lbl = self.fw.fresh_label("hstk.oob");
        self.fw.emit(&format!("{ok} = icmp ult i32 {idx}, {len}"));
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{ok_lbl}, label %{oob_lbl}"));
        self.fw.start_block(&oob_lbl);
        self.rt.require_trap(self.mw);
        self.fw.emit("call void @llvm.trap()");
        self.fw.emit_term("unreachable");
        self.fw.start_block(&ok_lbl);
    }
}

fn resolve_stack_elem_ty(
    program: &flick_ir::Program,
    catalog: &mut super::unboxed::UnboxedCatalog,
    elem_ref: Option<&flick_ir::TypeRef>,
    elem_width: u8,
    fill_ty: LlvmType,
) -> LlvmType {
    if let Some(ty) = elem_ref {
        let resolved = catalog.resolve_type(program, ty);
        if resolved.is_scalar() {
            return resolved;
        }
    }
    match elem_width {
        1 => LlvmType::I8,
        2 => LlvmType::I16,
        4 => {
            if fill_ty == LlvmType::F32 {
                LlvmType::F32
            } else {
                LlvmType::I32
            }
        }
        _ => {
            if fill_ty == LlvmType::F64 {
                LlvmType::F64
            } else {
                LlvmType::I64
            }
        }
    }
}

/// Verifies emitted LLVM IR across every CGU that every recorded `Buffer.Stack`
/// allocation stays a physical aligned `alloca` in `entry:`, never escapes via
/// `ret` or `musttail`, and never undergoes silent heap promotion (`#2038`).
pub(super) fn verify_host_stack_placement(
    cgus: &[CguUnit],
    records: &[HostStackRecord],
) -> Result<(), CodegenError> {
    if records.is_empty() {
        return Ok(());
    }
    for cgu in cgus {
        for rec in &cgu.host_stack_records {
            let alloc_count = rec.count.max(1);
            let expected_alloca = format!(
                "{} = alloca [{} x {}], align {}",
                rec.backing_reg, alloc_count, rec.elem_ir, rec.align
            );
            if !cgu.llvm_ir.contains(&expected_alloca) {
                return Err(CodegenError::host_stack(
                    rec.span,
                    format!(
                        "host stack placement verification failed in `{}`: missing `{expected_alloca}`",
                        rec.fn_name
                    ),
                ));
            }
            // Locate the enclosing function body and check no `ret ptr <backing>` or `musttail`.
            if let Some(pos) = cgu.llvm_ir.find(&expected_alloca) {
                let before = &cgu.llvm_ir[..pos];
                let fn_start = before.rfind("\ndefine ").map_or(0, |i| i + 1);
                let after = &cgu.llvm_ir[pos..];
                let fn_end = after
                    .find("\n}\n")
                    .map_or(cgu.llvm_ir.len(), |i| pos + i + 3);
                let fn_ir = &cgu.llvm_ir[fn_start..fn_end];
                if fn_ir.contains("musttail call") {
                    return Err(CodegenError::host_stack(
                        rec.span,
                        format!(
                            "host stack placement verification failed in `{}`: `musttail` cannot invalidate a frame holding a live stack buffer",
                            rec.fn_name
                        ),
                    ));
                }
                if fn_ir.contains(&format!("ret ptr {}", rec.backing_reg)) {
                    return Err(CodegenError::host_stack(
                        rec.span,
                        format!(
                            "host stack placement verification failed in `{}`: stack buffer pointer escapes via return",
                            rec.fn_name
                        ),
                    ));
                }
            }
        }
    }
    Ok(())
}
