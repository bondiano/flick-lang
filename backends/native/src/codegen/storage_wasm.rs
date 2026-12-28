//! Local-record slot helpers and pre-lowering arena/pool refusal on `wasm32` targets.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, SpecStmt, SpecializedProgram};
use flick_ir::{IrType, ItemKind, Program, StorageLayout, StorageOp, StorageOwner, TypeRef};

use super::CodegenError;
use super::collections::{emit_array_element_load, emit_array_element_store};
use super::expr::FnLower;
use super::numeric::LlvmVal;
use super::types::LlvmType;

impl FnLower<'_> {
    pub(super) fn local_record_boxed_slots(&mut self, rec_ty: Option<&TypeRef>) -> bool {
        let Some(ty) = rec_ty else {
            return true;
        };
        let IrType::Named { args, .. } = &**ty else {
            return true;
        };
        let Some(row) = args.get(1) else {
            return true;
        };
        let IrType::Record { fields, .. } = &**row else {
            return true;
        };
        let layout = StorageLayout {
            owner: StorageOwner::Local(String::new()),
            fields,
            tail: None,
        };
        fields.iter().any(|(label, t)| {
            let fty = layout.slot(label).map_or(t, |(_, inner)| inner);
            !self.catalog.resolve_type(self.program, fty).is_scalar()
        })
    }

    pub(super) fn load_local_record_slot(
        &mut self,
        rec: &LlvmVal,
        rec_ty: Option<&TypeRef>,
        slot_idx: usize,
        target_ty: LlvmType,
    ) -> LlvmVal {
        let idx_val = LlvmVal::new(LlvmType::I32, slot_idx.to_string());
        if self.local_record_boxed_slots(rec_ty) {
            let loaded = self.fw.fresh_reg("lrf");
            self.fw.emit(&format!(
                "{loaded} = call ptr @flick_array_load_ptr_retained(ptr {}, i32 {})",
                rec.repr, idx_val.repr
            ));
            self.coerce(LlvmVal::new(LlvmType::Ptr, loaded), target_ty)
        } else {
            let raw = emit_array_element_load(self, rec, &idx_val, LlvmType::I64, 8, 0);
            self.unpack_scalar_from_i64(raw, target_ty)
        }
    }

    pub(super) fn store_local_record_slot(
        &mut self,
        rec: &LlvmVal,
        rec_ty: Option<&TypeRef>,
        slot_idx: usize,
        val: LlvmVal,
        target_ty: LlvmType,
    ) {
        let idx_val = LlvmVal::new(LlvmType::I32, slot_idx.to_string());
        if self.local_record_boxed_slots(rec_ty) {
            let boxed = self.coerce(val, LlvmType::Ptr);
            self.fw.emit(&format!(
                "call void @flick_array_store_ptr(ptr {}, i32 {}, ptr {})",
                rec.repr, idx_val.repr, boxed.repr
            ));
        } else {
            let coerced = self.coerce(val, target_ty);
            let packed = self.pack_scalar_to_i64(coerced);
            emit_array_element_store(self, rec, &idx_val, packed, LlvmType::I64, 8, 0);
        }
    }

    pub(super) fn pack_scalar_to_i64(&mut self, val: LlvmVal) -> LlvmVal {
        match val.ty {
            LlvmType::I64 => val,
            LlvmType::F64 => {
                let r = self.fw.fresh_reg("f2i");
                self.fw
                    .emit(&format!("{r} = bitcast double {} to i64", val.repr));
                LlvmVal::new(LlvmType::I64, r)
            }
            LlvmType::F32 => {
                let b = self.fw.fresh_reg("f32i");
                let r = self.fw.fresh_reg("zext");
                self.fw
                    .emit(&format!("{b} = bitcast float {} to i32", val.repr));
                self.fw.emit(&format!("{r} = zext i32 {b} to i64"));
                LlvmVal::new(LlvmType::I64, r)
            }
            t if t.int_bits().is_some() => {
                let r = self.fw.fresh_reg("zext");
                self.fw
                    .emit(&format!("{r} = zext {} {} to i64", t.ir_name(), val.repr));
                LlvmVal::new(LlvmType::I64, r)
            }
            _ => self.coerce(val, LlvmType::I64),
        }
    }

    pub(super) fn unpack_scalar_from_i64(&mut self, raw: LlvmVal, target: LlvmType) -> LlvmVal {
        match target {
            LlvmType::I64 => raw,
            LlvmType::F64 => {
                let r = self.fw.fresh_reg("i2f");
                self.fw
                    .emit(&format!("{r} = bitcast i64 {} to double", raw.repr));
                LlvmVal::new(LlvmType::F64, r)
            }
            LlvmType::F32 => {
                let t = self.fw.fresh_reg("tr");
                let r = self.fw.fresh_reg("i2f32");
                self.fw
                    .emit(&format!("{t} = trunc i64 {} to i32", raw.repr));
                self.fw.emit(&format!("{r} = bitcast i32 {t} to float"));
                LlvmVal::new(LlvmType::F32, r)
            }
            t if t.int_bits().is_some() => {
                let r = self.fw.fresh_reg("tr");
                self.fw
                    .emit(&format!("{r} = trunc i64 {} to {}", raw.repr, t.ir_name()));
                LlvmVal::new(t, r)
            }
            _ => raw,
        }
    }

    pub(super) fn emit_array_bounds_check(&mut self, arr: &LlvmVal, idx: &LlvmVal) {
        let len = self.fw.fresh_reg("blen");
        let ok = self.fw.fresh_reg("bok");
        self.fw.emit(&format!(
            "{len} = call i32 @flick_array_len(ptr {})",
            arr.repr
        ));
        self.fw
            .emit(&format!("{ok} = icmp ult i32 {}, {len}", idx.repr));
        let lbl_ok = self.fw.fresh_label("bchk.ok");
        let lbl_trap = self.fw.fresh_label("bchk.trap");
        self.fw
            .emit_term(&format!("br i1 {ok}, label %{lbl_ok}, label %{lbl_trap}"));
        self.fw.start_block(&lbl_trap);
        self.rt.require_trap(self.mw);
        self.fw.emit("call void @llvm.trap()");
        self.fw.emit_term("unreachable");
        self.fw.start_block(&lbl_ok);
    }
}

/// Refuses arena and buffer-pool operations on `wasm32` targets before lowering
/// surrounding `scope` / owner-evidence wrappers so users get the named refusal.
pub(super) fn reject_wasm_arenas(
    program: &Program,
    specialized: &SpecializedProgram,
) -> Result<(), CodegenError> {
    let mut arena_foreigns: BTreeSet<(&str, &str)> = BTreeSet::new();
    for module in &program.modules {
        for item in &module.items {
            if let ItemKind::Foreign(f) = &item.kind
                && let Some(("flick:rt", member)) = f.binding.module_export()
                && (member.starts_with("arena")
                    || member.starts_with("bufferPool")
                    || member == "staticArea")
            {
                arena_foreigns.insert((module.name.as_str(), f.name.as_str()));
            }
        }
    }
    for def in specialized.definitions.values() {
        scan_wasm_arenas(&def.body, &arena_foreigns)?;
    }
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "structural AST scan over SpecExprKind for wasm32 arena/pool refusal"
)]
fn scan_wasm_arenas(
    expr: &SpecExpr,
    arena_foreigns: &BTreeSet<(&str, &str)>,
) -> Result<(), CodegenError> {
    match &expr.kind {
        SpecExprKind::CallForeign { module, name, .. }
            if arena_foreigns.contains(&(module.as_str(), name.as_str())) =>
        {
            Err(CodegenError::at(
                expr.span,
                format!(
                    "direct Wasm does not support arenas or buffer pools: `{module}.{name}` needs the vm, js or go target"
                ),
            ))
        }
        SpecExprKind::Storage(
            StorageOp::SlotLength
            | StorageOp::SlotLoad { .. }
            | StorageOp::SlotStore { .. }
            | StorageOp::SlotToList { .. },
            _,
            _,
        ) => Err(CodegenError::at(
            expr.span,
            "direct Wasm does not support arenas or buffer pools: a pool slot needs the vm, js or go target",
        )),
        SpecExprKind::Block(stmts, tail) => {
            for stmt in stmts {
                let val = match stmt {
                    SpecStmt::Let { value, .. }
                    | SpecStmt::Var { value, .. }
                    | SpecStmt::Assign(_, value)
                    | SpecStmt::Expr(value)
                    | SpecStmt::Fun { value, .. } => value,
                };
                scan_wasm_arenas(val, arena_foreigns)?;
            }
            scan_wasm_arenas(tail, arena_foreigns)
        }
        SpecExprKind::If(c, t, e) => {
            scan_wasm_arenas(c, arena_foreigns)?;
            scan_wasm_arenas(t, arena_foreigns)?;
            scan_wasm_arenas(e, arena_foreigns)
        }
        SpecExprKind::Match(s, arms) => {
            scan_wasm_arenas(s, arena_foreigns)?;
            for arm in arms {
                if let Some(g) = &arm.guard {
                    scan_wasm_arenas(g, arena_foreigns)?;
                }
                scan_wasm_arenas(&arm.body, arena_foreigns)?;
            }
            Ok(())
        }
        SpecExprKind::Binary(_, l, r)
        | SpecExprKind::App {
            func: l, arg: r, ..
        }
        | SpecExprKind::RecordOverlay(l, r)
        | SpecExprKind::WithOwnerEvidence(l, r) => {
            scan_wasm_arenas(l, arena_foreigns)?;
            scan_wasm_arenas(r, arena_foreigns)
        }
        SpecExprKind::Not(e)
        | SpecExprKind::Neg(_, e)
        | SpecExprKind::Ignore(e)
        | SpecExprKind::Unwrap(e)
        | SpecExprKind::Await(e)
        | SpecExprKind::Task(e)
        | SpecExprKind::Yield(e)
        | SpecExprKind::Lift(e, _)
        | SpecExprKind::Dicts(e, _)
        | SpecExprKind::Within(_, e)
        | SpecExprKind::Box { expr: e, .. }
        | SpecExprKind::Unbox { expr: e, .. }
        | SpecExprKind::FieldOffset { record: e, .. }
        | SpecExprKind::FieldByLabel { record: e, .. }
        | SpecExprKind::Lambda { body: e, .. }
        | SpecExprKind::Abstract(_, e)
        | SpecExprKind::Generate { body: e, .. } => scan_wasm_arenas(e, arena_foreigns),
        SpecExprKind::Tuple(es) | SpecExprKind::List(es) | SpecExprKind::Storage(_, es, _) => {
            for e in es {
                scan_wasm_arenas(e, arena_foreigns)?;
            }
            Ok(())
        }
        SpecExprKind::Record { fields, .. } | SpecExprKind::Dictionary(fields) => {
            for (_, e) in fields {
                scan_wasm_arenas(e, arena_foreigns)?;
            }
            Ok(())
        }
        SpecExprKind::UpdateOffset { record, fields } => {
            scan_wasm_arenas(record, arena_foreigns)?;
            for (_, _, _, e) in fields {
                scan_wasm_arenas(e, arena_foreigns)?;
            }
            Ok(())
        }
        SpecExprKind::UpdateByLabel { record, fields } => {
            scan_wasm_arenas(record, arena_foreigns)?;
            for (_, e) in fields {
                scan_wasm_arenas(e, arena_foreigns)?;
            }
            Ok(())
        }
        SpecExprKind::Loop { condition, body } => {
            scan_wasm_arenas(condition, arena_foreigns)?;
            scan_wasm_arenas(body, arena_foreigns)
        }
        SpecExprKind::ControlLoop {
            condition, body, ..
        } => {
            if let Some(c) = condition {
                scan_wasm_arenas(c, arena_foreigns)?;
            }
            scan_wasm_arenas(body, arena_foreigns)
        }
        SpecExprKind::LoopExit { value: Some(v), .. } => scan_wasm_arenas(v, arena_foreigns),
        SpecExprKind::Each {
            stop, source, body, ..
        } => {
            if let Some(s) = stop {
                scan_wasm_arenas(s, arena_foreigns)?;
            }
            scan_wasm_arenas(source, arena_foreigns)?;
            scan_wasm_arenas(body, arena_foreigns)
        }
        SpecExprKind::Handle(h) => {
            scan_wasm_arenas(&h.body, arena_foreigns)?;
            if let Some(r) = &h.ret {
                scan_wasm_arenas(r, arena_foreigns)?;
            }
            for a in &h.errors {
                scan_wasm_arenas(&a.body, arena_foreigns)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}
