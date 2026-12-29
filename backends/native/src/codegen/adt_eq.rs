//! Typed structural equality for heap `Ptr` values (`TAG_ADT`, `TAG_DICT`,
//! `TAG_LIST`, `TAG_BOX`, `TAG_REF`) on `flick/native`.

use std::fmt::Write as _;

use flick_ir::{IrType, Lang, TypeRef};

use super::expr::FnLower;
use super::ir_writer::{FuncWriter, ModuleWriter, mangle_symbol};
use super::numeric::LlvmVal;
use super::runtime_calls::{RuntimeEmitter, TAG_ADT};
use super::types::{LlvmType, lang_of};
use super::unboxed::emit_unboxed_eq;

/// Bit 6 (`FLICK_FLAG_ADT_ALL_PTR`) in `flick_header_t.flags`: every payload
/// slot of this heap `TAG_ADT` stores a boxed `flick_header_t*` pointer.
const FLICK_FLAG_ADT_ALL_PTR: u16 = 1u16 << 6;

pub(super) fn mark_all_ptr_adt_flag(
    fw: &mut FuncWriter,
    obj: &str,
    tag_kind: u16,
    fields: &[LlvmVal],
) {
    if tag_kind == TAG_ADT && !fields.is_empty() && fields.iter().all(|f| f.ty == LlvmType::Ptr) {
        let fp = fw.fresh_reg("aflp");
        let fv = fw.fresh_reg("aflv");
        let fnx = fw.fresh_reg("afln");
        fw.emit(&format!(
            "{fp} = getelementptr inbounds %flick_header, ptr {obj}, i32 0, i32 2"
        ));
        fw.emit(&format!("{fv} = load i16, ptr {fp}"));
        fw.emit(&format!("{fnx} = or i16 {fv}, {FLICK_FLAG_ADT_ALL_PTR}"));
        fw.emit(&format!("store i16 {fnx}, ptr {fp}"));
    }
}

/// Emits a call to `@flick_val_deep_eq(ptr, ptr)` returning `i1`.
#[must_use]
pub(super) fn emit_deep_ptr_eq(
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    lhs: &LlvmVal,
    rhs: &LlvmVal,
) -> LlvmVal {
    rt.require_dict(mw);
    let raw = fw.fresh_reg("deq.i");
    let cmp = fw.fresh_reg("deq.b");
    fw.emit(&format!(
        "{raw} = call i32 @flick_val_deep_eq(ptr {}, ptr {})",
        lhs.repr, rhs.repr
    ));
    fw.emit(&format!("{cmp} = icmp ne i32 {raw}, 0"));
    LlvmVal::new(LlvmType::I1, cmp)
}

/// Returns `true` iff `ty` resolves to the built-in `List` type (not `Ref`, `Option`, `Result`).
pub(super) fn is_list_type(program: &flick_ir::Program, ty: Option<&TypeRef>) -> bool {
    let Some(t) = ty else {
        return false;
    };
    let mut cur = t;
    while let IrType::Forall { body, .. } = &**cur {
        cur = body;
    }
    match &**cur {
        IrType::Named { module, name, .. } => {
            lang_of(program, module, name) == Some(Lang::List)
                || (name == "List" && matches!(module.as_str(), "Prelude" | "Core" | "List"))
        }
        _ => false,
    }
}

impl FnLower<'_> {
    /// Emits structural equality for two borrowed heap `LlvmType::Ptr` values,
    /// dispatching to typed ADT comparison (skipping stored GADT dictionaries)
    /// when `ty` names a concrete ADT, pointer identity for `Ref`, and
    /// `flick_val_deep_eq` for polymorphic/opaque pointers.
    #[must_use]
    pub(super) fn emit_ptr_structural_eq(
        &mut self,
        lhs: &LlvmVal,
        rhs: &LlvmVal,
        ty: Option<&TypeRef>,
        negate: bool,
    ) -> LlvmVal {
        let eq = self.emit_ptr_eq_typed(lhs, rhs, ty);
        if negate {
            let ne = self.fw.fresh_reg("pne");
            self.fw.emit(&format!("{ne} = xor i1 {}, true", eq.repr));
            LlvmVal::new(LlvmType::I1, ne)
        } else {
            eq
        }
    }

    fn emit_ptr_eq_typed(&mut self, lhs: &LlvmVal, rhs: &LlvmVal, ty: Option<&TypeRef>) -> LlvmVal {
        let resolved = ty.map(|t| self.peel_alias_type(t));
        if let Some(t) = resolved.as_ref() {
            match &**t {
                IrType::Tuple(items) if !items.is_empty() => {
                    return self.emit_tuple_ptr_eq(lhs, rhs, items);
                }
                IrType::Named { module, name, .. } => {
                    match lang_of(self.program, module, name) {
                        Some(Lang::String) => {
                            return self
                                .rt
                                .emit_utf16_eq(self.mw, &mut self.fw, lhs, rhs, false);
                        }
                        Some(Lang::List) => {
                            let elem = super::collections::collection_item_type(Some(t));
                            return self.emit_list_eq(lhs, rhs, elem, false);
                        }
                        _ => {}
                    }
                    if is_ref_named(module, name) {
                        let cmp = self.fw.fresh_reg("refeq");
                        self.fw
                            .emit(&format!("{cmp} = icmp eq ptr {}, {}", lhs.repr, rhs.repr));
                        return LlvmVal::new(LlvmType::I1, cmp);
                    }
                    if let Some(helper) = self.ensure_adt_eq_helper(module, name) {
                        let out = self.fw.fresh_reg("adteq");
                        self.fw.emit(&format!(
                            "{out} = call i1 @{helper}(ptr {}, ptr {})",
                            lhs.repr, rhs.repr
                        ));
                        return LlvmVal::new(LlvmType::I1, out);
                    }
                }
                _ => {}
            }
        }
        emit_deep_ptr_eq(self.mw, self.rt, &mut self.fw, lhs, rhs)
    }

    fn emit_tuple_ptr_eq(&mut self, lhs: &LlvmVal, rhs: &LlvmVal, items: &[TypeRef]) -> LlvmVal {
        let ftypes: Vec<LlvmType> = items
            .iter()
            .map(|e| self.catalog.resolve_type(self.program, e))
            .collect();
        let uniform = items.len() <= super::unboxed::MAX_UNBOXED_FIELDS;
        let slot_tys = if uniform {
            vec![LlvmType::Ptr; ftypes.len()]
        } else {
            ftypes.clone()
        };
        let slot = self.fw.fresh_reg("teq.res");
        self.fw.emit_alloca(&slot, "i1");
        self.fw.emit(&format!("store i1 false, ptr {slot}"));
        let l_done = self.fw.fresh_label("teq.done");
        for (i, item_ty) in items.iter().enumerate() {
            let la =
                self.rt
                    .emit_load_aggregate_field(&mut self.fw, self.catalog, lhs, &slot_tys, i);
            let lb =
                self.rt
                    .emit_load_aggregate_field(&mut self.fw, self.catalog, rhs, &slot_tys, i);
            let feq = if la.ty == LlvmType::Ptr {
                if slot_tys[i] == LlvmType::Ptr && ftypes[i] != LlvmType::Ptr {
                    emit_deep_ptr_eq(self.mw, self.rt, &mut self.fw, &la, &lb)
                } else {
                    self.emit_ptr_eq_typed(&la, &lb, Some(item_ty))
                }
            } else {
                emit_unboxed_eq(
                    self.catalog,
                    self.mw,
                    self.rt,
                    &mut self.fw,
                    &la,
                    &lb,
                    false,
                )
            };
            let l_next = self.fw.fresh_label("teq.nx");
            self.fw.emit_term(&format!(
                "br i1 {}, label %{l_next}, label %{l_done}",
                feq.repr
            ));
            self.fw.start_block(&l_next);
        }
        self.fw.emit(&format!("store i1 true, ptr {slot}"));
        self.fw.emit_term(&format!("br label %{l_done}"));
        self.fw.start_block(&l_done);
        let res = self.fw.fresh_reg("teq.out");
        self.fw.emit(&format!("{res} = load i1, ptr {slot}"));
        LlvmVal::new(LlvmType::I1, res)
    }

    fn peel_alias_type(&self, ty: &TypeRef) -> TypeRef {
        let mut cur = ty.clone();
        for _ in 0..8 {
            match &*cur {
                IrType::Forall { body, .. } => cur = body.clone(),
                IrType::Named { module, name, .. } => {
                    let alias = self
                        .catalog
                        .index
                        .find_type_decl(self.program, module, name)
                        .and_then(|td| td.alias.as_ref());
                    if let Some(a) = alias {
                        cur = a.clone();
                    } else {
                        return cur;
                    }
                }
                _ => return cur,
            }
        }
        cur
    }

    #[expect(
        clippy::too_many_lines,
        reason = "emits cached structural ADT equality helper skipping trailing GADT dictionaries"
    )]
    fn ensure_adt_eq_helper(&mut self, module: &str, name: &str) -> Option<String> {
        let decl = self
            .catalog
            .index
            .find_type_decl(self.program, module, name)?;
        if decl.constructors.is_empty() || !decl.params.is_empty() {
            return None;
        }
        let ctors: Vec<(u32, Vec<LlvmType>, Vec<TypeRef>)> = decl
            .constructors
            .iter()
            .filter_map(|c| {
                let info = self.registry.lookup(module, &c.name)?;
                Some((info.tag, info.field_types.clone(), c.fields.clone()))
            })
            .collect();
        if ctors.is_empty() {
            return None;
        }
        let fn_name = format!(
            "__flick_adt_eq_{}",
            mangle_symbol(&format!("{module}.{name}"))
        );
        if !self.mw.emitted_helpers.insert(fn_name.clone()) {
            return Some(fn_name);
        }
        let mut fw = FuncWriter::new();
        fw.start_block("entry");
        let a = LlvmVal::new(LlvmType::Ptr, "%a");
        let b = LlvmVal::new(LlvmType::Ptr, "%b");
        let same = fw.fresh_reg("ae.same");
        let l_true = fw.fresh_label("ae.true");
        let l_null = fw.fresh_label("ae.null");
        let l_false = fw.fresh_label("ae.false");
        let l_tags = fw.fresh_label("ae.tags");
        let l_match = fw.fresh_label("ae.match");
        fw.emit(&format!("{same} = icmp eq ptr %a, %b"));
        fw.emit_term(&format!("br i1 {same}, label %{l_true}, label %{l_null}"));

        fw.start_block(&l_true);
        fw.emit_term("ret i1 true");

        fw.start_block(&l_false);
        fw.emit_term("ret i1 false");

        fw.start_block(&l_null);
        let an = fw.fresh_reg("ae.an");
        let bn = fw.fresh_reg("ae.bn");
        let any_n = fw.fresh_reg("ae.anyn");
        fw.emit(&format!("{an} = icmp eq ptr %a, null"));
        fw.emit(&format!("{bn} = icmp eq ptr %b, null"));
        fw.emit(&format!("{any_n} = or i1 {an}, {bn}"));
        fw.emit_term(&format!("br i1 {any_n}, label %{l_false}, label %{l_tags}"));

        fw.start_block(&l_tags);
        let ta = self.rt.emit_load_ctor_tag(&mut fw, &a);
        let tb = self.rt.emit_load_ctor_tag(&mut fw, &b);
        let same_t = fw.fresh_reg("ae.st");
        fw.emit(&format!("{same_t} = icmp eq i32 {}, {}", ta.repr, tb.repr));
        fw.emit_term(&format!(
            "br i1 {same_t}, label %{l_match}, label %{l_false}"
        ));

        fw.start_block(&l_match);
        let mut sw_arms = String::new();
        let mut arm_lbls = Vec::with_capacity(ctors.len());
        for (idx, (tag, _, _)) in ctors.iter().enumerate() {
            let lbl = fw.fresh_label(&format!("ae.c{idx}"));
            let _ = write!(sw_arms, " i32 {tag}, label %{lbl}");
            arm_lbls.push(lbl);
        }
        fw.emit_term(&format!(
            "switch i32 {}, label %{l_false} [{sw_arms} ]",
            ta.repr
        ));

        for ((_, ftys, frefs), lbl) in ctors.into_iter().zip(arm_lbls) {
            fw.start_block(&lbl);
            for (fidx, fref) in frefs.iter().enumerate() {
                let fa = self
                    .rt
                    .emit_load_aggregate_field(&mut fw, self.catalog, &a, &ftys, fidx);
                let fb = self
                    .rt
                    .emit_load_aggregate_field(&mut fw, self.catalog, &b, &ftys, fidx);
                let feq = if fa.ty == LlvmType::Ptr {
                    if let Some(sub_h) = self.resolve_nested_adt_helper(fref) {
                        let r = fw.fresh_reg("ae.sub");
                        fw.emit(&format!(
                            "{r} = call i1 @{sub_h}(ptr {}, ptr {})",
                            fa.repr, fb.repr
                        ));
                        LlvmVal::new(LlvmType::I1, r)
                    } else {
                        emit_deep_ptr_eq(self.mw, self.rt, &mut fw, &fa, &fb)
                    }
                } else {
                    emit_unboxed_eq(self.catalog, self.mw, self.rt, &mut fw, &fa, &fb, false)
                };
                let l_next = fw.fresh_label("ae.fn");
                fw.emit_term(&format!(
                    "br i1 {}, label %{l_next}, label %{l_false}",
                    feq.repr
                ));
                fw.start_block(&l_next);
            }
            fw.emit_term(&format!("br label %{l_true}"));
        }

        self.mw.push_function(&format!(
            "define internal i1 @{fn_name}(ptr %a, ptr %b) nounwind {{\n{fw}}}"
        ));
        Some(fn_name)
    }

    fn resolve_nested_adt_helper(&mut self, ty: &TypeRef) -> Option<String> {
        let resolved = self.peel_alias_type(ty);
        if let IrType::Named { module, name, .. } = &*resolved {
            if is_ref_named(module, name) || lang_of(self.program, module, name).is_some() {
                return None;
            }
            return self.ensure_adt_eq_helper(module, name);
        }
        None
    }
}

fn is_ref_named(module: &str, name: &str) -> bool {
    name == "Ref" && matches!(module, "Ref" | "Std.Ref" | "Prelude" | "Core")
}
