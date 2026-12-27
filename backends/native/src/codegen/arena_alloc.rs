//! Bounded bump-arena LLVM IR lowering helpers (`#2564`).
//!
//! Routes inferred non-escaping heap allocations through `flick_bump_arena_*`
//! (stamping `FLICK_FLAG_ARENA` to skip RC traffic in O(1)), registers drop
//! finalizers for mixed RC-child objects, resets loop arenas per iteration,
//! and destroys active arenas on every function exit or trap path.

use std::ptr;

use flick_backend_support::specialize::arena_infer::FnArenaPlan;
use flick_backend_support::specialize::{SpecExpr, SpecExprKind};

use super::expr::FnLower;
use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::runtime_calls::RuntimeEmitter;
use super::types::LlvmType;
use super::unboxed::UnboxedCatalog;

impl RuntimeEmitter {
    /// Declares freestanding C99 bounded bump-arena entry points and marks `ARENA` usage.
    pub fn require_bump_arena(&mut self, mw: &mut ModuleWriter) {
        self.usage.mark_arena();
        mw.declare_extern(
            "flick_bump_arena_create",
            "declare noalias ptr @flick_bump_arena_create(i32, i32) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bump_arena_alloc",
            "declare noalias ptr @flick_bump_arena_alloc(ptr, i32, i16, ptr) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bump_arena_reset",
            "declare void @flick_bump_arena_reset(ptr) nounwind",
        );
        mw.declare_extern(
            "flick_bump_arena_destroy",
            "declare void @flick_bump_arena_destroy(ptr) nounwind",
        );
        mw.declare_extern(
            "flick_bump_arena_utf16_concat",
            "declare noalias ptr @flick_bump_arena_utf16_concat(ptr, ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bump_arena_utf16_slice_i32",
            "declare noalias ptr @flick_bump_arena_utf16_slice_i32(ptr, ptr nocapture readonly, i32, i32) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bump_arena_utf16_from_i64",
            "declare noalias ptr @flick_bump_arena_utf16_from_i64(ptr, i64) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bump_arena_bytes_new",
            "declare noalias ptr @flick_bump_arena_bytes_new(ptr, ptr, i32) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bump_arena_array_new",
            "declare noalias ptr @flick_bump_arena_array_new(ptr, i32, i32, i32, i32, i16) nounwind willreturn",
        );
    }

    /// Emits a bump-arena heap aggregate with `FLICK_FLAG_ARENA`, attaching a
    /// LIFO drop finalizer whenever `needs_finalizer` or an inline unboxed
    /// aggregate field contains managed RC pointers.
    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors emit_heap_aggregate_with_reuse with arena pointer and finalizer flag"
    )]
    pub fn emit_arena_heap_aggregate(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        catalog: &UnboxedCatalog,
        arena_reg: &str,
        needs_finalizer: bool,
        tag_kind: u16,
        ctor_tag_repr: &str,
        fields: &[LlvmVal],
    ) -> LlvmVal {
        self.require_bump_arena(mw);
        let field_types: Vec<LlvmType> = fields.iter().map(|f| f.ty).collect();
        let (struct_ty, total_bytes) = self.aggregate_llvm_type(catalog, &field_types);
        let has_inline_ptr_agg = field_types
            .iter()
            .any(|&ft| matches!(ft, LlvmType::Agg(_)) && catalog.is_managed(ft));
        let drop_fn = if needs_finalizer || has_inline_ptr_agg {
            self.emit_drop_helper(mw, catalog, &struct_ty, &field_types)
        } else {
            "null".into()
        };
        let obj = fw.fresh_reg("aagg");
        fw.emit(&format!(
            "{obj} = call ptr @flick_bump_arena_alloc(ptr {arena_reg}, i32 {total_bytes}, i16 {tag_kind}, ptr {drop_fn})"
        ));
        let tag_ptr = fw.fresh_reg("atagp");
        fw.emit(&format!(
            "{tag_ptr} = getelementptr inbounds {struct_ty}, ptr {obj}, i32 0, i32 1"
        ));
        fw.emit(&format!("store i32 {ctor_tag_repr}, ptr {tag_ptr}"));
        for (idx, field) in fields.iter().enumerate() {
            let fptr = fw.fresh_reg("afldp");
            fw.emit(&format!(
                "{fptr} = getelementptr inbounds {struct_ty}, ptr {obj}, i32 0, i32 {}",
                idx + 2
            ));
            fw.emit(&format!(
                "store {} {}, ptr {fptr}",
                field.ty.ir_name(),
                field.repr
            ));
        }
        LlvmVal::new(LlvmType::Ptr, obj)
    }

    pub fn emit_arena_utf16_concat(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        arena_reg: &str,
        lhs: &LlvmVal,
        rhs: &LlvmVal,
    ) -> LlvmVal {
        self.require_utf16(mw);
        self.require_bump_arena(mw);
        let out = fw.fresh_reg("astrcat");
        fw.emit(&format!(
            "{out} = call ptr @flick_bump_arena_utf16_concat(ptr {arena_reg}, ptr {}, ptr {})",
            lhs.repr, rhs.repr
        ));
        LlvmVal::new(LlvmType::Ptr, out)
    }

    pub fn emit_arena_utf16_slice(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        arena_reg: &str,
        src: &LlvmVal,
        start: &LlvmVal,
        end: &LlvmVal,
    ) -> LlvmVal {
        self.require_utf16(mw);
        self.require_bump_arena(mw);
        let out = fw.fresh_reg("aslice");
        fw.emit(&format!(
            "{out} = call ptr @flick_bump_arena_utf16_slice_i32(ptr {arena_reg}, ptr {}, i32 {}, i32 {})",
            src.repr, start.repr, end.repr
        ));
        LlvmVal::new(LlvmType::Ptr, out)
    }

    pub fn emit_arena_utf16_from_i64(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        arena_reg: &str,
        val_i64: &str,
    ) -> LlvmVal {
        self.require_utf16(mw);
        self.require_bump_arena(mw);
        let out = fw.fresh_reg("aitos");
        fw.emit(&format!(
            "{out} = call ptr @flick_bump_arena_utf16_from_i64(ptr {arena_reg}, i64 {val_i64})"
        ));
        LlvmVal::new(LlvmType::Ptr, out)
    }

    pub fn emit_arena_bytes_empty(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        arena_reg: &str,
    ) -> LlvmVal {
        self.require_bytes(mw);
        self.require_bump_arena(mw);
        let out = fw.fresh_reg("abemp");
        fw.emit(&format!(
            "{out} = call ptr @flick_bump_arena_bytes_new(ptr {arena_reg}, ptr null, i32 0)"
        ));
        LlvmVal::new(LlvmType::Ptr, out)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "forwards typed flick_array_t layout parameters into arena allocator"
    )]
    pub fn emit_arena_array_new(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        arena_reg: &str,
        len: u32,
        elem_size: u32,
        elem_kind: u32,
        tag: u16,
    ) -> LlvmVal {
        self.require_array(mw);
        self.require_bump_arena(mw);
        let out = fw.fresh_reg("alist");
        fw.emit(&format!(
            "{out} = call ptr @flick_bump_arena_array_new(ptr {arena_reg}, i32 {len}, i32 {len}, i32 {elem_size}, i32 {elem_kind}, i16 {tag})"
        ));
        LlvmVal::new(LlvmType::Ptr, out)
    }
}

impl FnLower<'_> {
    /// Installs `plan` and creates the function-level inferred bump arena (if admitted).
    pub(super) fn init_fn_arena(&mut self, plan: Option<&FnArenaPlan>) {
        self.fn_arena_plan = plan.cloned();
        self.active_arenas.clear();
        self.arena_locals.clear();
        let Some(p) = &self.fn_arena_plan else {
            return;
        };
        let Some(sid) = p.function_scope else {
            return;
        };
        let Some(scope) = p.scope(sid) else {
            return;
        };
        let init = scope.initial_slab_bytes;
        let max_ret = scope.max_retained_bytes;
        self.rt.require_bump_arena(self.mw);
        let reg = self.fw.fresh_reg("arena.fn");
        self.fw.emit(&format!(
            "{reg} = call ptr @flick_bump_arena_create(i32 {init}, i32 {max_ret})"
        ));
        self.active_arenas.push((sid, reg));
    }

    /// Creates a loop-local inferred bump arena before entering `loop_expr`,
    /// returning its SSA pointer register if this loop admitted one.
    pub(super) fn enter_loop_arena(&mut self, loop_expr: &SpecExpr) -> Option<String> {
        let loop_nid = ptr::from_ref(loop_expr) as usize;
        let (sid, init, max_ret) = {
            let plan = self.fn_arena_plan.as_ref()?;
            let &sid = plan.loop_scopes.get(&loop_nid)?;
            let scope = plan.scope(sid)?;
            (sid, scope.initial_slab_bytes, scope.max_retained_bytes)
        };
        self.rt.require_bump_arena(self.mw);
        let reg = self.fw.fresh_reg("arena.loop");
        self.fw.emit(&format!(
            "{reg} = call ptr @flick_bump_arena_create(i32 {init}, i32 {max_ret})"
        ));
        self.active_arenas.push((sid, reg.clone()));
        Some(reg)
    }

    /// Resets a loop-local arena at iteration end (reclaiming spike slabs and
    /// running LIFO finalizers).
    pub(super) fn reset_loop_arena_opt(&mut self, reg: Option<&str>) {
        if let Some(arena_reg) = reg {
            self.fw.emit(&format!(
                "call void @flick_bump_arena_reset(ptr {arena_reg})"
            ));
        }
    }

    /// Pops and destroys a loop-local arena at `lbl_done`.
    pub(super) fn exit_loop_arena_opt(&mut self, reg: Option<&str>) {
        if let Some(arena_reg) = reg {
            let _ = self.active_arenas.pop();
            self.fw.emit(&format!(
                "call void @flick_bump_arena_destroy(ptr {arena_reg})"
            ));
        }
    }

    /// Destroys arenas strictly deeper than `keep_depth` without mutating
    /// `self.active_arenas` (used on `break` / `continue` branches).
    pub(super) fn emit_destroy_arenas_from(&mut self, keep_depth: usize) {
        let regs: Vec<String> = self
            .active_arenas
            .iter()
            .skip(keep_depth)
            .rev()
            .map(|(_, r)| r.clone())
            .collect();
        for reg in regs {
            self.fw
                .emit(&format!("call void @flick_bump_arena_destroy(ptr {reg})"));
        }
    }

    /// Destroys all active arenas in LIFO order before function exit, tail call,
    /// or trap (does not pop `active_arenas` so sibling CFG branches remain intact).
    pub(super) fn emit_destroy_all_arenas(&mut self) {
        self.emit_destroy_arenas_from(0);
    }

    /// On a `LoopSelf` tail-recursion back-edge: destroys any inner loop arenas
    /// and resets the function-level arena in place for bounded memory reuse.
    pub(super) fn emit_reset_for_self_tail(&mut self) {
        let has_fn_arena = self
            .fn_arena_plan
            .as_ref()
            .and_then(|p| p.function_scope)
            .is_some();
        if has_fn_arena && !self.active_arenas.is_empty() {
            self.emit_destroy_arenas_from(1);
            let fn_reg = self.active_arenas[0].1.clone();
            self.fw
                .emit(&format!("call void @flick_bump_arena_reset(ptr {fn_reg})"));
        } else {
            self.emit_destroy_all_arenas();
        }
    }

    /// Returns `(arena_ptr_reg, needs_finalizer)` if `expr` is an admitted
    /// allocation site whose owning bump arena is currently active.
    #[must_use]
    pub(super) fn active_arena_for(&self, expr: &SpecExpr) -> Option<(String, bool)> {
        let plan = self.fn_arena_plan.as_ref()?;
        let nid = ptr::from_ref(expr) as usize;
        let &(sid, needs_fin) = plan.site_to_scope.get(&nid)?;
        let (_, reg) = self.active_arenas.iter().rev().find(|(s, _)| *s == sid)?;
        Some((reg.clone(), needs_fin))
    }

    /// Returns `true` when `expr` (after stripping no-op lifts) evaluates
    /// directly to a provably arena-local `FLICK_FLAG_ARENA` pointer.
    #[must_use]
    pub(super) fn is_arena_value_expr(&self, mut expr: &SpecExpr) -> bool {
        while let SpecExprKind::Lift(inner, _) = &expr.kind {
            expr = inner;
        }
        if self.active_arena_for(expr).is_some() {
            return true;
        }
        matches!(&expr.kind, SpecExprKind::Local(name) if self.arena_locals.contains(name))
    }

    /// Emits a heap aggregate (`TAG_ADT`) into an inferred bump arena when
    /// `whole` is admitted, or falls back to Perceus RC / `DropReuse`.
    pub(super) fn emit_adt_arena_or_rc(
        &mut self,
        whole: &SpecExpr,
        ctor_tag: &str,
        vals: &[LlvmVal],
    ) -> LlvmVal {
        if let Some((arena_reg, needs_fin)) = self.active_arena_for(whole) {
            return self.rt.emit_arena_heap_aggregate(
                self.mw,
                &mut self.fw,
                self.catalog,
                &arena_reg,
                needs_fin,
                super::runtime_calls::TAG_ADT,
                ctor_tag,
                vals,
            );
        }
        let reuse_tok = self.pending_reuse.take();
        self.rt.emit_heap_aggregate_with_reuse(
            self.mw,
            &mut self.fw,
            self.catalog,
            reuse_tok.as_ref(),
            super::runtime_calls::TAG_ADT,
            ctor_tag,
            vals,
        )
    }

    pub(super) fn emit_utf16_slice_arena_or_rc(
        &mut self,
        whole: &SpecExpr,
        src: &LlvmVal,
        start: &LlvmVal,
        end: &LlvmVal,
    ) -> LlvmVal {
        if let Some((arena_reg, _)) = self.active_arena_for(whole) {
            return self.rt.emit_arena_utf16_slice(
                self.mw,
                &mut self.fw,
                &arena_reg,
                src,
                start,
                end,
            );
        }
        self.rt.require_utf16(self.mw);
        let r = self.fw.fresh_reg("sslice");
        self.fw.emit(&format!(
            "{r} = call ptr @flick_utf16_slice_i32(ptr {}, i32 {}, i32 {})",
            src.repr, start.repr, end.repr
        ));
        LlvmVal::new(LlvmType::Ptr, r)
    }

    pub(super) fn emit_bytes_empty_arena_or_rc(&mut self, whole: &SpecExpr) -> LlvmVal {
        if let Some((arena_reg, _)) = self.active_arena_for(whole) {
            return self
                .rt
                .emit_arena_bytes_empty(self.mw, &mut self.fw, &arena_reg);
        }
        self.rt.require_bytes(self.mw);
        let out = self.fw.fresh_reg("bemp");
        self.fw.emit(&format!(
            "{out} = call ptr @flick_bytes_new(ptr null, i32 0)"
        ));
        LlvmVal::new(LlvmType::Ptr, out)
    }
}
