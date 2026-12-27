//! Dense collection loop hoisting, runtime overlap guarding, and LLVM SIMD
//! metadata emission for `flick/native` (`#2562`).
//!
//! Consumes [`DenseLoopProof`] from `flick-backend-support`, hoists contiguous
//! buffer pointers (`flick_array_data` / `flick_bytes_data` / `flick_owned_data_ptr`)
//! and lengths outside loops, eliminates proven per-iteration bounds checks,
//! emits runtime byte-range disjointness guards with `!alias.scope`/`!noalias`
//! and `!llvm.loop.vectorize.enable` metadata, and preserves exact checked
//! scalar fallbacks whenever any premise is unproved or buffers overlap.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use flick_backend_support::specialize::SpecExpr;
use flick_backend_support::specialize::dense_loop::{
    AliasingProof, DenseBoundExpr, DenseBufferSummary, DenseCollectionKind, DenseElemKind,
    DenseLoopContext, DenseLoopKind, DenseLoopProof, prove_dense_while_loop,
};

use super::CodegenError;
use super::expr::FnLower;
use super::ir_writer::ModuleWriter;
use super::ownership::emit_release_val;
use super::types::LlvmType;

/// Lexical scope facts tracked inside [`FnLower`] for symbolic dense-loop proofs.
#[derive(Debug, Clone, Default)]
pub struct DenseScope {
    /// Mutable `var`s initialized to `0` and not yet reassigned.
    pub zero_vars: BTreeSet<String>,
    /// Invariant `let` bindings known equal to `len(buffer)`.
    pub len_bindings: BTreeMap<String, (String, DenseCollectionKind)>,
    /// Freshly allocated local buffer bindings not aliased or sliced.
    pub fresh_buffers: BTreeSet<String>,
}

/// One collection buffer hoisted before entering a proved dense loop.
#[derive(Debug, Clone)]
pub(super) struct HoistedBuffer {
    pub data_ptr: String,
    pub len_reg: String,
    pub elem_ty: LlvmType,
    pub elem_size: u32,
    pub align: u32,
    /// Optional `(alias_scope_list_id, noalias_list_id)` metadata IDs.
    pub alias_meta: Option<(u32, u32)>,
}

/// Active `#2562` dense-loop state while lowering a proved fast-path loop body.
#[derive(Debug, Clone)]
pub(super) struct ActiveDenseLoop {
    pub proof: DenseLoopProof,
    pub hoisted: BTreeMap<String, HoistedBuffer>,
}

/// Emits `!llvm.loop` vectorization and interleaving metadata nodes on `mw`.
pub(super) fn alloc_loop_vectorize_meta(
    mw: &mut ModuleWriter,
    enable: bool,
    interleave_count: u32,
) -> u32 {
    let loop_id = mw.reserve_meta_id();
    let en_val = if enable { "true" } else { "false" };
    let vec_en = mw.push_meta(format!("!{{!\"llvm.loop.vectorize.enable\", i1 {en_val}}}"));
    if enable && interleave_count > 1 {
        let ilv = mw.push_meta(format!(
            "!{{!\"llvm.loop.interleave.count\", i32 {interleave_count}}}"
        ));
        mw.define_meta(
            loop_id,
            format!("distinct !{{!{loop_id}, !{vec_en}, !{ilv}}}"),
        );
    } else {
        mw.define_meta(loop_id, format!("distinct !{{!{loop_id}, !{vec_en}}}"));
    }
    loop_id
}

/// Emits a distinct alias domain and per-buffer `(alias.scope, noalias)` metadata IDs.
pub(super) fn alloc_alias_scopes(mw: &mut ModuleWriter, names: &[&str]) -> Vec<(u32, u32)> {
    if names.len() < 2 {
        return Vec::new();
    }
    let dom = mw.reserve_meta_id();
    mw.define_meta(
        dom,
        format!("distinct !{{!{dom}, !\"flick.dense.domain.{dom}\"}}"),
    );
    let mut scopes = Vec::with_capacity(names.len());
    for name in names {
        let sid = mw.reserve_meta_id();
        mw.define_meta(sid, format!("distinct !{{!{sid}, !{dom}, !\"{name}\"}}"));
        scopes.push(sid);
    }
    let mut out = Vec::with_capacity(names.len());
    for (i, &sid) in scopes.iter().enumerate() {
        let scope_list = mw.push_meta(format!("!{{!{sid}}}"));
        let mut others = String::new();
        for (j, &osid) in scopes.iter().enumerate() {
            if i == j {
                continue;
            }
            if !others.is_empty() {
                others.push_str(", ");
            }
            let _ = write!(others, "!{osid}");
        }
        let noalias_list = mw.push_meta(format!("!{{{others}}}"));
        out.push((scope_list, noalias_list));
    }
    out
}

pub(super) fn llvm_type_of_dense_elem(kind: DenseElemKind) -> LlvmType {
    match kind {
        DenseElemKind::Byte => LlvmType::I8,
        DenseElemKind::Bool => LlvmType::I1,
        DenseElemKind::Int16 => LlvmType::I16,
        DenseElemKind::Int32 => LlvmType::I32,
        DenseElemKind::Int64 => LlvmType::I64,
        DenseElemKind::Float32 => LlvmType::F32,
        DenseElemKind::Float64 => LlvmType::F64,
    }
}

impl FnLower<'_> {
    /// Checks whether a `while` / `ControlLoop` qualifies for dense-loop hoisting + SIMD,
    /// emitting the hoisted vectorized loop (with pre-loop guard + scalar fallback when needed).
    #[expect(
        clippy::too_many_lines,
        reason = "coordinates proof check, buffer hoisting, disjointness guard, SIMD fast loop, and scalar fallback"
    )]
    pub(super) fn try_lower_dense_loop(
        &mut self,
        cond: &SpecExpr,
        body: &SpecExpr,
        loop_id: Option<&str>,
        loop_live: &BTreeSet<String>,
    ) -> Result<bool, CodegenError> {
        if !self.dense_simd_enabled
            || self.active_dense_loop.is_some()
            || self.active_range_proof.is_some()
        {
            return Ok(false);
        }
        let proof = {
            let resolver = |m: &str, n: &str| self.lookup_foreign_binding(m, n);
            let ctx = DenseLoopContext {
                known_zero_vars: &self.dense_scope.zero_vars,
                known_len_bindings: &self.dense_scope.len_bindings,
                fresh_exclusive_buffers: &self.dense_scope.fresh_buffers,
                ownership_evidence: self.ownership_evidence,
                current_item: self.current_item.as_deref(),
                lang: &self.program.lang,
                foreign_resolver: &resolver,
            };
            match prove_dense_while_loop(cond, body, loop_id, &ctx) {
                Ok(p) => p,
                Err(_) => return Ok(false),
            }
        };

        let Some((idx_slot, LlvmType::I32)) = self.vars.get(&proof.index_var).cloned() else {
            return Ok(false);
        };
        if !proof
            .buffers
            .iter()
            .all(|b| matches!(self.locals.get(&b.var_name), Some(v) if v.ty == LlvmType::Ptr))
        {
            return Ok(false);
        }

        if let DenseLoopKind::ByteScan(plan) = proof.loop_kind.clone() {
            return self.try_emit_dense_byte_scan(
                &proof, &plan, &idx_slot, cond, body, loop_id, loop_live,
            );
        }

        let use_alias_meta = matches!(
            proof.non_aliasing,
            AliasingProof::ProvenDisjoint | AliasingProof::RequiresRuntimeGuard
        ) && proof.buffers.len() >= 2;
        let alias_pairs = if use_alias_meta {
            let names: Vec<&str> = proof.buffers.iter().map(|b| b.var_name.as_str()).collect();
            alloc_alias_scopes(self.mw, &names)
        } else {
            Vec::new()
        };
        let mut hoisted = BTreeMap::new();
        for (idx, summary) in proof.buffers.iter().enumerate() {
            let alias_meta = alias_pairs.get(idx).copied();
            let hb = self.hoist_dense_buffer(summary, alias_meta);
            hoisted.insert(summary.var_name.clone(), hb);
        }
        let Some(bound_reg) = self.resolve_dense_bound(&proof.len_expr, &hoisted) else {
            return Ok(false);
        };

        let vec_enabled = self.rt.profile.simd_vector_enabled();
        let loop_meta =
            alloc_loop_vectorize_meta(self.mw, vec_enabled, if vec_enabled { 2 } else { 1 });

        let lbl_fast_cond = self.fw.fresh_label("dense.fast.cond");
        let lbl_fast_body = self.fw.fresh_label("dense.fast.body");
        let lbl_done = self.fw.fresh_label("dense.done");
        let needs_guard = proof.needs_runtime_guard();
        let lbl_slow_cond = needs_guard.then(|| self.fw.fresh_label("dense.slow.cond"));
        let lbl_slow_body = needs_guard.then(|| self.fw.fresh_label("dense.slow.body"));

        if needs_guard {
            let i_init = self.fw.fresh_reg("dg.i0");
            self.fw
                .emit(&format!("{i_init} = load i32, ptr {idx_slot}"));
            let nonempty = self.fw.fresh_reg("dg.ne");
            self.fw
                .emit(&format!("{nonempty} = icmp slt i32 {i_init}, {bound_reg}"));
            let lbl_chk = self.fw.fresh_label("dense.guard");
            self.fw.emit_term(&format!(
                "br i1 {nonempty}, label %{lbl_chk}, label %{lbl_done}"
            ));
            self.fw.start_block(&lbl_chk);
            let ok = self.emit_dense_entry_guard(&proof, &hoisted, &i_init, &bound_reg);
            let slow_lbl = lbl_slow_cond.as_deref().expect("slow label");
            self.fw.emit_term(&format!(
                "br i1 {ok}, label %{lbl_fast_cond}, label %{slow_lbl}"
            ));
        } else {
            self.fw.emit_term(&format!("br label %{lbl_fast_cond}"));
        }

        let saved_owned = self.owned.clone();

        self.active_dense_loop = Some(ActiveDenseLoop { proof, hoisted });
        self.fw.start_block(&lbl_fast_cond);
        let i_cur = self.fw.fresh_reg("df.i");
        self.fw.emit(&format!("{i_cur} = load i32, ptr {idx_slot}"));
        let fcmp = self.fw.fresh_reg("df.cmp");
        self.fw
            .emit(&format!("{fcmp} = icmp slt i32 {i_cur}, {bound_reg}"));
        self.fw.emit_term(&format!(
            "br i1 {fcmp}, label %{lbl_fast_body}, label %{lbl_done}"
        ));
        self.fw.start_block(&lbl_fast_body);
        let fval = self.lower_expr_live(body, loop_live)?;
        if !self.fw.terminated {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &fval);
            self.trim_owned(&BTreeSet::new());
            self.fw.emit_term(&format!(
                "br label %{lbl_fast_cond}, !llvm.loop !{loop_meta}"
            ));
        }
        self.active_dense_loop = None;

        if let (Some(slow_c), Some(slow_b)) = (lbl_slow_cond, lbl_slow_body) {
            self.owned = saved_owned;
            self.fw.start_block(&slow_c);
            let sc = self.lower_expr_live(cond, loop_live)?;
            self.fw.emit_term(&format!(
                "br i1 {}, label %{slow_b}, label %{lbl_done}",
                sc.repr
            ));
            self.fw.start_block(&slow_b);
            let sval = self.lower_expr_live(body, loop_live)?;
            if !self.fw.terminated {
                emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &sval);
                self.trim_owned(&BTreeSet::new());
                self.fw.emit_term(&format!("br label %{slow_c}"));
            }
        }

        self.fw.start_block(&lbl_done);
        Ok(true)
    }

    pub(super) fn hoist_dense_buffer(
        &mut self,
        summary: &DenseBufferSummary,
        alias_meta: Option<(u32, u32)>,
    ) -> HoistedBuffer {
        let handle = self.locals[&summary.var_name].repr.clone();
        let data_ptr = self.fw.fresh_reg("dh.ptr");
        let len_reg = self.fw.fresh_reg("dh.len");
        match summary.collection {
            DenseCollectionKind::Bytes => {
                self.rt.require_bytes(self.mw);
                self.fw.emit(&format!(
                    "{data_ptr} = call ptr @flick_bytes_data(ptr {handle})"
                ));
                self.fw.emit(&format!(
                    "{len_reg} = call i32 @flick_bytes_len(ptr {handle})"
                ));
            }
            DenseCollectionKind::List | DenseCollectionKind::LocalArray => {
                self.rt.require_array(self.mw);
                self.fw.emit(&format!(
                    "{data_ptr} = call ptr @flick_array_data(ptr {handle})"
                ));
                self.fw.emit(&format!(
                    "{len_reg} = call i32 @flick_array_len(ptr {handle})"
                ));
            }
            DenseCollectionKind::OwnedArray => {
                self.rt.require_array(self.mw);
                self.fw.emit(&format!(
                    "{data_ptr} = call ptr @flick_owned_data_ptr(ptr {handle})"
                ));
                self.fw.emit(&format!(
                    "{len_reg} = call i32 @flick_owned_len(ptr {handle})"
                ));
            }
        }
        let elem_ty = llvm_type_of_dense_elem(summary.elem_kind);
        HoistedBuffer {
            data_ptr,
            len_reg,
            elem_ty,
            elem_size: summary.elem_kind.byte_size(),
            align: summary
                .alignment
                .bytes()
                .max(summary.elem_kind.natural_align()),
            alias_meta,
        }
    }

    pub(super) fn resolve_dense_bound(
        &self,
        len_expr: &DenseBoundExpr,
        hoisted: &BTreeMap<String, HoistedBuffer>,
    ) -> Option<String> {
        match len_expr {
            DenseBoundExpr::BufferLen { buffer, .. } => {
                hoisted.get(buffer).map(|h| h.len_reg.clone())
            }
            DenseBoundExpr::LocalVar { name, .. } => self
                .locals
                .get(name)
                .filter(|v| v.ty == LlvmType::I32)
                .map(|v| v.repr.clone()),
            DenseBoundExpr::Const(k) => Some(k.to_string()),
        }
    }

    pub(super) fn emit_dense_entry_guard(
        &mut self,
        proof: &DenseLoopProof,
        hoisted: &BTreeMap<String, HoistedBuffer>,
        i_init: &str,
        bound_reg: &str,
    ) -> String {
        let mut cur_ok = String::from("true");
        let mut and_check = |fw: &mut super::ir_writer::FuncWriter, cond: String| {
            if cur_ok == "true" {
                cur_ok = cond;
            } else {
                let next = fw.fresh_reg("dg.and");
                fw.emit(&format!("{next} = and i1 {cur_ok}, {cond}"));
                cur_ok = next;
            }
        };

        if !proof.bounds_proven {
            let ge0 = self.fw.fresh_reg("dg.ge0");
            self.fw.emit(&format!("{ge0} = icmp sge i32 {i_init}, 0"));
            and_check(&mut self.fw, ge0);
            for b in &proof.buffers {
                let hb = &hoisted[&b.var_name];
                let ok_b = self.fw.fresh_reg("dg.ble");
                self.fw.emit(&format!(
                    "{ok_b} = icmp sle i32 {bound_reg}, {}",
                    hb.len_reg
                ));
                and_check(&mut self.fw, ok_b);
            }
        }

        if proof.non_aliasing == AliasingProof::RequiresRuntimeGuard {
            let sz = self.rt.profile.usize_ir();
            let lo_idx = if sz == "i64" {
                let r = self.fw.fresh_reg("dg.lo64");
                self.fw.emit(&format!("{r} = zext i32 {i_init} to i64"));
                r
            } else {
                i_init.to_owned()
            };
            let hi_idx = if sz == "i64" {
                let r = self.fw.fresh_reg("dg.hi64");
                self.fw.emit(&format!("{r} = zext i32 {bound_reg} to i64"));
                r
            } else {
                bound_reg.to_owned()
            };

            let mut ranges: BTreeMap<&str, (String, String)> = BTreeMap::new();
            for b in &proof.buffers {
                let hb = &hoisted[&b.var_name];
                let base_i = self.fw.fresh_reg("dg.base");
                let lo_b = self.fw.fresh_reg("dg.lob");
                let hi_b = self.fw.fresh_reg("dg.hib");
                let start_addr = self.fw.fresh_reg("dg.st");
                let end_addr = self.fw.fresh_reg("dg.en");
                self.fw
                    .emit(&format!("{base_i} = ptrtoint ptr {} to {sz}", hb.data_ptr));
                self.fw
                    .emit(&format!("{lo_b} = mul nuw {sz} {lo_idx}, {}", hb.elem_size));
                self.fw
                    .emit(&format!("{hi_b} = mul nuw {sz} {hi_idx}, {}", hb.elem_size));
                self.fw
                    .emit(&format!("{start_addr} = add {sz} {base_i}, {lo_b}"));
                self.fw
                    .emit(&format!("{end_addr} = add {sz} {base_i}, {hi_b}"));
                ranges.insert(b.var_name.as_str(), (start_addr, end_addr));
            }

            for w in proof.buffers.iter().filter(|b| b.has_write) {
                let (w_lo, w_hi) = &ranges[w.var_name.as_str()];
                for o in &proof.buffers {
                    if o.var_name == w.var_name {
                        continue;
                    }
                    let (o_lo, o_hi) = &ranges[o.var_name.as_str()];
                    let c1 = self.fw.fresh_reg("dg.d1");
                    let c2 = self.fw.fresh_reg("dg.d2");
                    let disj = self.fw.fresh_reg("dg.disj");
                    self.fw
                        .emit(&format!("{c1} = icmp ule {sz} {w_hi}, {o_lo}"));
                    self.fw
                        .emit(&format!("{c2} = icmp ule {sz} {o_hi}, {w_lo}"));
                    self.fw.emit(&format!("{disj} = or i1 {c1}, {c2}"));
                    and_check(&mut self.fw, disj);
                }
            }
        }
        cur_ok
    }
}
