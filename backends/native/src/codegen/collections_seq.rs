//! Lazy `Generate { strict: false }` and `Each` over `FLICK_TAG_SEQ`.

use std::collections::{BTreeMap, BTreeSet};

use flick_backend_support::specialize::{SpecExpr, SpecPat};
use flick_ir::{Span, TypeRef};

use super::CodegenError;
use super::collections::GenAccumulator;
use super::expr::{FnLower, TailContext};
use super::expr_util::collect_free_locals;
use super::ir_writer::FuncWriter;
use super::kernel_par_tramp::unpack_from_i64;
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::pattern::collect_pat_binders;
use super::types::LlvmType;

impl FnLower<'_> {
    /// Lowers a lazy `SpecExprKind::Generate { strict: false, limit, body }` into
    /// a multi-shot `flick_seq_generate` node capturing free outer locals.
    #[expect(
        clippy::too_many_lines,
        reason = "lifts lazy generator body into Perceus RC capture closure and flick_seq_generate node"
    )]
    pub(super) fn lower_lazy_generate(
        &mut self,
        body: &SpecExpr,
        limit: Option<&SpecExpr>,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<LlvmVal, CodegenError> {
        self.require_seq_decls();
        let elem_ty = self.seq_item_llvm_ty(whole.ty.as_ref());
        let elem_is_ptr = Self::seq_elem_tag(elem_ty);

        let mut free = BTreeSet::new();
        collect_free_locals(body, &BTreeSet::new(), &self.locals, &mut free);
        let cap_names: Vec<String> = free
            .into_iter()
            .filter(|n| self.locals.contains_key(n))
            .collect();

        let lim_val = if let Some(lim_expr) = limit {
            let mut lim_live = live_after.clone();
            for n in &cap_names {
                lim_live.insert(n.clone());
            }
            let raw = self.lower_expr_live(lim_expr, &lim_live)?;
            let i32_v = self.coerce(raw, LlvmType::I32);
            let neg = self.fw.fresh_reg("lg.neg");
            let cl = self.fw.fresh_reg("lg.lim");
            self.fw
                .emit(&format!("{neg} = icmp slt i32 {}, 0", i32_v.repr));
            self.fw.emit(&format!(
                "{cl} = select i1 {neg}, i32 0, i32 {}",
                i32_v.repr
            ));
            cl
        } else {
            "-1".to_owned()
        };

        let mut captures = Vec::with_capacity(cap_names.len());
        for (idx, name) in cap_names.iter().enumerate() {
            let mut cap_live = live_after.clone();
            for later in &cap_names[idx + 1..] {
                cap_live.insert(later.clone());
            }
            let v = self.use_local_owned(name, &cap_live, whole.span)?;
            captures.push((name.clone(), v));
        }

        let fn_name = self.fresh_tramp_name("seqgen", "<seq:gen>");
        let mut env_types = Vec::with_capacity(1 + captures.len());
        env_types.push(LlvmType::Ptr);
        for (_, v) in &captures {
            env_types.push(v.ty);
        }
        let mut body_used = BTreeSet::new();
        collect_used_locals(body, &BTreeMap::new(), &mut body_used);

        {
            let mut sub = FnLower::new(
                self.program,
                self.specialized,
                self.sigs,
                self.tail_plan,
                self.registry,
                self.cps_plan,
                self.catalog,
                self.mw,
                self.rt,
                TailContext::None,
            );
            sub.fn_ret_ty = LlvmType::I32;
            sub.wasm_fail_plan = self.wasm_fail_plan;
            sub.fw.start_block("entry");
            let env_ptr = LlvmVal::new(LlvmType::Ptr, "%cl.env");
            for (idx, (cap_name, _)) in captures.iter().enumerate() {
                let loaded = sub.rt.emit_load_aggregate_field(
                    &mut sub.fw,
                    sub.catalog,
                    &env_ptr,
                    &env_types,
                    idx + 1,
                );
                if sub.catalog.is_managed(loaded.ty) {
                    if body_used.contains(cap_name) {
                        emit_retain_val(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &loaded);
                        sub.bind_param(cap_name.clone(), loaded);
                    }
                } else {
                    sub.locals.insert(cap_name.clone(), loaded);
                }
            }
            let stop_slot = sub.fw.fresh_reg("lg.stop");
            sub.fw.emit_alloca(&stop_slot, "i1");
            sub.fw.emit(&format!("store i1 false, ptr {stop_slot}"));
            sub.gen_stack.push(GenAccumulator::Lazy {
                emit_fn: "%emit_fn".into(),
                emit_ctx: "%emit_ctx".into(),
                stop_slot,
                elem_ty,
            });
            let res = sub.lower_expr_live(body, &BTreeSet::new())?;
            if !sub.fw.terminated {
                emit_release_val(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &res);
                sub.release_all_owned_and_vars();
                sub.fw.emit_term("ret void");
            }
            sub.mw.push_function(&format!(
                "define internal void @{fn_name}(ptr %cl.env, ptr %emit_fn, ptr %emit_ctx) {{\n{}}}",
                sub.fw
            ));
        }

        let entry_fn = LlvmVal::new(LlvmType::Ptr, format!("@{fn_name}"));
        let cap_vals: Vec<LlvmVal> = captures.into_iter().map(|(_, v)| v).collect();
        let env = self.rt.emit_closure_heap_aggregate(
            self.mw,
            &mut self.fw,
            self.catalog,
            &entry_fn,
            &cap_vals,
        );
        let out = self.fw.fresh_reg("sq.gen");
        self.fw.emit(&format!(
            "{out} = call ptr @flick_seq_generate(ptr @{fn_name}, ptr {}, i32 {elem_is_ptr}, i32 {lim_val})",
            env.repr
        ));
        Ok(LlvmVal::new(LlvmType::Ptr, out))
    }

    /// Lowers `SpecExprKind::Each` when `src_val` has `FLICK_TAG_SEQ` via a
    /// stack-allocated callback environment passed to `@flick_seq_each`.
    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "marshals outer locals, var pointers, and active GenAccumulator into stack env for flick_seq_each"
    )]
    pub(super) fn lower_each_over_seq(
        &mut self,
        src_val: &LlvmVal,
        rel_src: bool,
        stop: Option<&SpecExpr>,
        pat: &SpecPat,
        body: &SpecExpr,
        elem_ref: Option<&TypeRef>,
        elem_ty: LlvmType,
        span: Span,
    ) -> Result<(), CodegenError> {
        self.require_seq_decls();
        let mut bound = BTreeSet::new();
        let mut pat_names = Vec::new();
        collect_pat_binders(pat, &mut pat_names);
        for n in pat_names {
            bound.insert(n.to_owned());
        }
        let mut free_locals = BTreeSet::new();
        let mut dc_vars = BTreeSet::new();
        if let Some(st) = stop {
            collect_free_locals(st, &bound, &self.locals, &mut free_locals);
            super::dyn_handle::add_direct_closure_caps(self, st, &mut free_locals, &mut dc_vars);
        }
        collect_free_locals(body, &bound, &self.locals, &mut free_locals);
        super::dyn_handle::add_direct_closure_caps(self, body, &mut free_locals, &mut dc_vars);
        for b in &bound {
            free_locals.remove(b);
        }
        let cap_locals: Vec<(String, LlvmVal)> = free_locals
            .into_iter()
            .filter_map(|n| self.locals.get(&n).cloned().map(|v| (n, v)))
            .collect();
        let cap_vars: Vec<(String, String, LlvmType)> = self
            .vars
            .iter()
            .map(|(n, (slot, ty))| (n.clone(), slot.clone(), *ty))
            .collect();
        let gen_top = self.gen_stack.last().cloned();
        let catch_target = self.iterable_loop_catch.last().cloned();

        let mut field_tys: Vec<String> = Vec::new();
        let mut field_vals: Vec<(String, String)> = Vec::new();
        for (_, v) in &cap_locals {
            let ty_s = v.ty.ir_name().into_owned();
            field_tys.push(ty_s.clone());
            field_vals.push((ty_s, v.repr.clone()));
        }
        for (_, slot, _) in &cap_vars {
            field_tys.push("ptr".into());
            field_vals.push(("ptr".into(), slot.clone()));
        }
        let catch_field_idx = catch_target.as_ref().map(|(_, res_slot, _)| {
            let idx = field_tys.len();
            field_tys.push("ptr".into());
            field_vals.push(("ptr".into(), res_slot.clone()));
            idx
        });
        let gen_field_start = field_tys.len();
        if let Some(acc) = &gen_top {
            match acc {
                GenAccumulator::Strict {
                    arr_slot,
                    rem_slot,
                    stop_slot,
                    ..
                } => {
                    field_tys.push("ptr".into());
                    field_vals.push(("ptr".into(), arr_slot.clone()));
                    if let Some(rs) = rem_slot {
                        field_tys.push("ptr".into());
                        field_vals.push(("ptr".into(), rs.clone()));
                    }
                    if let Some(ss) = stop_slot {
                        field_tys.push("ptr".into());
                        field_vals.push(("ptr".into(), ss.clone()));
                    }
                }
                GenAccumulator::Lazy {
                    emit_fn,
                    emit_ctx,
                    stop_slot,
                    ..
                } => {
                    field_tys.push("ptr".into());
                    field_vals.push(("ptr".into(), emit_fn.clone()));
                    field_tys.push("ptr".into());
                    field_vals.push(("ptr".into(), emit_ctx.clone()));
                    field_tys.push("ptr".into());
                    field_vals.push(("ptr".into(), stop_slot.clone()));
                }
            }
        }
        let env_ty = if field_tys.is_empty() {
            "{ i8 }".to_owned()
        } else {
            format!("{{ {} }}", field_tys.join(", "))
        };
        let env_slot = self.fw.fresh_reg("se.env");
        self.fw.emit_alloca(&env_slot, &env_ty);
        for (i, (ty_s, val_s)) in field_vals.iter().enumerate() {
            let gep = self.fw.fresh_reg("se.ep");
            self.fw.emit(&format!(
                "{gep} = getelementptr inbounds {env_ty}, ptr {env_slot}, i32 0, i32 {i}"
            ));
            self.fw.emit(&format!("store {ty_s} {val_s}, ptr {gep}"));
        }

        let cb_name = self.fresh_tramp_name("each_seq", "<seq:each>");
        let mut body_used = BTreeSet::new();
        if let Some(st) = stop {
            collect_used_locals(st, &self.direct_closures, &mut body_used);
        }
        collect_used_locals(body, &self.direct_closures, &mut body_used);
        let parent_boxed = self.boxed_vars.clone();
        let parent_direct = self.direct_closures.clone();
        let parent_prefix = self.loop_scope_prefix.clone();

        {
            let mut sub = FnLower::new(
                self.program,
                self.specialized,
                self.sigs,
                self.tail_plan,
                self.registry,
                self.cps_plan,
                self.catalog,
                self.mw,
                self.rt,
                TailContext::None,
            );
            sub.fn_ret_ty = LlvmType::I32;
            sub.wasm_fail_plan = self.wasm_fail_plan;
            sub.boxed_vars = parent_boxed;
            sub.direct_closures = parent_direct;
            sub.loop_scope_prefix = parent_prefix;
            sub.fw.start_block("entry");

            for (i, (cname, cval)) in cap_locals.iter().enumerate() {
                let gep = sub.fw.fresh_reg("ec.p");
                let ld = sub.fw.fresh_reg("ec.v");
                sub.fw.emit(&format!(
                    "{gep} = getelementptr inbounds {env_ty}, ptr %env, i32 0, i32 {i}"
                ));
                sub.fw
                    .emit(&format!("{ld} = load {}, ptr {gep}", cval.ty.ir_name()));
                let lv = LlvmVal::new(cval.ty, ld);
                sub.locals.insert(cname.clone(), lv);
                sub.borrowed_locals.insert(cname.clone());
            }
            for (j, (vname, _, vty)) in cap_vars.iter().enumerate() {
                let idx = cap_locals.len() + j;
                let gep = sub.fw.fresh_reg("ev.p");
                let ld = sub.fw.fresh_reg("ev.v");
                sub.fw.emit(&format!(
                    "{gep} = getelementptr inbounds {env_ty}, ptr %env, i32 0, i32 {idx}"
                ));
                sub.fw.emit(&format!("{ld} = load ptr, ptr {gep}"));
                sub.vars.insert(vname.clone(), (ld, *vty));
            }
            let mut active_stop_slot: Option<String> = None;
            if let Some(acc) = &gen_top {
                let mut fidx = gen_field_start;
                let mut load_ptr_field = |fw: &mut FuncWriter| {
                    let gep = fw.fresh_reg("eg.p");
                    let ld = fw.fresh_reg("eg.v");
                    fw.emit(&format!(
                        "{gep} = getelementptr inbounds {env_ty}, ptr %env, i32 0, i32 {fidx}"
                    ));
                    fw.emit(&format!("{ld} = load ptr, ptr {gep}"));
                    fidx += 1;
                    ld
                };
                match acc {
                    GenAccumulator::Strict {
                        elem_ty: ge_ty,
                        elem_kind: ge_kd,
                        rem_slot,
                        stop_slot,
                        ..
                    } => {
                        let a_s = load_ptr_field(&mut sub.fw);
                        let r_s = rem_slot.as_ref().map(|_| load_ptr_field(&mut sub.fw));
                        let s_s = stop_slot.as_ref().map(|_| load_ptr_field(&mut sub.fw));
                        active_stop_slot.clone_from(&s_s);
                        sub.gen_stack.push(GenAccumulator::Strict {
                            arr_slot: a_s,
                            elem_ty: *ge_ty,
                            elem_kind: *ge_kd,
                            rem_slot: r_s,
                            stop_slot: s_s,
                        });
                    }
                    GenAccumulator::Lazy { elem_ty: ge_ty, .. } => {
                        let ef = load_ptr_field(&mut sub.fw);
                        let ec = load_ptr_field(&mut sub.fw);
                        let ss = load_ptr_field(&mut sub.fw);
                        active_stop_slot = Some(ss.clone());
                        sub.gen_stack.push(GenAccumulator::Lazy {
                            emit_fn: ef,
                            emit_ctx: ec,
                            stop_slot: ss,
                            elem_ty: *ge_ty,
                        });
                    }
                }
            }

            let elem_val = unpack_from_i64(
                sub.catalog,
                sub.mw,
                sub.rt,
                &mut sub.fw,
                "%elem",
                elem_ty,
                false,
            );
            if let Some(ss) = &active_stop_slot {
                let st_b = sub.fw.fresh_reg("ec.stb");
                let l_go = sub.fw.fresh_label("ec.go");
                let l_ab = sub.fw.fresh_label("ec.ab");
                sub.fw.emit(&format!("{st_b} = load i1, ptr {ss}"));
                sub.fw
                    .emit_term(&format!("br i1 {st_b}, label %{l_ab}, label %{l_go}"));
                sub.fw.start_block(&l_ab);
                emit_release_val(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &elem_val);
                sub.fw.emit_term("ret i32 0");
                sub.fw.start_block(&l_go);
            }
            if let Some(stop_expr) = stop {
                let sv = sub.lower_expr_live(stop_expr, &body_used)?;
                let sb = sub.coerce(sv, LlvmType::I1);
                let l_go = sub.fw.fresh_label("ec.sgo");
                let l_ab = sub.fw.fresh_label("ec.sab");
                sub.fw
                    .emit_term(&format!("br i1 {}, label %{l_ab}, label %{l_go}", sb.repr));
                sub.fw.start_block(&l_ab);
                emit_release_val(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &elem_val);
                sub.fw.emit_term("ret i32 0");
                sub.fw.start_block(&l_go);
            }
            let loop_exit_lbls = if let (Some((loop_id, _, res_ty)), Some(cidx)) =
                (&catch_target, catch_field_idx)
            {
                let gep = sub.fw.fresh_reg("ec.rp");
                let rslot = sub.fw.fresh_reg("ec.rs");
                sub.fw.emit(&format!(
                    "{gep} = getelementptr inbounds {env_ty}, ptr %env, i32 0, i32 {cidx}"
                ));
                sub.fw.emit(&format!("{rslot} = load ptr, ptr {gep}"));
                let l_cont = sub.fw.fresh_label("ec.cont");
                let l_brk = sub.fw.fresh_label("ec.brk");
                sub.loops.insert(
                    loop_id.clone(),
                    super::expr::LoopTarget {
                        cond_lbl: l_cont.clone(),
                        exit_lbl: l_brk.clone(),
                        res_slot: rslot,
                        res_ty: *res_ty,
                        var_scope_depth: 0,
                        arena_depth: 0,
                        local_region_depth: 0,
                        loop_arena_reg: None,
                    },
                );
                sub.loop_stack.push((loop_id.clone(), true));
                Some((l_cont, l_brk))
            } else {
                None
            };
            sub.bind_each_pat_or_skip(pat, elem_val, elem_ref, &body_used, span, |this| {
                this.fw.emit_term("ret i32 1");
            })?;
            let res = sub.lower_expr_live(body, &BTreeSet::new())?;
            if !sub.fw.terminated {
                emit_release_val(sub.catalog, sub.mw, sub.rt, &mut sub.fw, &res);
                sub.release_all_owned_and_vars();
                if let Some(ss) = &active_stop_slot {
                    let st2 = sub.fw.fresh_reg("ec.st2");
                    let cont = sub.fw.fresh_reg("ec.cnt");
                    sub.fw.emit(&format!("{st2} = load i1, ptr {ss}"));
                    sub.fw
                        .emit(&format!("{cont} = select i1 {st2}, i32 0, i32 1"));
                    sub.fw.emit_term(&format!("ret i32 {cont}"));
                } else {
                    sub.fw.emit_term("ret i32 1");
                }
            }
            if let Some((l_cont, l_brk)) = loop_exit_lbls {
                sub.fw.start_block(&l_cont);
                sub.fw.emit_term("ret i32 1");
                sub.fw.start_block(&l_brk);
                sub.fw.emit_term("ret i32 0");
            }
            sub.mw.push_function(&format!(
                "define internal i32 @{cb_name}(ptr %env, i64 %elem) {{\n{}}}",
                sub.fw
            ));
        }

        if !rel_src {
            emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, src_val);
        }
        let in_wp = Self::seq_want_ptr(elem_ty);
        self.fw.emit(&format!(
            "call void @flick_seq_each(ptr {}, ptr @{cb_name}, ptr {env_slot}, i32 {in_wp})",
            src_val.repr
        ));
        Ok(())
    }
}
