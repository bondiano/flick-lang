//! Zero-allocation fused `Stream.range` / `Stream.from_queue` pipeline loops
//! for `flick/native`.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind, ValueRep};
use flick_ir::TypeRef;

use super::CodegenError;
use super::closure::lower_direct_lambda_borrowed;
use super::escape::DirectClosure;
use super::expr::FnLower;
use super::expr_foreign_call::unwrap_kernel_arg;
use super::kernel_list::strip_wrappers;
use super::kernel_stream_fuse_queue::{collect_fold2_caps, collect_stage_caps, flatten_spec_app};
use super::numeric::LlvmVal;
use super::ownership::{collect_used_locals, emit_release_val, emit_retain_val};
use super::types::LlvmType;

pub(super) enum StageTarget {
    DirectLambda(DirectClosure),
    DirectFn {
        llvm_name: String,
        p0: LlvmType,
        ret: LlvmType,
    },
}

pub(super) enum FoldTarget2 {
    DirectLambda(DirectClosure),
    DirectFn {
        llvm_name: String,
        p0: LlvmType,
        p1: LlvmType,
        ret: LlvmType,
    },
}

pub(super) enum StreamStage {
    Map(StageTarget),
    Filter(StageTarget),
}

enum StreamSource<'a> {
    Range(&'a SpecExpr, &'a SpecExpr),
    Queue(&'a SpecExpr),
}

impl FnLower<'_> {
    /// Fuses `Stream.range lo hi |> (map | map_effect | filter)* |> run_fold init f`
    /// and `Stream.from_queue q |> (map | map_effect | filter)* |> run_fold init f`
    /// into a tight zero-closure LLVM loop.
    #[expect(
        clippy::too_many_lines,
        reason = "emits fused LLVM loop for Stream.range and Stream.from_queue pipelines"
    )]
    pub(super) fn try_lower_fused_stream_fold(
        &mut self,
        init_expr: &SpecExpr,
        fold_expr: &SpecExpr,
        stream_expr: &SpecExpr,
        stream_first: bool,
        whole: &SpecExpr,
        live_after: &BTreeSet<String>,
    ) -> Result<Option<LlvmVal>, CodegenError> {
        let Some((source, stage_exprs)) = self.extract_stream_pipeline(stream_expr) else {
            return Ok(None);
        };
        if matches!(source, StreamSource::Queue(_)) && !self.rt.profile.supports_posix_host {
            return Ok(None);
        }
        let Some(fold_target) = self.lower_fold_target2(fold_expr, whole.ty.as_ref())? else {
            return Ok(None);
        };
        let mut stages = Vec::with_capacity(stage_exprs.len());
        for (is_filter, cb_expr) in stage_exprs {
            let Some(st) = self.lower_stage_target1(cb_expr)? else {
                return Ok(None);
            };
            stages.push(if is_filter {
                StreamStage::Filter(st)
            } else {
                StreamStage::Map(st)
            });
        }

        let acc_ty = whole.ty.as_ref().map_or_else(
            || match &fold_target {
                FoldTarget2::DirectLambda(dc) => dc.ret_ty,
                FoldTarget2::DirectFn { ret, .. } => *ret,
            },
            |t| self.catalog.resolve_type(self.program, t),
        );

        let mut cap_live = live_after.clone();
        collect_fold2_caps(&fold_target, &mut cap_live);
        for st in &stages {
            collect_stage_caps(st, &mut cap_live);
        }

        let acc_slot = self.fw.fresh_reg("sf.acc");
        self.fw.emit_alloca(&acc_slot, &acc_ty.ir_name());

        match source {
            StreamSource::Range(lo_expr, hi_expr) => {
                let (lo_v, hi_v, init_raw) = if stream_first {
                    let mut hi_live = cap_live.clone();
                    collect_used_locals(init_expr, &self.direct_closures, &mut hi_live);
                    let mut lo_live = hi_live.clone();
                    collect_used_locals(hi_expr, &self.direct_closures, &mut lo_live);
                    let lo_v = self.lower_expr_live(lo_expr, &lo_live)?;
                    let hi_v = self.lower_expr_live(hi_expr, &hi_live)?;
                    let init_raw = self.lower_expr_live(init_expr, &cap_live)?;
                    (lo_v, hi_v, init_raw)
                } else {
                    let mut init_live = cap_live.clone();
                    collect_used_locals(lo_expr, &self.direct_closures, &mut init_live);
                    collect_used_locals(hi_expr, &self.direct_closures, &mut init_live);
                    let init_raw = self.lower_expr_live(init_expr, &init_live)?;
                    let mut lo_live = cap_live.clone();
                    collect_used_locals(hi_expr, &self.direct_closures, &mut lo_live);
                    let lo_v = self.lower_expr_live(lo_expr, &lo_live)?;
                    let hi_v = self.lower_expr_live(hi_expr, &cap_live)?;
                    (lo_v, hi_v, init_raw)
                };
                let init_val = self.coerce(init_raw, acc_ty);
                self.fw.emit(&format!(
                    "store {} {}, ptr {acc_slot}",
                    acc_ty.ir_name(),
                    init_val.repr
                ));
                let lo_i = self.coerce(lo_v, LlvmType::I32);
                let hi_i = self.coerce(hi_v, LlvmType::I32);

                let lo64 = self.fw.fresh_reg("sf.lo");
                let hi64 = self.fw.fresh_reg("sf.hi");
                self.fw
                    .emit(&format!("{lo64} = sext i32 {} to i64", lo_i.repr));
                self.fw
                    .emit(&format!("{hi64} = sext i32 {} to i64", hi_i.repr));

                let idx_slot = self.fw.fresh_reg("sf.i");
                self.fw.emit_alloca(&idx_slot, "i64");
                self.fw.emit(&format!("store i64 {lo64}, ptr {idx_slot}"));

                let l_hdr = self.fw.fresh_label("sf.hdr");
                let l_body = self.fw.fresh_label("sf.body");
                let l_step = self.fw.fresh_label("sf.step");
                let l_end = self.fw.fresh_label("sf.end");
                self.fw.emit_term(&format!("br label %{l_hdr}"));

                self.fw.start_block(&l_hdr);
                let cur = self.fw.fresh_reg("sf.cur");
                let cond = self.fw.fresh_reg("sf.cond");
                self.fw.emit(&format!("{cur} = load i64, ptr {idx_slot}"));
                self.fw
                    .emit(&format!("{cond} = icmp sle i64 {cur}, {hi64}"));
                self.fw
                    .emit_term(&format!("br i1 {cond}, label %{l_body}, label %{l_end}"));

                self.fw.start_block(&l_body);
                let elem32 = self.fw.fresh_reg("sf.e");
                self.fw.emit(&format!("{elem32} = trunc i64 {cur} to i32"));
                let elem_val = LlvmVal::new(LlvmType::I32, elem32);
                self.emit_fused_stream_step(
                    elem_val,
                    &stages,
                    &fold_target,
                    &acc_slot,
                    acc_ty,
                    &l_step,
                );

                self.fw.start_block(&l_step);
                let nxt = self.fw.fresh_reg("sf.nxt");
                self.fw.emit(&format!("{nxt} = add i64 {cur}, 1"));
                self.fw.emit(&format!("store i64 {nxt}, ptr {idx_slot}"));
                self.fw.emit_term(&format!("br label %{l_hdr}"));

                self.fw.start_block(&l_end);
            }
            StreamSource::Queue(q_expr) => {
                let (q_val, rel_q, init_raw) = if stream_first {
                    let mut q_live = cap_live.clone();
                    collect_used_locals(init_expr, &self.direct_closures, &mut q_live);
                    let (q_val, rel_q) = self.borrow_expr(q_expr, &q_live)?;
                    let init_raw = self.lower_expr_live(init_expr, &cap_live)?;
                    (q_val, rel_q, init_raw)
                } else {
                    let mut init_live = cap_live.clone();
                    collect_used_locals(q_expr, &self.direct_closures, &mut init_live);
                    let init_raw = self.lower_expr_live(init_expr, &init_live)?;
                    let (q_val, rel_q) = self.borrow_expr(q_expr, &cap_live)?;
                    (q_val, rel_q, init_raw)
                };
                let init_val = self.coerce(init_raw, acc_ty);
                self.fw.emit(&format!(
                    "store {} {}, ptr {acc_slot}",
                    acc_ty.ir_name(),
                    init_val.repr
                ));
                self.emit_fused_queue_loop(
                    q_expr,
                    &q_val,
                    rel_q,
                    &stages,
                    &fold_target,
                    &acc_slot,
                    acc_ty,
                );
            }
        }

        let res = self.fw.fresh_reg("sf.res");
        self.fw.emit(&format!(
            "{res} = load {}, ptr {acc_slot}",
            acc_ty.ir_name()
        ));
        Ok(Some(LlvmVal::new(acc_ty, res)))
    }

    pub(super) fn emit_fused_stream_step(
        &mut self,
        mut val: LlvmVal,
        stages: &[StreamStage],
        fold_target: &FoldTarget2,
        acc_slot: &str,
        acc_ty: LlvmType,
        l_step: &str,
    ) {
        for stage in stages {
            match stage {
                StreamStage::Map(target) => {
                    val = self.emit_call_stage1(target, &val);
                }
                StreamStage::Filter(target) => {
                    if self.catalog.is_managed(val.ty) {
                        emit_retain_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                    }
                    let pred = self.emit_call_stage1(target, &val);
                    let keep = self.coerce(pred, LlvmType::I1);
                    let l_keep = self.fw.fresh_label("sf.keep");
                    let l_drop = self.fw.fresh_label("sf.drop");
                    self.fw.emit_term(&format!(
                        "br i1 {}, label %{l_keep}, label %{l_drop}",
                        keep.repr
                    ));
                    self.fw.start_block(&l_drop);
                    if self.catalog.is_managed(val.ty) {
                        emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, &val);
                    }
                    self.fw.emit_term(&format!("br label %{l_step}"));
                    self.fw.start_block(&l_keep);
                }
            }
        }
        let cur_acc = self.fw.fresh_reg("sf.a");
        self.fw.emit(&format!(
            "{cur_acc} = load {}, ptr {acc_slot}",
            acc_ty.ir_name()
        ));
        let next_acc = self.emit_call_fold2(fold_target, &LlvmVal::new(acc_ty, cur_acc), &val);
        let coerced = self.coerce(next_acc, acc_ty);
        self.fw.emit(&format!(
            "store {} {}, ptr {acc_slot}",
            acc_ty.ir_name(),
            coerced.repr
        ));
        self.fw.emit_term(&format!("br label %{l_step}"));
    }

    fn extract_stream_pipeline<'a>(
        &self,
        expr: &'a SpecExpr,
    ) -> Option<(StreamSource<'a>, Vec<(bool, &'a SpecExpr)>)> {
        let mut stages = Vec::new();
        let mut cur = expr;
        loop {
            let (head, args) = flatten_spec_app(strip_wrappers(cur));
            match &head.kind {
                SpecExprKind::CallForeign { module, name, .. } => {
                    let (fmod, fname) = self.lookup_foreign_binding(module, name)?;
                    match (fmod.as_str(), fname.as_str()) {
                        ("flick:Stream", "range") if args.len() == 2 => {
                            stages.reverse();
                            return Some((StreamSource::Range(args[0], args[1]), stages));
                        }
                        ("flick:Stream", "fromQueue") if args.len() == 1 => {
                            stages.reverse();
                            return Some((StreamSource::Queue(args[0]), stages));
                        }
                        ("flick:Stream", "map" | "mapEffect") if args.len() == 2 => {
                            stages.push((false, args[0]));
                            cur = args[1];
                        }
                        ("flick:Stream", "filter" | "filterEffect") if args.len() == 2 => {
                            stages.push((true, args[0]));
                            cur = args[1];
                        }
                        _ => return None,
                    }
                }
                SpecExprKind::CallDirect { target, dicts }
                    if dicts.is_empty() && args.len() == 2 =>
                {
                    let def = self.specialized.definitions.get(target)?;
                    match (def.source.0.as_str(), def.source.1.as_str()) {
                        ("Stream.Transform", "map_effect") => {
                            stages.push((false, args[0]));
                            cur = args[1];
                        }
                        ("Stream.Transform", "filter_effect") => {
                            stages.push((true, args[0]));
                            cur = args[1];
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
    }

    fn lower_stage_target1(
        &mut self,
        expr: &SpecExpr,
    ) -> Result<Option<StageTarget>, CodegenError> {
        let stripped = strip_wrappers(unwrap_kernel_arg(expr));
        match &stripped.kind {
            SpecExprKind::Lambda { params, body } if params.len() == 1 => {
                let inner = match &body.kind {
                    SpecExprKind::Box { expr: b, .. } => b.as_ref(),
                    _ => body.as_ref(),
                };
                let dc = lower_direct_lambda_borrowed(self, params, inner, stripped)?;
                if dc.may_fail {
                    return Ok(None);
                }
                Ok(Some(StageTarget::DirectLambda(dc)))
            }
            SpecExprKind::CallDirect { target, dicts } if dicts.is_empty() => {
                let Some(sig) = self.sigs.get(target) else {
                    return Ok(None);
                };
                if sig.params.len() != 1 || self.fn_may_fail(target) {
                    return Ok(None);
                }
                Ok(Some(StageTarget::DirectFn {
                    llvm_name: sig.llvm_name.clone(),
                    p0: sig.params[0].1,
                    ret: sig.ret,
                }))
            }
            _ => Ok(None),
        }
    }

    fn lower_fold_target2(
        &mut self,
        expr: &SpecExpr,
        acc_ty_ref: Option<&TypeRef>,
    ) -> Result<Option<FoldTarget2>, CodegenError> {
        let stripped = strip_wrappers(unwrap_kernel_arg(expr));
        match &stripped.kind {
            SpecExprKind::Lambda { params, body } if params.len() == 2 => {
                let inner = unbox_lambda_body(body, acc_ty_ref);
                let dc = lower_direct_lambda_borrowed(self, params, &inner, stripped)?;
                if dc.may_fail {
                    return Ok(None);
                }
                Ok(Some(FoldTarget2::DirectLambda(dc)))
            }
            SpecExprKind::Lambda { params, body } if params.len() == 1 => {
                if let SpecExprKind::Lambda {
                    params: p2,
                    body: b2,
                } = &strip_wrappers(body).kind
                    && p2.len() == 1
                {
                    let inner = unbox_lambda_body(b2, acc_ty_ref);
                    let combined = vec![params[0].clone(), p2[0].clone()];
                    let dc = lower_direct_lambda_borrowed(self, &combined, &inner, stripped)?;
                    if dc.may_fail {
                        return Ok(None);
                    }
                    return Ok(Some(FoldTarget2::DirectLambda(dc)));
                }
                Ok(None)
            }
            SpecExprKind::CallDirect { target, dicts } if dicts.is_empty() => {
                let Some(sig) = self.sigs.get(target) else {
                    return Ok(None);
                };
                if sig.params.len() != 2 || self.fn_may_fail(target) {
                    return Ok(None);
                }
                Ok(Some(FoldTarget2::DirectFn {
                    llvm_name: sig.llvm_name.clone(),
                    p0: sig.params[0].1,
                    p1: sig.params[1].1,
                    ret: sig.ret,
                }))
            }
            _ => Ok(None),
        }
    }

    fn emit_call_stage1(&mut self, target: &StageTarget, arg: &LlvmVal) -> LlvmVal {
        let mut call_args = String::new();
        let (fn_name, p0, ret_ty) = match target {
            StageTarget::DirectLambda(dc) => {
                for (cname, cty) in &dc.captures {
                    let cv = &self.locals[cname];
                    let _ = write!(call_args, "{} {}, ", cty.ir_name(), cv.repr);
                }
                (dc.llvm_name.as_str(), dc.param_tys[0], dc.ret_ty)
            }
            StageTarget::DirectFn { llvm_name, p0, ret } => (llvm_name.as_str(), *p0, *ret),
        };
        let a0 = self.coerce(arg.clone(), p0);
        let _ = write!(call_args, "{} {}", p0.ir_name(), a0.repr);
        let out = self.fw.fresh_reg("sf.st");
        self.fw.emit(&format!(
            "{out} = call {} @{fn_name}({call_args})",
            ret_ty.ir_name()
        ));
        LlvmVal::new(ret_ty, out)
    }

    fn emit_call_fold2(&mut self, target: &FoldTarget2, acc: &LlvmVal, elem: &LlvmVal) -> LlvmVal {
        let mut call_args = String::new();
        let (fn_name, p0, p1, ret_ty) = match target {
            FoldTarget2::DirectLambda(dc) => {
                for (cname, cty) in &dc.captures {
                    let cv = &self.locals[cname];
                    let _ = write!(call_args, "{} {}, ", cty.ir_name(), cv.repr);
                }
                (
                    dc.llvm_name.as_str(),
                    dc.param_tys[0],
                    dc.param_tys[1],
                    dc.ret_ty,
                )
            }
            FoldTarget2::DirectFn {
                llvm_name,
                p0,
                p1,
                ret,
            } => (llvm_name.as_str(), *p0, *p1, *ret),
        };
        let a0 = self.coerce(acc.clone(), p0);
        let a1 = self.coerce(elem.clone(), p1);
        let _ = write!(
            call_args,
            "{} {}, {} {}",
            p0.ir_name(),
            a0.repr,
            p1.ir_name(),
            a1.repr
        );
        let out = self.fw.fresh_reg("sf.fd");
        self.fw.emit(&format!(
            "{out} = call {} @{fn_name}({call_args})",
            ret_ty.ir_name()
        ));
        LlvmVal::new(ret_ty, out)
    }
}

fn unbox_lambda_body(body: &SpecExpr, target_ty: Option<&TypeRef>) -> SpecExpr {
    let mut cur = body;
    loop {
        match &cur.kind {
            SpecExprKind::Box { expr: inner, .. } | SpecExprKind::Lift(inner, _) => cur = inner,
            SpecExprKind::Block(stmts, tail) if stmts.is_empty() => cur = tail,
            _ => break,
        }
    }
    let mut out = cur.clone();
    if matches!(out.rep, ValueRep::Boxed)
        && let Some(t) = out.ty.as_ref().or(target_ty)
    {
        out.rep = ValueRep::Unboxed(t.clone());
    }
    out
}
