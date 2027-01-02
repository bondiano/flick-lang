//! Batched `Stream.from_queue |> ... |> run_fold` fused LLVM loop emission.

use std::collections::BTreeSet;

use flick_backend_support::specialize::{SpecExpr, SpecExprKind};

use super::expr::FnLower;
use super::kernel_list::strip_wrappers;
use super::kernel_par_tramp::unpack_from_i64;
use super::kernel_stream_fuse::{FoldTarget2, StageTarget, StreamStage};
use super::numeric::LlvmVal;
use super::ownership::emit_release_val;
use super::types::LlvmType;

impl FnLower<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "fused queue loop receives pre-evaluated queue value and fold state"
    )]
    pub(super) fn emit_fused_queue_loop(
        &mut self,
        q_expr: &SpecExpr,
        q_val: &LlvmVal,
        rel_q: bool,
        stages: &[StreamStage],
        fold_target: &FoldTarget2,
        acc_slot: &str,
        acc_ty: LlvmType,
    ) {
        self.require_par_queue_decls();
        let elem_ty = self.resolve_stream_elem_ty(q_expr.ty.as_ref(), None, 0);

        let batch_buf = self.fw.fresh_reg("sq.buf");
        let ebits_slot = self.fw.fresh_reg("sq.eb");
        let eptr_slot = self.fw.fresh_reg("sq.ep");
        let bi_slot = self.fw.fresh_reg("sq.bi");
        self.fw.emit_alloca(&batch_buf, "[256 x i64]");
        self.fw.emit_alloca(&ebits_slot, "i64");
        self.fw.emit_alloca(&eptr_slot, "i32");
        self.fw.emit_alloca(&bi_slot, "i64");

        let l_outer = self.fw.fresh_label("sq.out");
        let l_err = self.fw.fresh_label("sq.err");
        let l_chk0 = self.fw.fresh_label("sq.chk");
        let l_inner = self.fw.fresh_label("sq.in");
        let l_body = self.fw.fresh_label("sq.body");
        let l_step = self.fw.fresh_label("sq.step");
        let l_end = self.fw.fresh_label("sq.end");
        self.fw.emit_term(&format!("br label %{l_outer}"));

        self.fw.start_block(&l_outer);
        let got = self.fw.fresh_reg("sq.got");
        self.fw.emit(&format!(
            "{got} = call i64 @flick_par_queue_take_batch(ptr {}, ptr {batch_buf}, i64 256, ptr {ebits_slot}, ptr {eptr_slot})",
            q_val.repr
        ));
        let is_err = self.fw.fresh_reg("sq.iserr");
        self.fw.emit(&format!("{is_err} = icmp eq i64 {got}, -1"));
        self.fw
            .emit_term(&format!("br i1 {is_err}, label %{l_err}, label %{l_chk0}"));

        self.fw.start_block(&l_err);
        let eb = self.fw.fresh_reg("sq.ebv");
        let ep = self.fw.fresh_reg("sq.epv");
        self.fw.emit(&format!("{eb} = load i64, ptr {ebits_slot}"));
        self.fw.emit(&format!("{ep} = load i32, ptr {eptr_slot}"));
        if rel_q {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, q_val);
        }
        if self.catalog.is_managed(acc_ty) {
            let cur_a = self.fw.fresh_reg("sq.dropa");
            self.fw.emit(&format!(
                "{cur_a} = load {}, ptr {acc_slot}",
                acc_ty.ir_name()
            ));
            emit_release_val(
                self.catalog,
                self.mw,
                self.rt,
                &mut self.fw,
                &LlvmVal::new(acc_ty, cur_a),
            );
        }
        self.fw
            .emit(&format!("call void @flick_err_throw(i64 {eb}, i32 {ep})"));
        self.fw.emit_term("unreachable");

        self.fw.start_block(&l_chk0);
        let is_eof = self.fw.fresh_reg("sq.eof");
        self.fw.emit(&format!("{is_eof} = icmp eq i64 {got}, 0"));
        self.fw.emit(&format!("store i64 0, ptr {bi_slot}"));
        self.fw
            .emit_term(&format!("br i1 {is_eof}, label %{l_end}, label %{l_inner}"));

        self.fw.start_block(&l_inner);
        let bi = self.fw.fresh_reg("sq.biv");
        let more = self.fw.fresh_reg("sq.more");
        self.fw.emit(&format!("{bi} = load i64, ptr {bi_slot}"));
        self.fw.emit(&format!("{more} = icmp ult i64 {bi}, {got}"));
        self.fw
            .emit_term(&format!("br i1 {more}, label %{l_body}, label %{l_outer}"));

        self.fw.start_block(&l_body);
        let ep_ptr = self.fw.fresh_reg("sq.ep");
        let raw_bits = self.fw.fresh_reg("sq.bits");
        self.fw.emit(&format!(
            "{ep_ptr} = getelementptr inbounds [256 x i64], ptr {batch_buf}, i64 0, i64 {bi}"
        ));
        self.fw
            .emit(&format!("{raw_bits} = load i64, ptr {ep_ptr}"));
        let elem_val = unpack_from_i64(
            self.catalog,
            self.mw,
            self.rt,
            &mut self.fw,
            &raw_bits,
            elem_ty,
            true,
        );
        self.emit_fused_stream_step(elem_val, stages, fold_target, acc_slot, acc_ty, &l_step);

        self.fw.start_block(&l_step);
        let next_bi = self.fw.fresh_reg("sq.nbi");
        self.fw.emit(&format!("{next_bi} = add i64 {bi}, 1"));
        self.fw.emit(&format!("store i64 {next_bi}, ptr {bi_slot}"));
        self.fw.emit_term(&format!("br label %{l_inner}"));

        self.fw.start_block(&l_end);
        if rel_q {
            emit_release_val(self.catalog, self.mw, self.rt, &mut self.fw, q_val);
        }
    }
}

pub(super) fn flatten_spec_app(expr: &SpecExpr) -> (&SpecExpr, Vec<&SpecExpr>) {
    let mut args = Vec::new();
    let mut cur = expr;
    loop {
        cur = strip_wrappers(cur);
        if let SpecExprKind::App { func, arg, .. } = &cur.kind {
            args.push(arg.as_ref());
            cur = func;
        } else {
            args.reverse();
            return (cur, args);
        }
    }
}

pub(super) fn collect_stage_caps(stage: &StreamStage, out: &mut BTreeSet<String>) {
    let target = match stage {
        StreamStage::Map(t) | StreamStage::Filter(t) => t,
    };
    if let StageTarget::DirectLambda(dc) = target {
        for (cname, _) in &dc.captures {
            out.insert(cname.clone());
        }
    }
}

pub(super) fn collect_fold2_caps(target: &FoldTarget2, out: &mut BTreeSet<String>) {
    if let FoldTarget2::DirectLambda(dc) = target {
        for (cname, _) in &dc.captures {
            out.insert(cname.clone());
        }
    }
}
