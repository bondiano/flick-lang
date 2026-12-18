//! Go code emission for fused static `Stream` pipelines (`#1779`).
//!
//! Each inlined stage lambda runs in its own Go lexical block via
//! `in_loop_scope`, isolating bound variable names across stages so reused
//! parameter names (`fun x -> ... |> fun x -> ...`) never collide.

use flick_pretty::{Document, docvec};

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, Typed};
use super::layout::{StmtItem, block, call, statement};
use super::stream_fuse::{StreamPipeline, StreamSink, StreamSource, StreamStage, StreamStageKind};
use super::stream_fuse_cb::EvaledValues;

struct LoopCtx<'a> {
    sink_var: &'a str,
    loop_lbl: Option<&'a str>,
    stop_var: Option<&'a str>,
}

impl<'a> Gen<'a> {
    pub(super) fn emit_stream_pipeline(&mut self, pipe: &StreamPipeline<'_>) -> Typed<'a> {
        let vals = self.eval_pipeline_args(pipe);
        let a = self.a;
        let fb = self
            .fiber
            .expect("fused stream sink executes with a fiber in scope");

        let sink_var = self.init_sink_var(&pipe.sink, vals.fold_init);
        let take_vars: Vec<&'a str> = pipe
            .stages
            .iter()
            .enumerate()
            .filter_map(|(i, st)| {
                matches!(st.kind, StreamStageKind::Take { .. })
                    .then_some(())
                    .and_then(|()| vals.stage_counts[i])
            })
            .collect();
        let has_take = !take_vars.is_empty();
        let ctx = LoopCtx {
            sink_var,
            loop_lbl: has_take.then(|| self.temp()),
            stop_var: has_take.then(|| self.temp()),
        };

        self.emit(call(a, "flickrt.Check", [a.text(fb)]));

        let loop_stmts = self.build_source_loop(pipe, &vals, &ctx);
        if has_take {
            let stop_v = ctx.stop_var.expect("stop var");
            let mut guarded: Vec<StmtItem<'a>> = Vec::with_capacity(2 + loop_stmts.len());
            guarded.push(statement(a, docvec![a, "var ", stop_v, " bool"]).into());
            guarded.push(StmtItem::Guard(stop_v));
            guarded.extend(loop_stmts);
            let mut cond = docvec![a, take_vars[0], " > 0"];
            for tv in &take_vars[1..] {
                cond = docvec![a, cond, " && ", *tv, " > 0"];
            }
            self.emit(docvec![a, "if ", cond, " ", block(a, guarded)]);
        } else {
            self.buf.extend(loop_stmts);
        }

        self.finish_sink_result(&pipe.sink, sink_var)
    }

    fn build_source_loop(
        &mut self,
        pipe: &StreamPipeline<'_>,
        vals: &EvaledValues<'a>,
        ctx: &LoopCtx<'a>,
    ) -> Vec<StmtItem<'a>> {
        match &pipe.source {
            StreamSource::Range { .. } => self.build_range_loop(pipe, vals, ctx),
            StreamSource::FromList {
                slice_elem,
                elem_ty,
                ..
            } => self.build_list_loop(pipe, vals, ctx, slice_elem.as_ref(), elem_ty.as_ref()),
            StreamSource::FromQueue { elem_ty, .. } => {
                self.build_queue_loop(pipe, vals, ctx, elem_ty.as_ref())
            }
        }
    }

    fn build_range_loop(
        &mut self,
        pipe: &StreamPipeline<'_>,
        vals: &EvaledValues<'a>,
        ctx: &LoopCtx<'a>,
    ) -> Vec<StmtItem<'a>> {
        let a = self.a;
        let fb = self.fiber.expect("fiber");
        let lo = vals.lo.expect("range lo");
        let hi = vals.hi.expect("range hi");
        let (t_i, t_end, t_el) = (self.temp(), self.temp(), self.temp());
        let mut inner: Vec<StmtItem<'a>> = vec![
            statement(a, docvec![a, "var ", t_el, " int32 = int32(", t_i, ")"]).into(),
            StmtItem::Guard(t_el),
        ];
        inner.extend(self.build_pipeline_body(
            pipe,
            vals,
            ctx,
            t_el,
            Some(GoType::Scalar(Native::Int)),
        ));
        let outer_body: Vec<StmtItem<'a>> = vec![
            statement(a, call(a, "flickrt.Check", [a.text(fb)])).into(),
            statement(a, docvec![a, t_end, " := int64(", hi, ")"]).into(),
            statement(
                a,
                docvec![
                    a,
                    "if ",
                    t_i,
                    "+4095 < ",
                    t_end,
                    " { ",
                    t_end,
                    " = ",
                    t_i,
                    " + 4095 }"
                ],
            )
            .into(),
            statement(
                a,
                docvec![
                    a,
                    "for ; ",
                    t_i,
                    " <= ",
                    t_end,
                    "; ",
                    t_i,
                    "++ ",
                    block(a, inner)
                ],
            )
            .into(),
        ];
        let for_doc = docvec![
            a,
            "for ",
            t_i,
            " := int64(",
            lo,
            "); ",
            t_i,
            " <= int64(",
            hi,
            "); ",
            block(a, outer_body)
        ];
        label_stmt(a, ctx.loop_lbl, for_doc)
    }

    fn build_list_loop(
        &mut self,
        pipe: &StreamPipeline<'_>,
        vals: &EvaledValues<'a>,
        ctx: &LoopCtx<'a>,
        slice_elem: Option<&GoType>,
        elem_ty: Option<&GoType>,
    ) -> Vec<StmtItem<'a>> {
        let a = self.a;
        let fb = self.fiber.expect("fiber");
        let xs = vals.list_src.expect("list src");
        let (t_slice, t_i, t_end, t_el) = (self.temp(), self.temp(), self.temp(), self.temp());
        let mut pre: Vec<StmtItem<'a>> = Vec::new();
        let (iter_var, init_el_stmt) = if let Some(el_gt) = slice_elem {
            self.register_go_type(el_gt);
            let go_ty = self.go_type_name(Some(el_gt));
            (
                xs,
                statement(
                    a,
                    docvec![a, "var ", t_el, " ", go_ty, " = ", xs, "[", t_i, "]"],
                ),
            )
        } else {
            pre.push(
                statement(
                    a,
                    docvec![
                        a,
                        "var ",
                        t_slice,
                        " []flickrt.Value = ",
                        call(a, "flickrt.List", [a.text(xs)])
                    ],
                )
                .into(),
            );
            let rhs = match elem_ty {
                Some(gt) => {
                    self.register_go_type(gt);
                    gt.unbox_doc(a, docvec![a, t_slice, "[", t_i, "]"])
                }
                None => docvec![a, t_slice, "[", t_i, "]"],
            };
            let go_ty = self.go_type_name(elem_ty);
            (
                t_slice,
                statement(a, docvec![a, "var ", t_el, " ", go_ty, " = ", rhs]),
            )
        };
        let mut inner: Vec<StmtItem<'a>> = vec![init_el_stmt.into(), StmtItem::Guard(t_el)];
        inner.extend(self.build_pipeline_body(pipe, vals, ctx, t_el, elem_ty.cloned()));
        let outer_body: Vec<StmtItem<'a>> = vec![
            statement(a, call(a, "flickrt.Check", [a.text(fb)])).into(),
            statement(a, docvec![a, t_end, " := len(", iter_var, ")"]).into(),
            statement(
                a,
                docvec![
                    a,
                    "if ",
                    t_i,
                    "+4096 < ",
                    t_end,
                    " { ",
                    t_end,
                    " = ",
                    t_i,
                    " + 4096 }"
                ],
            )
            .into(),
            statement(
                a,
                docvec![
                    a,
                    "for ; ",
                    t_i,
                    " < ",
                    t_end,
                    "; ",
                    t_i,
                    "++ ",
                    block(a, inner)
                ],
            )
            .into(),
        ];
        let for_doc = docvec![
            a,
            "for ",
            t_i,
            " := 0; ",
            t_i,
            " < len(",
            iter_var,
            "); ",
            block(a, outer_body)
        ];
        pre.extend(label_stmt(a, ctx.loop_lbl, for_doc));
        pre
    }

    fn build_queue_loop(
        &mut self,
        pipe: &StreamPipeline<'_>,
        vals: &EvaledValues<'a>,
        ctx: &LoopCtx<'a>,
        elem_ty: Option<&GoType>,
    ) -> Vec<StmtItem<'a>> {
        let a = self.a;
        let fb = self.fiber.expect("fiber");
        let q = vals.queue_src.expect("queue src");
        let (t_chunk, t_ok, t_raw, t_el) = (self.temp(), self.temp(), self.temp(), self.temp());
        let is_int = elem_ty == Some(&GoType::Scalar(Native::Int));
        let (take_fn, rhs) = if is_int {
            ("flickrt.QueueTakeAllChunkInt", a.text(t_raw))
        } else {
            let unboxed = match elem_ty {
                Some(gt) => {
                    self.register_go_type(gt);
                    gt.unbox_doc(a, a.text(t_raw))
                }
                None => a.text(t_raw),
            };
            ("flickrt.QueueTakeAllChunk", unboxed)
        };
        let go_ty = self.go_type_name(elem_ty);
        let mut inner: Vec<StmtItem<'a>> = vec![
            statement(a, docvec![a, "var ", t_el, " ", go_ty, " = ", rhs]).into(),
            StmtItem::Guard(t_el),
        ];
        inner.extend(self.build_pipeline_body(pipe, vals, ctx, t_el, elem_ty.cloned()));
        let outer_body: Vec<StmtItem<'a>> = vec![
            statement(a, call(a, "flickrt.Check", [a.text(fb)])).into(),
            statement(
                a,
                docvec![
                    a,
                    t_chunk,
                    ", ",
                    t_ok,
                    " := ",
                    call(a, take_fn, [a.text(fb), a.text(q)])
                ],
            )
            .into(),
            statement(a, docvec![a, "if !", t_ok, " { break }"]).into(),
            statement(
                a,
                docvec![
                    a,
                    "for _, ",
                    t_raw,
                    " := range ",
                    t_chunk,
                    " ",
                    block(a, inner)
                ],
            )
            .into(),
        ];
        label_stmt(a, ctx.loop_lbl, docvec![a, "for ", block(a, outer_body)])
    }

    fn build_pipeline_body(
        &mut self,
        pipe: &StreamPipeline<'_>,
        vals: &EvaledValues<'a>,
        ctx: &LoopCtx<'a>,
        mut cur_var: &'a str,
        mut cur_ty: Option<GoType>,
    ) -> Vec<StmtItem<'a>> {
        let a = self.a;
        let mut stmts: Vec<StmtItem<'a>> = Vec::new();
        let mut seen_take = false;

        for (idx, stage) in pipe.stages.iter().enumerate() {
            (cur_var, cur_ty) = self.emit_stage_step(
                stage,
                vals.stage_counts[idx],
                ctx,
                &mut seen_take,
                cur_var,
                cur_ty,
                &mut stmts,
            );
        }

        self.emit_sink_step(&pipe.sink, ctx.sink_var, cur_var, cur_ty, &mut stmts);
        if let (Some(lbl), Some(sv)) = (ctx.loop_lbl, ctx.stop_var) {
            stmts.push(statement(a, docvec![a, "if ", sv, " { break ", lbl, " }"]).into());
        }
        stmts
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_stage_step(
        &mut self,
        stage: &StreamStage<'_>,
        count_var: Option<&'a str>,
        ctx: &LoopCtx<'a>,
        seen_take: &mut bool,
        cur_var: &'a str,
        mut cur_ty: Option<GoType>,
        stmts: &mut Vec<StmtItem<'a>>,
    ) -> (&'a str, Option<GoType>) {
        let a = self.a;
        match &stage.kind {
            StreamStageKind::Map { cb, out_ty } | StreamStageKind::MapEffect { cb, out_ty } => {
                if let Some(gt) = out_ty {
                    self.register_go_type(gt);
                }
                let next_var = self.temp();
                let next_ty_s = self.go_type_name(out_ty.as_ref());
                stmts.push(statement(a, docvec![a, "var ", next_var, " ", next_ty_s]).into());
                let (mut body_stmts, out_code) = self.in_loop_scope(None, |g| {
                    g.emit_stream_unary_cb(cb, cur_var, cur_ty.as_ref(), out_ty.as_ref())
                });
                body_stmts.push(statement(a, docvec![a, next_var, " = ", out_code.doc]).into());
                stmts.push(statement(a, block(a, body_stmts)).into());
                stmts.push(StmtItem::Guard(next_var));
                cur_ty.clone_from(out_ty);
                (next_var, cur_ty)
            }
            StreamStageKind::Filter { cb } => {
                let keep_var = self.temp();
                let bool_gt = GoType::Scalar(Native::Bool);
                stmts.push(statement(a, docvec![a, "var ", keep_var, " bool"]).into());
                let (mut body_stmts, out_code) = self.in_loop_scope(None, |g| {
                    g.emit_stream_unary_cb(cb, cur_var, cur_ty.as_ref(), Some(&bool_gt))
                });
                body_stmts.push(statement(a, docvec![a, keep_var, " = ", out_code.doc]).into());
                stmts.push(statement(a, block(a, body_stmts)).into());
                stmts.push(reject_stmt(a, docvec![a, "!", keep_var], *seen_take, ctx));
                (cur_var, cur_ty)
            }
            StreamStageKind::Drop { .. } => {
                let cnt = count_var.expect("drop count");
                let mut drop_body: Vec<StmtItem<'a>> =
                    vec![statement(a, docvec![a, cnt, "--"]).into()];
                if *seen_take {
                    let lbl = ctx.loop_lbl.expect("loop label");
                    let sv = ctx.stop_var.expect("stop var");
                    drop_body
                        .push(statement(a, docvec![a, "if ", sv, " { break ", lbl, " }"]).into());
                }
                drop_body.push(statement(a, a.text("continue")).into());
                stmts.push(
                    statement(a, docvec![a, "if ", cnt, " > 0 ", block(a, drop_body)]).into(),
                );
                (cur_var, cur_ty)
            }
            StreamStageKind::Take { .. } => {
                let cnt = count_var.expect("take count");
                let lbl = ctx.loop_lbl.expect("loop label");
                let sv = ctx.stop_var.expect("stop var");
                stmts
                    .push(statement(a, docvec![a, "if ", cnt, " <= 0 { break ", lbl, " }"]).into());
                stmts.push(statement(a, docvec![a, cnt, "--"]).into());
                stmts
                    .push(statement(a, docvec![a, "if ", cnt, " == 0 { ", sv, " = true }"]).into());
                *seen_take = true;
                (cur_var, cur_ty)
            }
        }
    }

    fn emit_sink_step(
        &mut self,
        sink: &StreamSink<'_>,
        sink_var: &'a str,
        cur_var: &'a str,
        cur_ty: Option<GoType>,
        stmts: &mut Vec<StmtItem<'a>>,
    ) {
        let a = self.a;
        match sink {
            StreamSink::Fold { cb, acc_ty, .. } => {
                let (mut body_stmts, next_acc) = self.in_loop_scope(None, |g| {
                    g.emit_stream_binary_cb(cb, sink_var, acc_ty.as_ref(), cur_var, cur_ty.as_ref())
                });
                body_stmts.push(statement(a, docvec![a, sink_var, " = ", next_acc.doc]).into());
                stmts.push(statement(a, block(a, body_stmts)).into());
            }
            StreamSink::Collect { elem_ty } => {
                let (mut conv_stmts, coerced) = self.in_loop_scope(None, |g| {
                    g.coerce(
                        Typed {
                            code: g.code(cur_var),
                            ty: cur_ty.clone(),
                        },
                        elem_ty.as_ref(),
                    )
                });
                conv_stmts.push(
                    statement(
                        a,
                        docvec![a, sink_var, " = append(", sink_var, ", ", coerced.doc, ")"],
                    )
                    .into(),
                );
                if conv_stmts.len() == 1 {
                    stmts.extend(conv_stmts);
                } else {
                    stmts.push(statement(a, block(a, conv_stmts)).into());
                }
            }
            StreamSink::Drain => {}
            StreamSink::Sum => {
                let float_gt = GoType::Scalar(Native::Float);
                let coerced = self.coerce(
                    Typed {
                        code: self.code(cur_var),
                        ty: cur_ty,
                    },
                    Some(&float_gt),
                );
                stmts.push(statement(a, docvec![a, sink_var, " += ", coerced.doc]).into());
            }
            StreamSink::Count => {
                stmts.push(statement(a, docvec![a, sink_var, "++"]).into());
            }
        }
    }
}

fn label_stmt<'a>(
    a: &'a flick_pretty::DocumentArena<'a>,
    lbl: Option<&'a str>,
    for_doc: Document<'a>,
) -> Vec<StmtItem<'a>> {
    match lbl {
        Some(l) => vec![statement(a, docvec![a, l, ": ", for_doc]).into()],
        None => vec![statement(a, for_doc).into()],
    }
}

fn reject_stmt<'a>(
    a: &'a flick_pretty::DocumentArena<'a>,
    cond: Document<'a>,
    seen_take: bool,
    ctx: &LoopCtx<'a>,
) -> StmtItem<'a> {
    if seen_take {
        let lbl = ctx.loop_lbl.expect("loop label");
        let sv = ctx.stop_var.expect("stop var");
        let body: Vec<StmtItem<'a>> = vec![
            statement(a, docvec![a, "if ", sv, " { break ", lbl, " }"]).into(),
            statement(a, a.text("continue")).into(),
        ];
        statement(a, docvec![a, "if ", cond, " ", block(a, body)]).into()
    } else {
        statement(a, docvec![a, "if ", cond, " { continue }"]).into()
    }
}
