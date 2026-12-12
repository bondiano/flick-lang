//! Callback emission and evaluation-order collection for fused static
//! `Stream` pipelines (`#1779`).

use flick_ir::Expr;
use flick_pretty::docvec;

use super::Gen;
use super::arith::Native;
use super::go_type::{GoType, Typed, Want};
use super::layout::{Code, call};
use super::list_typed::empty_list_doc;
use super::stream_fuse::{
    StreamBinaryCb, StreamPipeline, StreamSink, StreamSource, StreamStageKind, StreamUnaryCb,
};

pub(super) struct EvaledValues<'a> {
    pub(super) lo: Option<&'a str>,
    pub(super) hi: Option<&'a str>,
    pub(super) list_src: Option<&'a str>,
    pub(super) queue_src: Option<&'a str>,
    pub(super) stage_counts: Vec<Option<&'a str>>,
    pub(super) fold_init: Option<&'a str>,
}

enum EvalSlot<'e> {
    RangeLo(&'e Expr),
    RangeHi(&'e Expr),
    ListSrc(&'e Expr, Option<GoType>),
    QueueSrc(&'e Expr),
    StageCount(usize, &'e Expr),
    FoldInit(&'e Expr, Option<GoType>),
}

fn collect_pipeline_slots<'e>(pipe: &StreamPipeline<'e>, out: &mut Vec<EvalSlot<'e>>) {
    match &pipe.sink {
        StreamSink::Fold {
            init,
            acc_ty,
            stream_first,
            ..
        } => {
            if *stream_first {
                collect_stages_and_source(pipe, pipe.stages.len(), out);
                out.push(EvalSlot::FoldInit(init, acc_ty.clone()));
            } else {
                out.push(EvalSlot::FoldInit(init, acc_ty.clone()));
                collect_stages_and_source(pipe, pipe.stages.len(), out);
            }
        }
        StreamSink::Collect { .. } | StreamSink::Drain | StreamSink::Sum | StreamSink::Count => {
            collect_stages_and_source(pipe, pipe.stages.len(), out);
        }
    }
}

fn collect_stages_and_source<'e>(
    pipe: &StreamPipeline<'e>,
    prefix_len: usize,
    out: &mut Vec<EvalSlot<'e>>,
) {
    if prefix_len == 0 {
        match &pipe.source {
            StreamSource::Range { lo, hi, hi_first } => {
                if *hi_first {
                    out.push(EvalSlot::RangeHi(hi));
                    out.push(EvalSlot::RangeLo(lo));
                } else {
                    out.push(EvalSlot::RangeLo(lo));
                    out.push(EvalSlot::RangeHi(hi));
                }
            }
            StreamSource::FromList { xs, slice_elem, .. } => {
                out.push(EvalSlot::ListSrc(xs, slice_elem.clone()));
            }
            StreamSource::FromQueue { q, .. } => {
                out.push(EvalSlot::QueueSrc(q));
            }
        }
        return;
    }
    let idx = prefix_len - 1;
    let st = &pipe.stages[idx];
    let stage_slot = match &st.kind {
        StreamStageKind::Take { count } | StreamStageKind::Drop { count } => {
            Some(EvalSlot::StageCount(idx, count))
        }
        StreamStageKind::Map { .. }
        | StreamStageKind::Filter { .. }
        | StreamStageKind::MapEffect { .. } => None,
    };
    if st.stream_first {
        collect_stages_and_source(pipe, idx, out);
        if let Some(s) = stage_slot {
            out.push(s);
        }
    } else {
        if let Some(s) = stage_slot {
            out.push(s);
        }
        collect_stages_and_source(pipe, idx, out);
    }
}

impl<'a> Gen<'a> {
    pub(super) fn eval_pipeline_args(&mut self, pipe: &StreamPipeline<'_>) -> EvaledValues<'a> {
        let mut slots = Vec::new();
        collect_pipeline_slots(pipe, &mut slots);

        let mut out = EvaledValues {
            lo: None,
            hi: None,
            list_src: None,
            queue_src: None,
            stage_counts: vec![None; pipe.stages.len()],
            fold_init: None,
        };
        let int_gt = GoType::Scalar(Native::Int);
        for slot in slots {
            match slot {
                EvalSlot::RangeLo(e) => {
                    let v = self.eval(e, Want::Exact(&int_gt));
                    out.lo = Some(self.spill_into_named(&v));
                }
                EvalSlot::RangeHi(e) => {
                    let v = self.eval(e, Want::Exact(&int_gt));
                    out.hi = Some(self.spill_into_named(&v));
                }
                EvalSlot::ListSrc(e, slice_elem) => {
                    let v = match slice_elem {
                        Some(el) => {
                            let list_gt = GoType::List(Box::new(el));
                            self.register_go_type(&list_gt);
                            self.eval(e, Want::Exact(&list_gt))
                        }
                        None => self.eval(e, Want::Value),
                    };
                    out.list_src = Some(self.spill_into_named(&v));
                }
                EvalSlot::QueueSrc(e) => {
                    let v = self.eval(e, Want::Value);
                    out.queue_src = Some(self.spill_into_named(&v));
                }
                EvalSlot::StageCount(idx, e) => {
                    let v = self.eval(e, Want::Exact(&int_gt));
                    out.stage_counts[idx] = Some(self.spill_into_named(&v));
                }
                EvalSlot::FoldInit(e, acc_ty) => {
                    if let Some(gt) = &acc_ty {
                        self.register_go_type(gt);
                    }
                    let v = self.eval(e, Want::of(acc_ty.as_ref()));
                    out.fold_init = Some(self.spill_into_named(&v));
                }
            }
        }
        out
    }

    fn spill_into_named(&mut self, t: &Typed<'a>) -> &'a str {
        let a = self.a;
        if let Some(gt) = &t.ty {
            self.register_go_type(gt);
        }
        let temp = self.temp();
        let go_ty = self.go_type_name(t.ty.as_ref());
        self.emit(docvec![a, "var ", temp, " ", go_ty, " = ", t.code]);
        self.emit_guard(temp);
        temp
    }

    pub(super) fn init_sink_var(
        &mut self,
        sink: &StreamSink<'_>,
        fold_init: Option<&'a str>,
    ) -> &'a str {
        let a = self.a;
        match sink {
            StreamSink::Fold { .. } => fold_init.expect("fold init var"),
            StreamSink::Collect { elem_ty } => {
                let out = self.temp();
                match elem_ty {
                    Some(el) => {
                        self.register_go_type(el);
                        let list_gt = GoType::List(Box::new(el.clone()));
                        let go_ty = self.go_type_name(Some(&list_gt));
                        let empty = empty_list_doc(a, el);
                        self.emit(docvec![a, "var ", out, " ", go_ty, " = ", empty]);
                    }
                    None => {
                        self.emit(docvec![
                            a,
                            "var ",
                            out,
                            " []flickrt.Value = []flickrt.Value{}"
                        ]);
                    }
                }
                self.emit_guard(out);
                out
            }
            StreamSink::Drain => "",
            StreamSink::Sum => {
                let out = self.temp();
                self.emit(docvec![a, "var ", out, " float64 = 0"]);
                self.emit_guard(out);
                out
            }
            StreamSink::Count => {
                let out = self.temp();
                self.emit(docvec![a, "var ", out, " int32 = 0"]);
                self.emit_guard(out);
                out
            }
        }
    }

    pub(super) fn finish_sink_result(
        &mut self,
        sink: &StreamSink<'_>,
        sink_var: &'a str,
    ) -> Typed<'a> {
        let a = self.a;
        match sink {
            StreamSink::Fold { acc_ty, .. } => Typed {
                code: self.code(sink_var),
                ty: acc_ty.clone(),
            },
            StreamSink::Collect { elem_ty } => match elem_ty {
                Some(el) => Typed {
                    code: self.code(sink_var),
                    ty: Some(GoType::List(Box::new(el.clone()))),
                },
                None => Typed {
                    code: call(a, "flickrt.Value", [a.text(sink_var)]).into(),
                    ty: None,
                },
            },
            StreamSink::Drain => Typed {
                code: self.code("flickrt.Unit"),
                ty: None,
            },
            StreamSink::Sum => Typed {
                code: self.code(sink_var),
                ty: Some(GoType::Scalar(Native::Float)),
            },
            StreamSink::Count => Typed {
                code: self.code(sink_var),
                ty: Some(GoType::Scalar(Native::Int)),
            },
        }
    }

    pub(super) fn emit_stream_unary_cb(
        &mut self,
        cb: &StreamUnaryCb<'_>,
        in_var: &'a str,
        in_ty: Option<&GoType>,
        out_ty: Option<&GoType>,
    ) -> Code<'a> {
        let a = self.a;
        match cb {
            StreamUnaryCb::Lambda(param, body) => {
                let pty = self
                    .go_type_of(param.ty.as_deref())
                    .or_else(|| in_ty.cloned());
                let arg = self.coerce(
                    Typed {
                        code: self.code(in_var),
                        ty: in_ty.cloned(),
                    },
                    pty.as_ref(),
                );
                self.bind_loop_param(param, arg.doc, pty);
                self.expr_into(body, out_ty)
            }
            StreamUnaryCb::Direct(d) => {
                self.reads(&d.module);
                if let Some(gt) = &d.ret {
                    self.register_go_type(gt);
                }
                let arg = self.coerce(
                    Typed {
                        code: self.code(in_var),
                        ty: in_ty.cloned(),
                    },
                    d.param.as_ref(),
                );
                let c = Code::call(call(a, a.alloc_str(&d.func), [self.context(), arg.doc]));
                self.coerce(
                    Typed {
                        code: c,
                        ty: d.ret.clone(),
                    },
                    out_ty,
                )
            }
            StreamUnaryCb::Scalar(sm) => {
                let arg = self.coerce(
                    Typed {
                        code: self.code(in_var),
                        ty: in_ty.cloned(),
                    },
                    Some(&GoType::Scalar(sm.scalar())),
                );
                let res = self.scalar_method_call(*sm, &[arg]);
                self.coerce(res, out_ty)
            }
            StreamUnaryCb::Derived(tm) => {
                let arg = self.coerce(
                    Typed {
                        code: self.code(in_var),
                        ty: in_ty.cloned(),
                    },
                    Some(&tm.operand_go_type()),
                );
                let res = self.typed_method_call(tm, &[arg]);
                self.coerce(res, out_ty)
            }
        }
    }

    pub(super) fn emit_stream_binary_cb(
        &mut self,
        cb: &StreamBinaryCb<'_>,
        acc_var: &'a str,
        acc_ty: Option<&GoType>,
        el_var: &'a str,
        el_ty: Option<&GoType>,
    ) -> Code<'a> {
        let a = self.a;
        match cb {
            StreamBinaryCb::Lambda(p0, p1, body) => {
                let p0_ty = self
                    .go_type_of(p0.ty.as_deref())
                    .or_else(|| acc_ty.cloned());
                let p1_ty = self.go_type_of(p1.ty.as_deref()).or_else(|| el_ty.cloned());
                let a0 = self.coerce(
                    Typed {
                        code: self.code(acc_var),
                        ty: acc_ty.cloned(),
                    },
                    p0_ty.as_ref(),
                );
                let a1 = self.coerce(
                    Typed {
                        code: self.code(el_var),
                        ty: el_ty.cloned(),
                    },
                    p1_ty.as_ref(),
                );
                self.bind_loop_param(p0, a0.doc, p0_ty);
                self.bind_loop_param(p1, a1.doc, p1_ty);
                self.expr_into(body, acc_ty)
            }
            StreamBinaryCb::Direct(d) => {
                self.reads(&d.module);
                if let Some(gt) = &d.ret {
                    self.register_go_type(gt);
                }
                let a0 = self.coerce(
                    Typed {
                        code: self.code(acc_var),
                        ty: acc_ty.cloned(),
                    },
                    d.p0.as_ref(),
                );
                let a1 = self.coerce(
                    Typed {
                        code: self.code(el_var),
                        ty: el_ty.cloned(),
                    },
                    d.p1.as_ref(),
                );
                let c = Code::call(call(
                    a,
                    a.alloc_str(&d.func),
                    [self.context(), a0.doc, a1.doc],
                ));
                self.coerce(
                    Typed {
                        code: c,
                        ty: d.ret.clone(),
                    },
                    acc_ty,
                )
            }
            StreamBinaryCb::Scalar(sm) => {
                let st = GoType::Scalar(sm.scalar());
                let a0 = self.coerce(
                    Typed {
                        code: self.code(acc_var),
                        ty: acc_ty.cloned(),
                    },
                    Some(&st),
                );
                let a1 = self.coerce(
                    Typed {
                        code: self.code(el_var),
                        ty: el_ty.cloned(),
                    },
                    Some(&st),
                );
                let res = self.scalar_method_call(*sm, &[a0, a1]);
                self.coerce(res, acc_ty)
            }
            StreamBinaryCb::Derived(tm) => {
                let op = tm.operand_go_type();
                let a0 = self.coerce(
                    Typed {
                        code: self.code(acc_var),
                        ty: acc_ty.cloned(),
                    },
                    Some(&op),
                );
                let a1 = self.coerce(
                    Typed {
                        code: self.code(el_var),
                        ty: el_ty.cloned(),
                    },
                    Some(&op),
                );
                let res = self.typed_method_call(tm, &[a0, a1]);
                self.coerce(res, acc_ty)
            }
        }
    }
}
