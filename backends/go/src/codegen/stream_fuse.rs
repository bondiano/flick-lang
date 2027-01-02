//! Static Go stream pipeline matching and callback classification (`#1779`).
//!
//! Recognizes `Stream.range` / `Stream.from_list` / `Stream.from_queue`
//! composed with `map` / `filter` / `take` / `drop` / `map_effect` and drained
//! by `run_fold` / `run_collect` / `run_drain` / `run_sum` / `run_count`.

use std::ops::Deref;

use flick_ir::{Binding as IrBinding, Expr, ExprKind, IrType, ItemKind, Lang, Param, Stage, Stmt};

use super::Gen;
use super::arith::Native;
use super::derive_ops::TypedMethod;
use super::go_type::{GoType, unfold_head};
use super::list_cb_emit::peel_pure_lambda;
use super::list_loops::is_irrefutable_pat;
use super::names;
use super::scalar_ops::ScalarMethod;
use super::typed::resolve_scalar_method_head;

pub(super) struct DirectUnaryCb {
    pub(super) module: String,
    pub(super) func: String,
    pub(super) param: Option<GoType>,
    pub(super) ret: Option<GoType>,
}

pub(super) struct DirectBinaryCb {
    pub(super) module: String,
    pub(super) func: String,
    pub(super) p0: Option<GoType>,
    pub(super) p1: Option<GoType>,
    pub(super) ret: Option<GoType>,
}

pub(super) enum StreamUnaryCb<'e> {
    Lambda(&'e Param, &'e Expr),
    Direct(Box<DirectUnaryCb>),
    Scalar(ScalarMethod),
    Derived(Box<TypedMethod>),
}

pub(super) enum StreamBinaryCb<'e> {
    Lambda(&'e Param, &'e Param, &'e Expr),
    Direct(Box<DirectBinaryCb>),
    Scalar(ScalarMethod),
    Derived(Box<TypedMethod>),
}

pub(super) enum StreamSource<'e> {
    Range {
        lo: &'e Expr,
        hi: &'e Expr,
        hi_first: bool,
    },
    FromList {
        xs: &'e Expr,
        slice_elem: Option<GoType>,
        elem_ty: Option<GoType>,
    },
    FromQueue {
        q: &'e Expr,
        elem_ty: Option<GoType>,
    },
}

pub(super) enum StreamStageKind<'e> {
    Map {
        cb: StreamUnaryCb<'e>,
        out_ty: Option<GoType>,
    },
    Filter {
        cb: StreamUnaryCb<'e>,
    },
    MapEffect {
        cb: StreamUnaryCb<'e>,
        out_ty: Option<GoType>,
    },
    Take {
        count: &'e Expr,
    },
    Drop {
        count: &'e Expr,
    },
}

pub(super) struct StreamStage<'e> {
    pub(super) kind: StreamStageKind<'e>,
    pub(super) stream_first: bool,
}

pub(super) enum StreamSink<'e> {
    Fold {
        init: &'e Expr,
        cb: StreamBinaryCb<'e>,
        acc_ty: Option<GoType>,
        stream_first: bool,
    },
    Collect {
        elem_ty: Option<GoType>,
    },
    Drain,
    Sum,
    Count,
}

pub(super) struct StreamPipeline<'e> {
    pub(super) source: StreamSource<'e>,
    pub(super) stages: Vec<StreamStage<'e>>,
    pub(super) sink: StreamSink<'e>,
}

type RawStage<'a, 'e> = (&'a str, &'e Expr, bool, Option<GoType>);

pub(super) fn peel_call(mut e: &Expr) -> (&Expr, Vec<(&Expr, Stage, bool)>) {
    let mut rev = Vec::new();
    while let ExprKind::App {
        func,
        arg,
        stage,
        arg_first,
    } = &e.kind
    {
        rev.push((arg.as_ref(), *stage, *arg_first));
        e = func;
    }
    rev.reverse();
    (e, rev)
}

/// Returns whether `root` contains an `ExprKind::Unwrap` (`?`) that would emit
/// a Go `return` targeting the enclosing function rather than an inlined stage.
pub(super) fn has_direct_unwrap(root: &Expr) -> bool {
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::Unwrap(_) => return true,
            ExprKind::Lambda { .. } | ExprKind::Task(_) | ExprKind::Generate { .. } => {}
            ExprKind::Block(stmts, tail) => {
                for s in stmts {
                    match s {
                        Stmt::Let { value, .. }
                        | Stmt::Var { value, .. }
                        | Stmt::Assign(_, value)
                        | Stmt::Expr(value) => stack.push(value),
                        Stmt::Fun { .. } => {}
                    }
                }
                stack.push(tail);
            }
            _ => e.each_child(&mut |c| stack.push(c)),
        }
    }
    false
}

fn peel_effect_unary_lambda(e: &Expr) -> Option<(&Param, &Expr)> {
    match &e.kind {
        ExprKind::Lambda { params, body }
            if params.len() == 1
                && params[0].stage != Stage::Pure
                && is_irrefutable_pat(&params[0].pat)
                && !has_direct_unwrap(body) =>
        {
            Some((&params[0], body))
        }
        _ => None,
    }
}

fn direct_global_ref(cb: &Expr) -> Option<(&str, &str)> {
    match &cb.kind {
        ExprKind::Global { module, name, .. } => Some((module.as_str(), name.as_str())),
        ExprKind::Dicts(inner, dicts) if dicts.is_empty() => match &inner.kind {
            ExprKind::Global { module, name, .. } => Some((module.as_str(), name.as_str())),
            _ => None,
        },
        _ => None,
    }
}

fn unary_cb_result_ty(cb: &StreamUnaryCb<'_>) -> Option<GoType> {
    match cb {
        StreamUnaryCb::Lambda(..) => None,
        StreamUnaryCb::Direct(d) => d.ret.clone(),
        StreamUnaryCb::Scalar(sm) => Some(sm.result()),
        StreamUnaryCb::Derived(tm) => Some(tm.result()),
    }
}

impl<'a> Gen<'a> {
    fn builtin_stream_foreign(&self, module: &str, name: &str, depth: usize) -> Option<&'a str> {
        if depth > 3
            || !matches!(
                module,
                "Stream" | "Stream.Core" | "Stream.Transform" | "Stream.Run"
            )
            || self.input.own_module(module).is_some()
        {
            return None;
        }
        let m = self
            .input
            .builtins
            .iter()
            .copied()
            .find(|m| m.name == module)?;
        for item in &m.items {
            match &item.kind {
                ItemKind::Foreign(f) if f.name == name && f.dicts == 0 => {
                    if let IrBinding::Module { from, name: export } = &f.binding
                        && from == "flick:Stream"
                    {
                        return Some(export.as_str());
                    }
                    return None;
                }
                ItemKind::Value {
                    name: item_name,
                    dicts,
                    body,
                    ..
                } if item_name == name && dicts.is_empty() => {
                    if let ExprKind::Global {
                        module: m2,
                        name: n2,
                        ..
                    } = &body.kind
                    {
                        return self.builtin_stream_foreign(m2, n2, depth + 1);
                    }
                    return None;
                }
                _ => {}
            }
        }
        None
    }

    fn stream_elem_go_type(&self, ty: Option<&IrType>) -> Option<GoType> {
        let decls = self.decls?;
        let unfolded = unfold_head(decls, ty?).ok()?;
        if let IrType::Named { module, name, args } = &*unfolded
            && self.input.lang.is(Lang::Stream, module, name)
        {
            return self.go_type_of(args.last().map(Deref::deref));
        }
        None
    }

    fn queue_elem_go_type(&self, ty: Option<&IrType>) -> Option<GoType> {
        let decls = self.decls?;
        let unfolded = unfold_head(decls, ty?).ok()?;
        if let IrType::Named { module, name, args } = &*unfolded
            && self.input.lang.is(Lang::Queue, module, name)
        {
            return self.go_type_of(args.last().map(Deref::deref));
        }
        None
    }

    fn classify_stream_pure_unary<'e>(
        &self,
        cb: &'e Expr,
        elem_ty: Option<&GoType>,
        ret_ty: Option<&GoType>,
    ) -> Option<StreamUnaryCb<'e>> {
        if let Some((params, body)) = peel_pure_lambda(cb, 1)
            && is_irrefutable_pat(&params[0].pat)
            && !has_direct_unwrap(body)
        {
            return Some(StreamUnaryCb::Lambda(params[0], body));
        }
        if let Some(sm) = resolve_scalar_method_head(cb, self.input.lang)
            && sm.arity() == 1
            && elem_ty == Some(&GoType::Scalar(sm.scalar()))
            && ret_ty.is_none_or(|r| r == &sm.result())
        {
            return Some(StreamUnaryCb::Scalar(sm));
        }
        if let Some(gt) = elem_ty
            && let Some(tm) = self.typed_method_head(cb, None, Some(gt))
            && tm.arity() == 1
            && ret_ty.is_none_or(|r| r == &tm.result())
        {
            return Some(StreamUnaryCb::Derived(Box::new(tm)));
        }
        let (module, name) = direct_global_ref(cb)?;
        let t = self.direct_shape(module, name, 0)?;
        if t.params != 1 || t.effects != 0 || t.types.nullary {
            return None;
        }
        Some(StreamUnaryCb::Direct(Box::new(DirectUnaryCb {
            module: t.module.clone(),
            func: names::func(&t.module, &t.name),
            param: t.types.param(0).cloned(),
            ret: t.types.result().cloned(),
        })))
    }

    fn classify_stream_effect_unary<'e>(
        &self,
        cb: &'e Expr,
        elem_ty: Option<&GoType>,
        ret_ty: Option<&GoType>,
    ) -> Option<StreamUnaryCb<'e>> {
        if let ExprKind::Lift(inner, _) = &cb.kind {
            return self.classify_stream_pure_unary(inner, elem_ty, ret_ty);
        }
        if let Some((param, body)) = peel_effect_unary_lambda(cb) {
            return Some(StreamUnaryCb::Lambda(param, body));
        }
        let (module, name) = direct_global_ref(cb)?;
        let t = self.direct_shape(module, name, 0)?;
        if t.params != 1 || t.types.nullary || (t.effects != 0 && t.effects != 0b01) {
            return None;
        }
        Some(StreamUnaryCb::Direct(Box::new(DirectUnaryCb {
            module: t.module.clone(),
            func: names::func(&t.module, &t.name),
            param: t.types.param(0).cloned(),
            ret: t.types.result().cloned(),
        })))
    }

    fn classify_stream_binary<'e>(
        &self,
        cb: &'e Expr,
        acc_ty: Option<&GoType>,
        elem_ty: Option<&GoType>,
    ) -> Option<StreamBinaryCb<'e>> {
        if let Some((params, body)) = peel_pure_lambda(cb, 2)
            && is_irrefutable_pat(&params[0].pat)
            && is_irrefutable_pat(&params[1].pat)
            && !has_direct_unwrap(body)
        {
            return Some(StreamBinaryCb::Lambda(params[0], params[1], body));
        }
        if let Some(sm) = resolve_scalar_method_head(cb, self.input.lang)
            && sm.arity() == 2
            && acc_ty == Some(&GoType::Scalar(sm.scalar()))
            && elem_ty == Some(&GoType::Scalar(sm.scalar()))
        {
            return Some(StreamBinaryCb::Scalar(sm));
        }
        if let Some(gt) = acc_ty
            && elem_ty == Some(gt)
            && let Some(tm) = self.typed_method_head(cb, None, Some(gt))
            && tm.arity() == 2
        {
            return Some(StreamBinaryCb::Derived(Box::new(tm)));
        }
        let (module, name) = direct_global_ref(cb)?;
        let t = self.direct_shape(module, name, 0)?;
        if t.params != 2 || t.effects != 0 || t.types.nullary {
            return None;
        }
        Some(StreamBinaryCb::Direct(Box::new(DirectBinaryCb {
            module: t.module.clone(),
            func: names::func(&t.module, &t.name),
            p0: t.types.param(0).cloned(),
            p1: t.types.param(1).cloned(),
            ret: t.types.result().cloned(),
        })))
    }

    pub(super) fn match_stream_pipeline<'e>(&self, e: &'e Expr) -> Option<StreamPipeline<'e>> {
        if !self.expand_loops() {
            return None;
        }
        let (head, args) = peel_call(e);
        let ExprKind::Global { module, name, .. } = &head.kind else {
            return None;
        };
        let sink_export = self.builtin_stream_foreign(module, name, 0)?;
        let (stream_expr, sink_kind) = match (sink_export, args.as_slice()) {
            (
                "flickRunFold",
                [
                    (init, Stage::Pure, false),
                    (cb, Stage::Pure, false),
                    (s, _, af),
                ],
            ) => (*s, (Some((*init, *cb, *af)), "flickRunFold")),
            ("runCollect", [(s, _, _)]) => (*s, (None, "runCollect")),
            ("runDrain", [(s, _, _)]) => (*s, (None, "runDrain")),
            ("runSum", [(s, _, _)]) => (*s, (None, "runSum")),
            ("runCount", [(s, _, _)]) => (*s, (None, "runCount")),
            _ => return None,
        };
        let (source, raw_stages) = self.peel_source_and_stages(stream_expr)?;
        let init_ty = match &source {
            StreamSource::Range { .. } => Some(GoType::Scalar(Native::Int)),
            StreamSource::FromList { elem_ty, .. } | StreamSource::FromQueue { elem_ty, .. } => {
                elem_ty.clone()
            }
        };
        let (stages, cur_ty) = self.classify_stages(raw_stages, init_ty)?;
        let sink = self.classify_sink(e, sink_kind, cur_ty)?;
        Some(StreamPipeline {
            source,
            stages,
            sink,
        })
    }

    fn peel_source_and_stages<'e>(
        &self,
        mut cur: &'e Expr,
    ) -> Option<(StreamSource<'e>, Vec<RawStage<'a, 'e>>)> {
        let mut raw_stages = Vec::new();
        let source = loop {
            let (shead, sargs) = peel_call(cur);
            let ExprKind::Global {
                module: sm,
                name: sn,
                ..
            } = &shead.kind
            else {
                return None;
            };
            let export = self.builtin_stream_foreign(sm, sn, 0)?;
            match (export, sargs.as_slice()) {
                ("range", [(lo, Stage::Pure, false), (hi, Stage::Pure, af)]) => {
                    break StreamSource::Range {
                        lo,
                        hi,
                        hi_first: *af,
                    };
                }
                ("fromArray", [(xs, Stage::Pure, _)]) => {
                    let slice_elem = match self.predict_go_type(xs, &[]) {
                        Some(GoType::List(el)) => Some(*el),
                        _ => None,
                    };
                    let elem_ty = slice_elem
                        .clone()
                        .or_else(|| self.stream_elem_go_type(cur.ty.as_deref()));
                    break StreamSource::FromList {
                        xs,
                        slice_elem,
                        elem_ty,
                    };
                }
                ("fromQueue", [(q, Stage::Pure, _)]) => {
                    let elem_ty = self
                        .stream_elem_go_type(cur.ty.as_deref())
                        .or_else(|| self.queue_elem_go_type(q.ty.as_deref()));
                    break StreamSource::FromQueue { q, elem_ty };
                }
                (
                    "map" | "filter" | "mapEffect" | "take" | "drop",
                    [(stage_arg, Stage::Pure, false), (prev, Stage::Pure, af)],
                ) => {
                    let out_ty = self.stream_elem_go_type(cur.ty.as_deref());
                    raw_stages.push((export, *stage_arg, *af, out_ty));
                    cur = *prev;
                }
                _ => return None,
            }
        };
        raw_stages.reverse();
        Some((source, raw_stages))
    }

    fn classify_stages<'e>(
        &self,
        raw_stages: Vec<RawStage<'a, 'e>>,
        mut cur_ty: Option<GoType>,
    ) -> Option<(Vec<StreamStage<'e>>, Option<GoType>)> {
        let mut stages = Vec::with_capacity(raw_stages.len());
        for (export, stage_arg, stream_first, out_ty) in raw_stages {
            let kind = match export {
                "map" => {
                    let cb = self.classify_stream_pure_unary(
                        stage_arg,
                        cur_ty.as_ref(),
                        out_ty.as_ref(),
                    )?;
                    let next_ty = out_ty.or_else(|| unary_cb_result_ty(&cb));
                    cur_ty.clone_from(&next_ty);
                    StreamStageKind::Map {
                        cb,
                        out_ty: next_ty,
                    }
                }
                "filter" => {
                    let cb = self.classify_stream_pure_unary(
                        stage_arg,
                        cur_ty.as_ref(),
                        Some(&GoType::Scalar(Native::Bool)),
                    )?;
                    StreamStageKind::Filter { cb }
                }
                "mapEffect" => {
                    let cb = self.classify_stream_effect_unary(
                        stage_arg,
                        cur_ty.as_ref(),
                        out_ty.as_ref(),
                    )?;
                    let next_ty = out_ty.or_else(|| unary_cb_result_ty(&cb));
                    cur_ty.clone_from(&next_ty);
                    StreamStageKind::MapEffect {
                        cb,
                        out_ty: next_ty,
                    }
                }
                "take" => StreamStageKind::Take { count: stage_arg },
                "drop" => StreamStageKind::Drop { count: stage_arg },
                _ => return None,
            };
            stages.push(StreamStage { kind, stream_first });
        }
        Some((stages, cur_ty))
    }

    fn classify_sink<'e>(
        &self,
        e: &'e Expr,
        sink_kind: (Option<(&'e Expr, &'e Expr, bool)>, &'static str),
        cur_ty: Option<GoType>,
    ) -> Option<StreamSink<'e>> {
        match sink_kind {
            (Some((init, cb_expr, stream_first)), "flickRunFold") => {
                let res_ty = self.go_type_of(e.ty.as_deref());
                let cb = self.classify_stream_binary(cb_expr, res_ty.as_ref(), cur_ty.as_ref())?;
                let acc_ty = match &cb {
                    StreamBinaryCb::Lambda(p0, _, _) => {
                        let p0_ty = self.go_type_of(p0.ty.as_deref());
                        (res_ty.is_some() && (p0_ty == res_ty || p0_ty.is_none()))
                            .then_some(res_ty)
                            .flatten()
                    }
                    StreamBinaryCb::Direct(d) => (res_ty == d.p0 && res_ty == d.ret)
                        .then_some(res_ty)
                        .flatten(),
                    StreamBinaryCb::Scalar(sm) => {
                        let r = sm.result();
                        (r == GoType::Scalar(sm.scalar())).then_some(r)
                    }
                    StreamBinaryCb::Derived(tm) => {
                        let r = tm.result();
                        (r == tm.operand_go_type()).then_some(r)
                    }
                };
                Some(StreamSink::Fold {
                    init,
                    cb,
                    acc_ty,
                    stream_first,
                })
            }
            (None, "runCollect") => Some(StreamSink::Collect {
                elem_ty: self
                    .list_elem_of(e.ty.as_deref())
                    .or_else(|| cur_ty.filter(|gt| !matches!(gt, GoType::Fun(_)))),
            }),
            (None, "runDrain") => Some(StreamSink::Drain),
            (None, "runSum") => Some(StreamSink::Sum),
            (None, "runCount") => Some(StreamSink::Count),
            _ => None,
        }
    }
}
