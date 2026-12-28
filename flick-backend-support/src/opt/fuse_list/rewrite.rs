//! Preparing fused `List` combinator segments and re-wrapping unfused steps.

use super::driver_seq::{
    emit_seq_from_driver, emit_seq_range_inclusive_driver, emit_seq_unfold_driver,
    emit_single_driver, none_expr,
};
use super::driver_views::{emit_bytes_driver, emit_owned_array_driver};
use super::producers::wrap_ext_step_expr;
use super::recognize::{is_named_lang, option_inner_ty, some_ctor};
pub(super) use super::rewrite_driver::{ChainTypes, hoist_non_atom};
use super::rewrite_driver::{
    DriverCtx, emit_gen_driver, emit_list_init_driver, emit_other_driver, emit_range_driver,
    init_done_var, wrap_generate_or_scalar,
};
use super::zip::{StepFn1, StepFn2, has_pair_lambda1, rewrap_zip, rewrap_zip_with};
use super::zip_emit::{emit_zip_driver, emit_zip_with_driver};
use super::{Producer, Step, StepKind};
use crate::Known;
use crate::ir::{Constructor, Expr, ExprKind, IrType, Lang, Stage, Stmt, TypeRef};
use crate::opt::fuse::{fresh_name, yields};

pub(super) enum PreparedStep {
    Map(StepFn1),
    Filter(StepFn1),
    FilterMap {
        func: StepFn1,
        some_con: Constructor,
        out_elem_ty: Option<TypeRef>,
    },
    Take {
        rem_var: String,
    },
    TakeWhile {
        pred: StepFn1,
    },
    FoldLeft {
        func: StepFn2,
        acc_var: String,
        acc_ty: Option<TypeRef>,
    },
    Length {
        count_var: String,
    },
    Sum {
        acc_var: String,
        sum_ty: Option<TypeRef>,
        add_method: Option<Expr>,
    },
    All {
        pred: StepFn1,
        acc_var: String,
    },
    Any {
        pred: StepFn1,
        acc_var: String,
    },
    CountBy {
        pred: StepFn1,
        count_var: String,
    },
    Find {
        pred: StepFn1,
        acc_var: String,
        some_con: Constructor,
        opt_ty: Option<TypeRef>,
    },
    First {
        acc_var: String,
        some_con: Constructor,
        opt_ty: Option<TypeRef>,
    },
}

impl PreparedStep {
    /// Whether the step ends the elements in an accumulator.
    pub(super) fn is_fold(&self) -> bool {
        !matches!(
            self,
            Self::Map(_)
                | Self::Filter(_)
                | Self::FilterMap { .. }
                | Self::Take { .. }
                | Self::TakeWhile { .. }
        )
    }
}

pub(super) fn wrap_unfused_step(prod: Producer, step: &Step, lang: &Known<'_>) -> Producer {
    let base = match prod {
        Producer::Range { start, until } => {
            let (m, n) = lang.get(Lang::ListRange).expect("matched range");
            let range_fn = Expr::new(
                ExprKind::Global {
                    module: m.to_owned(),
                    name: n.to_owned(),
                    type_args: Vec::new(),
                },
                step.span,
            );
            let app1 = Expr::new(
                ExprKind::App {
                    func: Box::new(range_fn),
                    arg: start,
                    stage: Stage::Pure,
                    arg_first: false,
                },
                step.span,
            );
            Expr::new(
                ExprKind::App {
                    func: Box::new(app1),
                    arg: until,
                    stage: Stage::Pure,
                    arg_first: false,
                },
                step.span,
            )
        }
        Producer::ListInit(im) => im.orig,
        Producer::Zip(z) => rewrap_zip(*z, lang),
        Producer::ZipWith(zw) => rewrap_zip_with(*zw, lang),
        Producer::Bytes(bm) => bm.orig,
        Producer::OwnedArray(oa) => oa.orig,
        Producer::SeqRangeInclusive(rm) => rm.orig,
        Producer::SeqFrom(fm) => fm.orig,
        Producer::SeqUnfold(um) => um.orig,
        Producer::Single(sm) => sm.orig,
        Producer::Empty(orig)
        | Producer::OpaqueSeq(orig)
        | Producer::Gen(orig)
        | Producer::Other(orig) => orig,
    };
    let s = Step {
        kind: step.kind,
        args: step.args.clone(),
        sum_dict: step.sum_dict.clone(),
        arg_first: step.arg_first,
        is_seq: step.is_seq,
        span: step.span,
        out_ty: step.out_ty.clone(),
        elem_out_ty: step.elem_out_ty.clone(),
    };
    Producer::Other(wrap_step_expr(base, s, lang))
}

pub(super) fn wrap_step_expr(inner: Expr, step: Step, lang: &Known<'_>) -> Expr {
    if step.is_seq
        || matches!(
            step.kind,
            StepKind::TakeWhile | StepKind::Find | StepKind::First | StepKind::SeqToList
        )
    {
        return wrap_ext_step_expr(inner, step, lang);
    }
    let role = match step.kind {
        StepKind::Map => Lang::ListMap,
        StepKind::Filter => Lang::ListFilter,
        StepKind::FilterMap => Lang::ListFilterMap,
        StepKind::Take => Lang::ListTake,
        StepKind::FoldLeft => Lang::ListFoldLeft,
        StepKind::Length => Lang::ListLength,
        StepKind::Sum => Lang::ListSum,
        StepKind::All => Lang::ListAll,
        StepKind::Any => Lang::ListAny,
        StepKind::CountBy => Lang::ListCountBy,
        StepKind::TakeWhile | StepKind::Find | StepKind::First | StepKind::SeqToList => {
            unreachable!("handled above")
        }
    };
    let (m, n) = lang.get(role).expect("matched step lang role");
    let global = Expr::new(
        ExprKind::Global {
            module: m.to_owned(),
            name: n.to_owned(),
            type_args: Vec::new(),
        },
        step.span,
    );
    let mut head = if let Some(d) = step.sum_dict {
        Expr::new(ExprKind::Dicts(Box::new(global), vec![d]), step.span)
    } else {
        global
    };
    for arg in step.args {
        head = Expr::new(
            ExprKind::App {
                func: Box::new(head),
                arg: Box::new(arg),
                stage: Stage::Pure,
                arg_first: false,
            },
            step.span,
        );
    }
    Expr::with_ty(
        ExprKind::App {
            func: Box::new(head),
            arg: Box::new(inner),
            stage: Stage::Pure,
            arg_first: step.arg_first,
        },
        step.span,
        step.out_ty,
    )
}

struct PrepState {
    pre_stmts: Vec<Stmt>,
    state_vars: Vec<Stmt>,
    rem_vars: Vec<String>,
    has_short_circuit: bool,
    results: Accumulators,
}

fn prepare_sum_step(
    step: Step,
    fresh: &mut usize,
    lang: &Known<'_>,
    tys: &ChainTypes,
    st: &mut PrepState,
) -> PreparedStep {
    let sum_ty = step.out_ty.clone();
    let is_int = sum_ty
        .as_ref()
        .is_some_and(|t| is_named_lang(t, Lang::Int, lang));
    let (init_val, add_method) = if is_int {
        (tys.int_expr(0, step.span), None)
    } else {
        let dict = step.sum_dict.expect("checked sum dict");
        let (_, from_int_name) = lang.get(Lang::FromInt).expect("from_int");
        let (_, add_name) = lang.get(Lang::Add).expect("add");
        let zero_fn_ty = sum_ty.as_ref().zip(tys.int.as_ref()).map(|(st, it)| {
            TypeRef::new(IrType::Fun {
                param: it.clone(),
                stage: Stage::Pure,
                result: st.clone(),
            })
        });
        let zero_fn = Expr::with_ty(
            ExprKind::Method {
                dict: dict.clone(),
                name: from_int_name.to_owned(),
                type_args: Vec::new(),
            },
            step.span,
            zero_fn_ty,
        );
        let zero = Expr::with_ty(
            ExprKind::App {
                func: Box::new(zero_fn),
                arg: Box::new(tys.int_expr(0, step.span)),
                stage: Stage::Pure,
                arg_first: false,
            },
            step.span,
            sum_ty.clone(),
        );
        let add_fn_ty = sum_ty.as_ref().map(|st| {
            let inner = TypeRef::new(IrType::Fun {
                param: st.clone(),
                stage: Stage::Pure,
                result: st.clone(),
            });
            TypeRef::new(IrType::Fun {
                param: st.clone(),
                stage: Stage::Pure,
                result: inner,
            })
        });
        let add_fn = Expr::with_ty(
            ExprKind::Method {
                dict,
                name: add_name.to_owned(),
                type_args: Vec::new(),
            },
            step.span,
            add_fn_ty,
        );
        (zero, Some(add_fn))
    };
    let acc_var = fresh_name(fresh);
    st.state_vars.push(Stmt::Var {
        name: acc_var.clone(),
        ty: sum_ty.clone(),
        value: init_val,
    });
    st.results.push((acc_var.clone(), sum_ty.clone()));
    PreparedStep::Sum {
        acc_var,
        sum_ty,
        add_method,
    }
}

fn push_state_var(
    st: &mut PrepState,
    fresh: &mut usize,
    ty: Option<TypeRef>,
    value: Expr,
    is_result: bool,
) -> String {
    let var = fresh_name(fresh);
    st.state_vars.push(Stmt::Var {
        name: var.clone(),
        ty: ty.clone(),
        value,
    });
    if is_result {
        st.results.push((var.clone(), ty));
    }
    var
}

fn prepare_step(
    mut step: Step,
    inline_ok: bool,
    allow_pair: bool,
    fresh: &mut usize,
    lang: &Known<'_>,
    tys: &ChainTypes,
    st: &mut PrepState,
) -> Option<PreparedStep> {
    let mut fn1 = |arg| StepFn1::of(arg, inline_ok, allow_pair, fresh, &mut st.pre_stmts);
    Some(match step.kind {
        StepKind::Map => PreparedStep::Map(fn1(step.args.remove(0))),
        StepKind::Filter => PreparedStep::Filter(fn1(step.args.remove(0))),
        StepKind::FilterMap => PreparedStep::FilterMap {
            func: fn1(step.args.remove(0)),
            some_con: some_ctor(lang, step.elem_out_ty.as_ref()).expect("checked"),
            out_elem_ty: step.elem_out_ty.clone(),
        },
        StepKind::Take => {
            st.has_short_circuit = true;
            let n_expr = hoist_non_atom(step.args.remove(0), fresh, &mut st.pre_stmts);
            let rem_var = push_state_var(st, fresh, tys.int.clone(), n_expr, false);
            st.rem_vars.push(rem_var.clone());
            PreparedStep::Take { rem_var }
        }
        StepKind::TakeWhile => {
            st.has_short_circuit = true;
            PreparedStep::TakeWhile {
                pred: fn1(step.args.remove(0)),
            }
        }
        StepKind::FoldLeft => {
            let f = step.args.remove(0);
            let init = step.args.remove(0);
            let func = StepFn2::of(f, inline_ok, allow_pair, fresh, &mut st.pre_stmts);
            let init_ty = step.out_ty.clone().or_else(|| init.ty.clone());
            let init_val = hoist_non_atom(init, fresh, &mut st.pre_stmts);
            let acc_var = push_state_var(st, fresh, init_ty.clone(), init_val, true);
            PreparedStep::FoldLeft {
                func,
                acc_var,
                acc_ty: init_ty,
            }
        }
        StepKind::Length => PreparedStep::Length {
            count_var: push_state_var(st, fresh, tys.int.clone(), tys.int_expr(0, step.span), true),
        },
        StepKind::Sum => prepare_sum_step(step, fresh, lang, tys, st),
        StepKind::All => {
            st.has_short_circuit = true;
            let pred = fn1(step.args.remove(0));
            let acc_var = push_state_var(
                st,
                fresh,
                tys.bool_ty.clone(),
                tys.bool_expr(true, step.span),
                true,
            );
            PreparedStep::All { pred, acc_var }
        }
        StepKind::Any => {
            st.has_short_circuit = true;
            let pred = fn1(step.args.remove(0));
            let acc_var = push_state_var(
                st,
                fresh,
                tys.bool_ty.clone(),
                tys.bool_expr(false, step.span),
                true,
            );
            PreparedStep::Any { pred, acc_var }
        }
        StepKind::CountBy => {
            let pred = fn1(step.args.remove(0));
            let count_var =
                push_state_var(st, fresh, tys.int.clone(), tys.int_expr(0, step.span), true);
            PreparedStep::CountBy { pred, count_var }
        }
        StepKind::Find => {
            st.has_short_circuit = true;
            let pred = fn1(step.args.remove(0));
            let elem_ty = option_inner_ty(step.out_ty.as_ref(), lang);
            let init = none_expr(lang, elem_ty.as_ref(), step.out_ty.as_ref(), step.span);
            let acc_var = push_state_var(st, fresh, step.out_ty.clone(), init, true);
            PreparedStep::Find {
                pred,
                acc_var,
                some_con: some_ctor(lang, elem_ty.as_ref()).expect("checked some"),
                opt_ty: step.out_ty,
            }
        }
        StepKind::First => {
            st.has_short_circuit = true;
            let elem_ty = option_inner_ty(step.out_ty.as_ref(), lang);
            let init = none_expr(lang, elem_ty.as_ref(), step.out_ty.as_ref(), step.span);
            let acc_var = push_state_var(st, fresh, step.out_ty.clone(), init, true);
            PreparedStep::First {
                acc_var,
                some_con: some_ctor(lang, elem_ty.as_ref()).expect("checked some"),
                opt_ty: step.out_ty,
            }
        }
        StepKind::SeqToList => return None,
    })
}

fn pair_step_flags(is_zip: bool, steps: &[Step]) -> Vec<bool> {
    let mut flags = Vec::with_capacity(steps.len());
    let mut in_pair = is_zip;
    for step in steps {
        flags.push(in_pair);
        if in_pair {
            in_pair = match step.kind {
                StepKind::Take => true,
                StepKind::Filter => has_pair_lambda1(&step.args[0]),
                _ => false,
            };
        }
    }
    flags
}

pub(super) fn emit_fused_segment(
    producer: Producer,
    steps: Vec<Step>,
    fresh: &mut usize,
    lang: &Known<'_>,
) -> Expr {
    let last_step = steps.last().expect("non-empty fused steps");
    let out_ty = last_step.out_ty.clone();
    let span = last_step.span;
    let (mut stmts, driver, results) = emit_segment(producer, steps, fresh, lang);
    match results.into_iter().next() {
        Some((rv, rty)) => {
            stmts.push(Stmt::Expr(driver));
            let tail = Expr::with_ty(ExprKind::Var(rv), span, rty.or_else(|| out_ty.clone()));
            Expr::with_ty(ExprKind::Block(stmts, Box::new(tail)), span, out_ty)
        }
        None if stmts.is_empty() => driver,
        None => Expr::with_ty(ExprKind::Block(stmts, Box::new(driver)), span, out_ty),
    }
}

/// One loop for a list and the two folds that end `steps`: the statements
/// that run it, and the results of the folds in their order.
pub(super) fn emit_shared_segment(
    producer: Producer,
    steps: Vec<Step>,
    fresh: &mut usize,
    lang: &Known<'_>,
) -> (Vec<Stmt>, Vec<Expr>) {
    let span = steps.last().expect("two folds").span;
    let (mut stmts, driver, accumulators) = emit_segment(producer, steps, fresh, lang);
    stmts.push(Stmt::Expr(driver));
    let mut results = Vec::with_capacity(accumulators.len());
    for (accumulator, ty) in accumulators.into_iter().rev() {
        let read = Expr::with_ty(ExprKind::Var(accumulator), span, ty.clone());
        results.push(hoist_non_atom(read, fresh, &mut stmts));
    }
    (stmts, results)
}

type Accumulators = Vec<(String, Option<TypeRef>)>;

/// The statements that prepare a loop, the loop, and the accumulators of its
/// folds from the last to the first.
fn emit_segment(
    producer: Producer,
    steps: Vec<Step>,
    fresh: &mut usize,
    lang: &Known<'_>,
) -> (Vec<Stmt>, Expr, Accumulators) {
    let last_step = steps.last().expect("non-empty fused steps");
    let out_ty = last_step.out_ty.clone();
    let span = last_step.span;
    let tys = ChainTypes::from_lang(lang, out_ty.is_some());
    let inline_ok = match &producer {
        Producer::Gen(g) => {
            matches!(&g.kind, ExprKind::Generate { body, .. } if yields(body) == 1)
        }
        _ => true,
    };
    let pair_flags = pair_step_flags(matches!(producer, Producer::Zip(_)), &steps);

    let mut st = PrepState {
        pre_stmts: Vec::new(),
        state_vars: Vec::new(),
        rem_vars: Vec::new(),
        has_short_circuit: false,
        results: Vec::new(),
    };
    let mut prepared: Vec<PreparedStep> = steps
        .into_iter()
        .zip(pair_flags)
        .rev()
        .filter_map(|(step, allow_pair)| {
            prepare_step(step, inline_ok, allow_pair, fresh, lang, &tys, &mut st)
        })
        .collect();
    prepared.reverse();

    let done_var = st
        .has_short_circuit
        .then(|| init_done_var(&st.rem_vars, span, fresh, &tys, &mut st.state_vars));
    let ctx = DriverCtx {
        prepared: &prepared,
        done_var: done_var.as_deref(),
        has_take: !st.rem_vars.is_empty(),
        is_scalar: !st.results.is_empty(),
        out_ty: &out_ty,
        span,
        tys: &tys,
        lang,
    };
    let driver = match producer {
        Producer::Range { start, until } => {
            emit_range_driver(*start, *until, &ctx, fresh, &mut st.pre_stmts)
        }
        Producer::ListInit(im) => emit_list_init_driver(*im, &ctx, fresh, &mut st.pre_stmts),
        Producer::Zip(z) => emit_zip_driver(*z, &ctx, fresh, &mut st.pre_stmts),
        Producer::ZipWith(zw) => emit_zip_with_driver(*zw, &ctx, fresh, &mut st.pre_stmts),
        Producer::Bytes(bm) => emit_bytes_driver(*bm, &ctx, fresh, &mut st.pre_stmts),
        Producer::OwnedArray(oa) => emit_owned_array_driver(*oa, &ctx, fresh, &mut st.pre_stmts),
        Producer::SeqRangeInclusive(rm) => {
            emit_seq_range_inclusive_driver(*rm, &ctx, fresh, &mut st.pre_stmts)
        }
        Producer::SeqFrom(fm) => emit_seq_from_driver(*fm, &ctx, fresh, &mut st.pre_stmts),
        Producer::SeqUnfold(um) => emit_seq_unfold_driver(*um, &ctx, fresh, &mut st.pre_stmts),
        Producer::Single(sm) => emit_single_driver(*sm, &ctx, fresh, &mut st.pre_stmts),
        Producer::Empty(_) => wrap_generate_or_scalar(
            tys.unit_expr(span),
            ctx.is_scalar,
            ctx.out_ty.as_ref(),
            span,
        ),
        Producer::Other(src) => emit_other_driver(src, &ctx, fresh, &mut st.pre_stmts),
        Producer::Gen(gen_expr) => emit_gen_driver(gen_expr, &ctx, fresh),
        Producer::OpaqueSeq(_) => unreachable!("opaque Seq producer is declined before emit"),
    };

    let mut stmts = st.pre_stmts;
    stmts.extend(st.state_vars);
    (stmts, driver, st.results)
}
