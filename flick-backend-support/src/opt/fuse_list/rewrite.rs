//! Preparing fused `List` combinator segments and re-wrapping unfused steps.

use super::recognize::{Function2, is_named_lang, some_ctor};
use super::rewrite_driver::{
    DriverCtx, emit_gen_driver, emit_other_driver, emit_range_driver, init_done_var,
};
use super::{Producer, Step, StepKind};
use crate::Known;
use crate::ir::{Constructor, Expr, ExprKind, IrType, Lang, Lit, Pat, Span, Stage, Stmt, TypeRef};
use crate::opt::fuse::{Function, fresh_name, yields};

pub(super) struct ChainTypes {
    pub(super) int: Option<TypeRef>,
    pub(super) bool_ty: Option<TypeRef>,
    pub(super) unit: Option<TypeRef>,
}

impl ChainTypes {
    pub(super) fn from_lang(lang: &Known<'_>, typed: bool) -> Self {
        if !typed {
            return Self {
                int: None,
                bool_ty: None,
                unit: None,
            };
        }
        let named = |role: Lang| -> Option<TypeRef> {
            lang.get(role).map(|(m, n)| {
                TypeRef::new(IrType::Named {
                    module: m.to_owned(),
                    name: n.to_owned(),
                    args: Vec::new(),
                })
            })
        };
        Self {
            int: named(Lang::Int),
            bool_ty: named(Lang::Bool),
            unit: named(Lang::Unit),
        }
    }

    pub(super) fn unit_expr(&self, span: Span) -> Expr {
        Expr::with_ty(ExprKind::Lit(Lit::Unit), span, self.unit.clone())
    }

    pub(super) fn bool_expr(&self, b: bool, span: Span) -> Expr {
        Expr::with_ty(ExprKind::Lit(Lit::Bool(b)), span, self.bool_ty.clone())
    }

    pub(super) fn int_expr(&self, n: i32, span: Span) -> Expr {
        Expr::with_ty(ExprKind::Lit(Lit::Int(n)), span, self.int.clone())
    }

    pub(super) fn assign_block(&self, name: &str, value: Expr, span: Span) -> Expr {
        Expr::with_ty(
            ExprKind::Block(
                vec![Stmt::Assign(name.to_owned(), value)],
                Box::new(self.unit_expr(span)),
            ),
            span,
            self.unit.clone(),
        )
    }
}

pub(super) enum PreparedStep {
    Map(Function),
    Filter(Function),
    FilterMap {
        func: Function,
        some_con: Constructor,
        out_elem_ty: Option<TypeRef>,
    },
    Take {
        rem_var: String,
    },
    FoldLeft {
        func: Function2,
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
        pred: Function,
        acc_var: String,
    },
    Any {
        pred: Function,
        acc_var: String,
    },
    CountBy {
        pred: Function,
        count_var: String,
    },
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
        Producer::Gen(g) | Producer::Other(g) => g,
    };
    let s = Step {
        kind: step.kind,
        args: step.args.clone(),
        sum_dict: step.sum_dict.clone(),
        arg_first: step.arg_first,
        span: step.span,
        out_ty: step.out_ty.clone(),
        elem_out_ty: step.elem_out_ty.clone(),
    };
    Producer::Other(wrap_step_expr(base, s, lang))
}

pub(super) fn wrap_step_expr(inner: Expr, step: Step, lang: &Known<'_>) -> Expr {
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

pub(super) fn hoist_non_atom(expr: Expr, fresh: &mut usize, hoisted: &mut Vec<Stmt>) -> Expr {
    if matches!(expr.kind, ExprKind::Lit(_) | ExprKind::Local(_)) {
        return expr;
    }
    let name = fresh_name(fresh);
    let span = expr.span;
    let ty = expr.ty.clone();
    let bt = ty.clone().map_or_default(|t| vec![(name.clone(), t)]);
    hoisted.push(Stmt::let_typed(Pat::Bind(name.clone()), bt, expr));
    Expr::with_ty(ExprKind::Local(name), span, ty)
}

struct PrepState {
    pre_stmts: Vec<Stmt>,
    state_vars: Vec<Stmt>,
    rem_vars: Vec<String>,
    has_short_circuit: bool,
    result_var: Option<(String, Option<TypeRef>)>,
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
    st.result_var = Some((acc_var.clone(), sum_ty.clone()));
    PreparedStep::Sum {
        acc_var,
        sum_ty,
        add_method,
    }
}

fn prepare_step(
    mut step: Step,
    inline_ok: bool,
    fresh: &mut usize,
    lang: &Known<'_>,
    tys: &ChainTypes,
    st: &mut PrepState,
) -> PreparedStep {
    match step.kind {
        StepKind::Map => {
            let f = step.args.remove(0);
            PreparedStep::Map(Function::of(f, inline_ok, fresh, &mut st.pre_stmts))
        }
        StepKind::Filter => {
            let p = step.args.remove(0);
            PreparedStep::Filter(Function::of(p, inline_ok, fresh, &mut st.pre_stmts))
        }
        StepKind::FilterMap => {
            let f = step.args.remove(0);
            let some_con = some_ctor(lang, step.elem_out_ty.as_ref()).expect("checked");
            PreparedStep::FilterMap {
                func: Function::of(f, inline_ok, fresh, &mut st.pre_stmts),
                some_con,
                out_elem_ty: step.elem_out_ty.clone(),
            }
        }
        StepKind::Take => {
            st.has_short_circuit = true;
            let n_expr = hoist_non_atom(step.args.remove(0), fresh, &mut st.pre_stmts);
            let rem_var = fresh_name(fresh);
            st.state_vars.push(Stmt::Var {
                name: rem_var.clone(),
                ty: tys.int.clone(),
                value: n_expr,
            });
            st.rem_vars.push(rem_var.clone());
            PreparedStep::Take { rem_var }
        }
        StepKind::FoldLeft => {
            let f = step.args.remove(0);
            let init = step.args.remove(0);
            let func = Function2::of(f, inline_ok, fresh, &mut st.pre_stmts);
            let init_ty = step.out_ty.clone().or_else(|| init.ty.clone());
            let init_val = hoist_non_atom(init, fresh, &mut st.pre_stmts);
            let acc_var = fresh_name(fresh);
            st.state_vars.push(Stmt::Var {
                name: acc_var.clone(),
                ty: init_ty.clone(),
                value: init_val,
            });
            st.result_var = Some((acc_var.clone(), init_ty.clone()));
            PreparedStep::FoldLeft {
                func,
                acc_var,
                acc_ty: init_ty,
            }
        }
        StepKind::Length => {
            let count_var = fresh_name(fresh);
            st.state_vars.push(Stmt::Var {
                name: count_var.clone(),
                ty: tys.int.clone(),
                value: tys.int_expr(0, step.span),
            });
            st.result_var = Some((count_var.clone(), tys.int.clone()));
            PreparedStep::Length { count_var }
        }
        StepKind::Sum => prepare_sum_step(step, fresh, lang, tys, st),
        StepKind::All => {
            st.has_short_circuit = true;
            let pred = Function::of(step.args.remove(0), inline_ok, fresh, &mut st.pre_stmts);
            let acc_var = fresh_name(fresh);
            st.state_vars.push(Stmt::Var {
                name: acc_var.clone(),
                ty: tys.bool_ty.clone(),
                value: tys.bool_expr(true, step.span),
            });
            st.result_var = Some((acc_var.clone(), tys.bool_ty.clone()));
            PreparedStep::All { pred, acc_var }
        }
        StepKind::Any => {
            st.has_short_circuit = true;
            let pred = Function::of(step.args.remove(0), inline_ok, fresh, &mut st.pre_stmts);
            let acc_var = fresh_name(fresh);
            st.state_vars.push(Stmt::Var {
                name: acc_var.clone(),
                ty: tys.bool_ty.clone(),
                value: tys.bool_expr(false, step.span),
            });
            st.result_var = Some((acc_var.clone(), tys.bool_ty.clone()));
            PreparedStep::Any { pred, acc_var }
        }
        StepKind::CountBy => {
            let pred = Function::of(step.args.remove(0), inline_ok, fresh, &mut st.pre_stmts);
            let count_var = fresh_name(fresh);
            st.state_vars.push(Stmt::Var {
                name: count_var.clone(),
                ty: tys.int.clone(),
                value: tys.int_expr(0, step.span),
            });
            st.result_var = Some((count_var.clone(), tys.int.clone()));
            PreparedStep::CountBy { pred, count_var }
        }
    }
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
    let tys = ChainTypes::from_lang(lang, out_ty.is_some());
    let inline_ok = match &producer {
        Producer::Gen(g) => {
            matches!(&g.kind, ExprKind::Generate { body, .. } if yields(body) == 1)
        }
        _ => true,
    };

    let mut st = PrepState {
        pre_stmts: Vec::new(),
        state_vars: Vec::new(),
        rem_vars: Vec::new(),
        has_short_circuit: false,
        result_var: None,
    };
    let mut prepared: Vec<PreparedStep> = steps
        .into_iter()
        .rev()
        .map(|step| prepare_step(step, inline_ok, fresh, lang, &tys, &mut st))
        .collect();
    prepared.reverse();

    let done_var = st
        .has_short_circuit
        .then(|| init_done_var(&st.rem_vars, span, fresh, &tys, &mut st.state_vars));
    let ctx = DriverCtx {
        prepared: &prepared,
        done_var: done_var.as_deref(),
        has_take: !st.rem_vars.is_empty(),
        is_scalar: st.result_var.is_some(),
        out_ty: &out_ty,
        span,
        tys: &tys,
        lang,
    };
    let driver = match producer {
        Producer::Range { start, until } => {
            emit_range_driver(*start, *until, &ctx, fresh, &mut st.pre_stmts)
        }
        Producer::Other(src) => emit_other_driver(src, &ctx, fresh, &mut st.pre_stmts),
        Producer::Gen(gen_expr) => emit_gen_driver(gen_expr, &ctx, fresh),
    };

    let mut all_stmts = st.pre_stmts;
    all_stmts.extend(st.state_vars);
    match st.result_var {
        Some((rv, rty)) => {
            all_stmts.push(Stmt::Expr(driver));
            let tail = Expr::with_ty(ExprKind::Var(rv), span, rty.or_else(|| out_ty.clone()));
            Expr::with_ty(ExprKind::Block(all_stmts, Box::new(tail)), span, out_ty)
        }
        None if all_stmts.is_empty() => driver,
        None => Expr::with_ty(ExprKind::Block(all_stmts, Box::new(driver)), span, out_ty),
    }
}
