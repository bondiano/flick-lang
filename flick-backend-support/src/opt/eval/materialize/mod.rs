//! Fallible value-to-IR materialization and call-site profitability decision.
//!
//! Evaluation, materialization, and profitability are kept separate:
//! - a value may be valid inside the evaluator (closure, dictionary, lone-surrogate
//!   UTF-16 string, opaque external constructor) yet decline materialization;
//! - a materialized IR tree may still be declined when it exceeds residual node
//!   or byte growth budgets compared to the original call.

mod closure;
mod cost;
mod subst;

use std::collections::HashSet;
use std::rc::Rc;

use flick_ir::{Constructor, Dict, Expr, ExprKind, Lang, Span, Stage};

use self::closure::{CaptureTarget, can_emit_global, can_name, dict_value_to_ir, prepare_closure};
pub(super) use self::closure::{ClosureContext, contains_callable, global_key};
pub(super) use self::cost::decode_utf16;
pub use self::cost::{ExprCost, check_profitability, expr_cost};
use self::cost::{has_type_var, materialize_scalar};
use self::subst::finish_closure;
use super::defs::join_nul;
use super::value::{Callable, FIELD_BYTES, SLOT_BYTES, Value};
use super::{EvalConfig, StopReason};
use crate::Known;
use crate::opt::inline::WRAPPER;
use crate::opt::walk::size;

/// Result of successfully materializing a [`Value`] into portable Flick IR.
#[derive(Debug, Clone)]
pub struct Materialized {
    pub expr: Expr,
    pub nodes: u32,
    pub bytes: u32,
}

/// Limits enforced before allocating each node/payload during materialization.
#[derive(Debug, Clone, Copy)]
pub struct MaterializeLimits {
    pub max_nodes: u32,
    pub max_bytes: u32,
    pub max_depth: u32,
}

impl MaterializeLimits {
    pub fn from_config(config: &EvalConfig) -> Self {
        MaterializeLimits {
            max_nodes: config.max_materialized_nodes,
            max_bytes: config.max_materialized_bytes,
            max_depth: config.max_frame_depth,
        }
    }
}

/// Encodes an external constructor identity `(module, ty, name)` into a compact
/// NUL-delimited key so visibility checks reuse `HashSet<String>`.
pub(super) fn ctor_key(module: &str, ty: &str, name: &str) -> String {
    join_nul(&[module, ty, name])
}

/// Context telling [`materialize`] which external constructors may be emitted
/// directly in the target module without introducing unexported imports.
pub struct MaterializeContext<'a> {
    pub current_module: &'a str,
    pub lang: &'a Known<'a>,
    /// External constructors already referenced in `current_module`, encoded by [`ctor_key`].
    pub visible_external_ctors: &'a HashSet<String>,
}

impl MaterializeContext<'_> {
    pub(super) fn can_emit_ctor(&self, ctor: &Constructor) -> bool {
        if ctor.module == self.current_module {
            return true;
        }
        if self.lang.is(Lang::Some, &ctor.module, &ctor.name)
            || self.lang.is(Lang::None, &ctor.module, &ctor.name)
            || self.lang.is(Lang::Ok, &ctor.module, &ctor.name)
            || self.lang.is(Lang::Err, &ctor.module, &ctor.name)
        {
            return true;
        }
        self.visible_external_ctors
            .contains(ctor_key(&ctor.module, &ctor.ty, &ctor.name).as_str())
    }
}

enum MatSeqKind {
    Tuple,
    List,
    Con(Rc<Constructor>),
    Method {
        dict: Dict,
        name: String,
    },
    Primitive {
        module: String,
        name: String,
        dicts: Vec<Dict>,
    },
}

enum MatFrame<'a> {
    Seq {
        kind: MatSeqKind,
        done: Vec<Expr>,
        rest: &'a [Value<'a>],
    },
    Record {
        label: &'a str,
        done: Vec<(String, Expr)>,
        rest: &'a [(Rc<str>, Value<'a>)],
    },
    Closure {
        lambda: Box<Expr>,
        done: Vec<(CaptureTarget, Expr)>,
        current_target: CaptureTarget,
        rest_targets: Vec<CaptureTarget>,
        rest_values: Vec<&'a Value<'a>>,
    },
}

pub(super) struct MatAcc {
    nodes: u32,
    bytes: u32,
    limits: MaterializeLimits,
}

impl MatAcc {
    #[inline(never)]
    pub(super) fn charge(&mut self, add_nodes: u32, add_bytes: u32) -> Result<(), StopReason> {
        let next_nodes = self.nodes.saturating_add(add_nodes);
        let next_bytes = self.bytes.saturating_add(add_bytes);
        if next_nodes > self.limits.max_nodes || next_bytes > self.limits.max_bytes {
            return Err(StopReason::ResidualGrowth);
        }
        self.nodes = next_nodes;
        self.bytes = next_bytes;
        Ok(())
    }

    #[inline(never)]
    fn push_frame<'a>(
        &self,
        frames: &mut Vec<MatFrame<'a>>,
        frame: MatFrame<'a>,
    ) -> Result<(), StopReason> {
        if u32::try_from(frames.len()).unwrap_or(u32::MAX) >= self.limits.max_depth {
            return Err(StopReason::FrameDepth);
        }
        frames.push(frame);
        Ok(())
    }
}

fn finish_seq(kind: MatSeqKind, done: Vec<Expr>, span: Span) -> Expr {
    match kind {
        MatSeqKind::Tuple => Expr::new(ExprKind::Tuple(done), span),
        MatSeqKind::List => Expr::new(ExprKind::List(done), span),
        MatSeqKind::Con(ctor) => {
            let mut con = (*ctor).clone();
            if con.fields.iter().any(has_type_var) || con.type_args.iter().any(has_type_var) {
                con.fields.clear();
                con.type_args.clear();
            }
            let built = Expr::new(ExprKind::Con(con), span);
            apply_expr_args(built, done, span)
        }
        MatSeqKind::Method { dict, name } => {
            let head = Expr::new(
                ExprKind::Method {
                    dict,
                    name,
                    type_args: Vec::new(),
                },
                span,
            );
            apply_expr_args(head, done, span)
        }
        MatSeqKind::Primitive {
            module,
            name,
            dicts,
        } => {
            let mut head = Expr::new(
                ExprKind::Global {
                    module,
                    name,
                    type_args: Vec::new(),
                },
                span,
            );
            if !dicts.is_empty() {
                head = Expr::new(ExprKind::Dicts(Box::new(head), dicts), span);
            }
            apply_expr_args(head, done, span)
        }
    }
}

fn apply_expr_args(mut head: Expr, args: Vec<Expr>, span: Span) -> Expr {
    for arg in args {
        head = Expr::new(
            ExprKind::App {
                func: Box::new(head),
                arg: Box::new(arg),
                stage: Stage::Pure,
                arg_first: false,
            },
            span,
        );
    }
    head
}

/// Fallibly materializes `value` into portable IR at `span` using an explicit
/// iterative stack (safe on native and browser WASM).
pub fn materialize(
    value: &Value<'_>,
    span: Span,
    ctx: &MaterializeContext<'_>,
    limits: MaterializeLimits,
) -> Result<Materialized, StopReason> {
    materialize_inner(value, span, ctx, None, limits)
}

/// [`materialize`], additionally materializing residual [`Value::Callable`]
/// closures and their captured environments when `closure_ctx` is provided.
pub(super) fn materialize_with_closures(
    value: &Value<'_>,
    span: Span,
    ctx: &MaterializeContext<'_>,
    closure_ctx: &mut ClosureContext<'_>,
    limits: MaterializeLimits,
) -> Result<Materialized, StopReason> {
    materialize_inner(value, span, ctx, Some(closure_ctx), limits)
}

#[allow(
    clippy::too_many_lines,
    reason = "iterative value-to-IR materialization loop"
)]
fn materialize_inner<'v>(
    value: &'v Value<'v>,
    span: Span,
    ctx: &MaterializeContext<'_>,
    mut closure_ctx: Option<&mut ClosureContext<'_>>,
    limits: MaterializeLimits,
) -> Result<Materialized, StopReason> {
    let mut acc = MatAcc {
        nodes: 0,
        bytes: 0,
        limits,
    };
    let mut frames: Vec<MatFrame<'v>> = Vec::new();
    let mut current: Option<&'v Value<'v>> = Some(value);
    let mut ready: Option<Expr> = None;

    loop {
        if let Some(val) = current.take() {
            if let Some(lit) = materialize_scalar(val, &mut acc)? {
                ready = Some(Expr::new(ExprKind::Lit(lit), span));
                continue;
            }
            let seq = match val {
                Value::Tuple(items) => Some((MatSeqKind::Tuple, items.as_slice(), 1_u32)),
                Value::List(items) => Some((MatSeqKind::List, items.as_slice(), 1_u32)),
                Value::Con { ctor, args, dicts } => {
                    // A bare constructor is a function, as a closure is.
                    let function = args.is_empty() && closure_ctx.is_some();
                    if (args.len() != ctor.arity && !function)
                        || !dicts.is_empty()
                        || ctor.dicts != 0
                        || !ctx.can_emit_ctor(ctor)
                    {
                        return Err(StopReason::Unmaterializable);
                    }
                    let arity = u32::try_from(args.len()).unwrap_or(u32::MAX);
                    // One `Con` node plus one `App` node per argument.
                    Some((
                        MatSeqKind::Con(Rc::clone(ctor)),
                        args.as_slice(),
                        1_u32.saturating_add(arity),
                    ))
                }
                Value::Record(fields) => {
                    let len = u32::try_from(fields.len()).unwrap_or(u32::MAX);
                    let mut field_bytes = len.saturating_mul(FIELD_BYTES);
                    for (label, _) in fields.iter() {
                        field_bytes = field_bytes
                            .saturating_add(u32::try_from(label.len()).unwrap_or(u32::MAX));
                    }
                    acc.charge(1, field_bytes)?;
                    if let Some(((label, first), rest)) = fields.split_first() {
                        acc.push_frame(
                            &mut frames,
                            MatFrame::Record {
                                label,
                                done: Vec::new(),
                                rest,
                            },
                        )?;
                        current = Some(first);
                    } else {
                        ready = Some(Expr::new(ExprKind::Record(Vec::new()), span));
                    }
                    None
                }
                Value::Callable(callable) => {
                    let Some(cctx) = closure_ctx.as_deref_mut() else {
                        return Err(StopReason::Unmaterializable);
                    };
                    match &**callable {
                        // a large function is called, not copied
                        Callable::Closure {
                            named: Some(site),
                            body,
                            ..
                        } if size(body) > WRAPPER && can_name(site, ctx, cctx) => {
                            acc.charge(1, 0)?;
                            let mut function = (*site).clone();
                            function.span = span;
                            ready = Some(function);
                            None
                        }
                        Callable::Closure {
                            env,
                            dict_params,
                            params,
                            body,
                            rec_group,
                            copying,
                            ..
                        } => {
                            let (lambda, mut targets, mut values) = prepare_closure(
                                env,
                                dict_params,
                                params,
                                body,
                                rec_group,
                                *copying,
                                span,
                                ctx,
                                cctx,
                                limits.max_depth,
                            )?;
                            let cost = expr_cost(&lambda);
                            acc.charge(cost.nodes, cost.bytes)?;
                            if targets.is_empty() {
                                ready = Some(lambda);
                            } else {
                                let first_target = targets.remove(0);
                                let first_val = values.remove(0);
                                acc.push_frame(
                                    &mut frames,
                                    MatFrame::Closure {
                                        lambda: Box::new(lambda),
                                        done: Vec::new(),
                                        current_target: first_target,
                                        rest_targets: targets,
                                        rest_values: values,
                                    },
                                )?;
                                current = Some(first_val);
                            }
                            None
                        }
                        Callable::Method { dict, name, args } => {
                            let ir_dict = dict_value_to_ir(dict, ctx, cctx, limits.max_depth)?;
                            let arity = u32::try_from(args.len()).unwrap_or(u32::MAX);
                            Some((
                                MatSeqKind::Method {
                                    dict: ir_dict,
                                    name: (**name).to_owned(),
                                },
                                args.as_slice(),
                                1_u32.saturating_add(arity),
                            ))
                        }
                        Callable::Primitive {
                            module,
                            name,
                            dicts,
                            args,
                            ..
                        } => {
                            if !can_emit_global(
                                module,
                                name,
                                ctx.current_module,
                                cctx.visible_external_globals,
                                cctx.export_generics,
                            ) {
                                return Err(StopReason::Unmaterializable);
                            }
                            let mut ir_dicts = Vec::with_capacity(dicts.len());
                            for d in dicts.iter() {
                                ir_dicts.push(dict_value_to_ir(d, ctx, cctx, limits.max_depth)?);
                            }
                            let extra = u32::from(!ir_dicts.is_empty());
                            let arity = u32::try_from(args.len()).unwrap_or(u32::MAX);
                            Some((
                                MatSeqKind::Primitive {
                                    module: (**module).to_owned(),
                                    name: (**name).to_owned(),
                                    dicts: ir_dicts,
                                },
                                args.as_slice(),
                                1_u32.saturating_add(extra).saturating_add(arity),
                            ))
                        }
                    }
                }
                _ => return Err(StopReason::Unmaterializable),
            };
            if let Some((kind, items, add_nodes)) = seq {
                let len = u32::try_from(items.len()).unwrap_or(u32::MAX);
                acc.charge(add_nodes, len.saturating_mul(SLOT_BYTES))?;
                if let Some((first, rest)) = items.split_first() {
                    acc.push_frame(
                        &mut frames,
                        MatFrame::Seq {
                            kind,
                            done: Vec::new(),
                            rest,
                        },
                    )?;
                    current = Some(first);
                } else {
                    ready = Some(finish_seq(kind, Vec::new(), span));
                }
            }
            continue;
        }

        let Some(expr) = ready.take() else {
            return Err(StopReason::UnsafeContext);
        };
        let Some(frame) = frames.pop() else {
            return Ok(Materialized {
                expr,
                nodes: acc.nodes,
                bytes: acc.bytes,
            });
        };
        match frame {
            MatFrame::Seq {
                kind,
                mut done,
                rest,
            } => {
                done.push(expr);
                if let Some((next, tail)) = rest.split_first() {
                    current = Some(next);
                    frames.push(MatFrame::Seq {
                        kind,
                        done,
                        rest: tail,
                    });
                } else {
                    ready = Some(finish_seq(kind, done, span));
                }
            }
            MatFrame::Record {
                label,
                mut done,
                rest,
            } => {
                done.push((label.to_owned(), expr));
                if let Some(((next_label, next_val), tail)) = rest.split_first() {
                    current = Some(next_val);
                    frames.push(MatFrame::Record {
                        label: next_label,
                        done,
                        rest: tail,
                    });
                } else {
                    ready = Some(Expr::new(ExprKind::Record(done), span));
                }
            }
            MatFrame::Closure {
                lambda,
                mut done,
                current_target,
                mut rest_targets,
                mut rest_values,
            } => {
                done.push((current_target, expr));
                if rest_targets.is_empty() {
                    let preserve_types = closure_ctx
                        .as_deref()
                        .is_some_and(|cctx| cctx.preserve_types);
                    ready = Some(finish_closure(*lambda, span, done, preserve_types));
                } else {
                    let next_target = rest_targets.remove(0);
                    let next_val = rest_values.remove(0);
                    current = Some(next_val);
                    frames.push(MatFrame::Closure {
                        lambda,
                        done,
                        current_target: next_target,
                        rest_targets,
                        rest_values,
                    });
                }
            }
        }
    }
}
