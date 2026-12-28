//! Functions lowered as one code that takes every argument at once. A curried
//! call builds a closure for each argument but the last, so a function marked
//! `@no_alloc`, and the functions it calls, are lowered this way too.

use std::collections::{BTreeMap, HashMap};
use std::mem;

use flick_ir::{Dict, Foreign};

use crate::ir::memory::{
    CodeId, DebugFunctionKind, Local, MemorySpan, Name, NoAllocCode, Operation,
};
use crate::ir::{BinOp, Expr, ExprKind, IrType, ItemKind, Lit, Module, Param, Pat};
use crate::numeric::Num;
use crate::source::Span;

use super::code_builder::{Code, Saturation, SpannedFunction};
use super::helpers::abstract_params;
use super::{Env, Lower, LowerError, param_hint};

#[derive(Default)]
pub(super) struct Direct {
    /// The functions marked `@no_alloc`, with the place of the attribute.
    demands: HashMap<Name, Span>,
    codes: BTreeMap<Name, CodeId>,
    pending: Vec<Name>,
    /// Whether the code being lowered calls the functions it knows directly.
    active: bool,
}

impl Direct {
    pub(super) fn new(modules: &[&Module]) -> Self {
        let demands = modules.iter().flat_map(|module| {
            (module.exports.no_alloc.iter())
                .map(|demand| (Name::new(&module.name, &demand.item), demand.span))
        });
        Self {
            demands: demands.collect(),
            ..Self::default()
        }
    }

    pub(super) fn demands(&self, name: &Name) -> bool {
        self.demands.contains_key(name)
    }

    pub(super) const fn active(&self) -> bool {
        self.active
    }

    pub(super) fn next(&mut self) -> Option<Name> {
        self.pending.pop()
    }
}

impl<'a> Lower<'a> {
    /// Lowers what was asked for, and what that asks for in turn.
    pub(super) fn pending(&mut self) -> Result<(), LowerError> {
        loop {
            if let Some((name, span)) = self.pending_globals.pop_front() {
                self.global(&name, span)?;
            } else if let Some(name) = self.direct.next() {
                self.direct_body(&name)?;
            } else {
                return Ok(());
            }
        }
    }

    /// The curried form of the marked function `name`: it hands its arguments
    /// to the code that is checked.
    pub(super) fn curried_entry(
        &mut self,
        name: &Name,
        dicts: &[String],
        body: &Expr,
        block: &mut Code,
    ) -> Result<Local, LowerError> {
        let Some((params, _)) = parameters(body) else {
            let why = "the function is the value of an expression, not one with parameters";
            return Err(LowerError::NoAlloc {
                why,
                span: body.span,
            });
        };
        let at = |kind| Expr::new(kind, body.span);
        let mut call = at(ExprKind::Global {
            module: name.module.clone(),
            name: name.name.clone(),
            type_args: Vec::new(),
        });
        if !dicts.is_empty() {
            let given = dicts.iter().cloned().map(Dict::Given).collect();
            call = at(ExprKind::Dicts(Box::new(call), given));
        }
        let mut outer = Vec::with_capacity(params.len());
        for (index, param) in params.iter().enumerate() {
            let argument = match &param.pat {
                Pat::Bind(name) => name.clone(),
                _ => format!("$argument{index}"),
            };
            call = at(ExprKind::App {
                func: Box::new(call),
                arg: Box::new(at(ExprKind::Local(argument.clone()))),
                stage: param.stage,
                arg_first: false,
            });
            outer.push(Param {
                pat: Pat::Bind(argument),
                stage: param.stage,
                ty: param.ty.clone(),
                binder_types: Vec::new(),
            });
        }
        let mut entry = at(ExprKind::Lambda {
            params: outer,
            body: Box::new(call),
        });
        if !dicts.is_empty() {
            entry = at(ExprKind::Abstract(dicts.to_vec(), Box::new(entry)));
        }
        let outside = mem::replace(&mut self.direct.active, true);
        let result = self.expr(&entry, &Env::new(), block);
        self.direct.active = outside;
        result
    }

    /// Lowers the code [`Self::direct_code`] promised for the function `name`.
    pub(super) fn direct_body(&mut self, name: &Name) -> Result<(), LowerError> {
        let (dicts, function) = self.function(name).expect("a promised function");
        let span = function.span;
        let (params, raw_body) = parameters(function).expect("a promised function");
        let fused_body = self.maybe_fuse_list(name, raw_body);
        let body = fused_body.as_ref().unwrap_or(raw_body);
        let given = abstract_params(dicts);
        let locals: Vec<Local> = (0..given.len() + params.len())
            .map(|index| u32::try_from(index).map_err(|_| LowerError::Limit(span)))
            .collect::<Result<_, _>>()?;
        let mut function = Code::new(locals.clone());
        let mut env = Env::new();
        let mut hints = BTreeMap::new();
        let saved_owner = self.enter_debug_owner(name, false);
        let saved_ranks = mem::take(&mut self.higher_rank_locals);
        let fallback = (self.aggregates).is_fallback_function(&name.module, &name.name);
        let outer_fallback = mem::replace(&mut self.current_in_fallback, fallback);
        let outside = mem::replace(&mut self.direct.active, true);
        let lowered = (given.iter().chain(params).zip(&locals))
            .try_for_each(|(param, &local)| {
                hints.extend(param_hint(param, local));
                self.bind_param(param, local, &mut env, &mut function, span)
            })
            .and_then(|()| self.function_body(body, &env, function, span));
        self.direct.active = outside;
        self.current_in_fallback = outer_fallback;
        self.higher_rank_locals = saved_ranks;
        let code = self.direct.codes[name];
        let finished = lowered.and_then(|body| {
            let params = locals;
            self.finish_with_hints(code, &SpannedFunction { params, body }, &hints)
        });
        self.mark_function(code, DebugFunctionKind::Entry, Some(span), body.ty.clone());
        self.leave_debug_owner(saved_owner);
        finished
    }

    /// Calls the function `expr` applies to all its arguments without a
    /// closure on the way, where the code being lowered asks for that.
    pub(super) fn direct_call(
        &mut self,
        expr: &Expr,
        env: &Env,
        block: &mut Code,
        span: Span,
    ) -> Result<Option<Local>, LowerError> {
        if !self.direct.active {
            return Ok(None);
        }
        let (mut head, mut applied) = (expr, 0);
        while let ExprKind::App { func, .. } = &head.kind {
            head = func;
            applied += 1;
        }
        let mut given = 0;
        if let ExprKind::Dicts(inner, dicts) = &head.kind {
            head = inner;
            given = dicts.len();
        }
        let name = match &head.kind {
            ExprKind::Global { module, name, .. } => Name::new(module, name),
            // the method of an instance that needs no other
            ExprKind::Method { dict, name, .. } => match dict {
                Dict::Instance {
                    module,
                    name: instance,
                    args,
                } if args.is_empty() => Name::new(module, &format!("instance {instance}.{name}")),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        if let Some((dicts, function)) = self.function(&name) {
            let arity = parameters(function).map(|(params, _)| (dicts.len(), params.len()));
            if arity != Some((given, applied)) {
                return Ok(None);
            }
            let code = self.direct_code(&name, function.span)?;
            let mut args = Vec::with_capacity(given + applied);
            self.spine_arguments(expr, env, block, &mut args)?;
            return block.emit(Operation::Call { code, args }, span).map(Some);
        }
        match self.sources.get(&name).map(|item| &item.kind) {
            Some(ItemKind::Foreign(value))
                if given == 0 && value.dicts == 0 && !takes_big_number(value) =>
            {
                let mut args = Vec::with_capacity(applied);
                self.spine_arguments(expr, env, block, &mut args)?;
                block.saturation = Some(Saturation::Waiting(args));
                let function = self.foreign(value, &name, span, block)?;
                match block.saturation.take() {
                    Some(Saturation::Waiting(args)) => (args.into_iter())
                        .try_fold(function, |function, argument| {
                            block.emit(Operation::Apply { function, argument }, span)
                        })
                        .map(Some),
                    Some(Saturation::Done(result)) if result == function => Ok(Some(result)),
                    _ => {
                        let why = "this call builds the function it applies";
                        Err(LowerError::NoAlloc { why, span })
                    }
                }
            }
            _ => Ok(None),
        }
    }

    /// What the global `name`, or the method `instance I.m`, is written as, with
    /// the dictionaries it takes.
    fn function(&self, name: &Name) -> Option<(&'a [String], &'a Expr)> {
        if let Some(item) = self.sources.get(name) {
            return match &item.kind {
                ItemKind::Value { dicts, body, .. } => Some((dicts, body)),
                _ => None,
            };
        }
        let (instance, method) = name.name.rsplit_once('.')?;
        let item = self.sources.get(&Name::new(&name.module, instance))?;
        let ItemKind::Instance { methods, .. } = &item.kind else {
            return None;
        };
        let (_, body) = methods.iter().find(|(name, _)| name == method)?;
        Some((&[], body))
    }

    /// The code that takes the dictionaries and parameters of `name` together.
    fn direct_code(&mut self, name: &Name, span: Span) -> Result<CodeId, LowerError> {
        if let Some(&code) = self.direct.codes.get(name) {
            return Ok(code);
        }
        let code = self.reserve(span)?;
        self.direct.codes.insert(name.clone(), code);
        self.direct.pending.push(name.clone());
        if let Some(place) = self.direct.demands.get(name) {
            self.program.no_alloc.push(NoAllocCode {
                code,
                name: name.clone(),
                span: MemorySpan {
                    file: place.file.index(),
                    start: place.start,
                    end: place.end,
                },
            });
        }
        Ok(code)
    }

    /// The dictionaries and arguments of a call, evaluated in its order.
    fn spine_arguments(
        &mut self,
        expr: &Expr,
        env: &Env,
        block: &mut Code,
        args: &mut Vec<Local>,
    ) -> Result<(), LowerError> {
        match &expr.kind {
            ExprKind::App {
                func,
                arg,
                arg_first,
                ..
            } => {
                let first = match arg_first {
                    true => Some(self.expr(arg, env, block)?),
                    false => None,
                };
                self.spine_arguments(func, env, block, args)?;
                args.push(match first {
                    Some(argument) => argument,
                    None => self.expr(arg, env, block)?,
                });
            }
            ExprKind::Dicts(_, dicts) => {
                for dict in dicts {
                    args.push(self.dictionary(dict, env, block, expr.span)?);
                }
            }
            _ => {}
        }
        Ok(())
    }
}

/// Whether a host operation may get a `BigInt`, which the VM hands over in a
/// copy. Without types any may.
fn takes_big_number(value: &Foreign) -> bool {
    let mut ty = value.ty.as_deref();
    while let Some(IrType::Fun { param, result, .. }) = ty {
        if is_prelude(param, &["BigInt"]) {
            return true;
        }
        ty = Some(result);
    }
    ty.is_none()
}

fn is_prelude(ty: &IrType, names: &[&str]) -> bool {
    matches!(ty, IrType::Named { module, name, args }
        if module == "Prelude" && args.is_empty() && names.contains(&name.as_str()))
}

/// All the parameters of a function, also where each has a `fun` of its own,
/// and what it does with them.
fn parameters(function: &Expr) -> Option<(Vec<&Param>, &Expr)> {
    let (mut taken, mut rest) = (Vec::new(), function);
    while let ExprKind::Lambda { params, body } = &rest.kind {
        taken.extend(params);
        rest = body;
    }
    (!taken.is_empty()).then_some((taken, rest))
}

pub(super) fn is_float(expr: &Expr) -> bool {
    let floats = |num: &Num| matches!(num, Num::Float | Num::Float32);
    match &expr.kind {
        ExprKind::Lit(Lit::Float(_) | Lit::Float32(_)) => true,
        ExprKind::Binary(BinOp::Arith(_, num), ..) | ExprKind::Neg(num, _) => floats(num),
        _ => (expr.ty.as_deref()).is_some_and(|ty| is_prelude(ty, &["Float", "Float32"])),
    }
}

/// `==` or `!=` of two floats without the structural comparison behind them.
/// `NaN` equals itself there, unlike under `===`.
pub(super) fn float_equality(
    op: BinOp,
    left: Local,
    right: Local,
    block: &mut Code,
    span: Span,
) -> Result<Local, LowerError> {
    let mut binary = |op, left, right| block.emit(Operation::Binary { op, left, right }, span);
    let same = binary(BinOp::Same, left, right)?;
    let left_nan = binary(BinOp::NotSame, left, left)?;
    let right_nan = binary(BinOp::NotSame, right, right)?;
    let nan = binary(BinOp::And, left_nan, right_nan)?;
    let equal = binary(BinOp::Or, same, nan)?;
    match op {
        BinOp::Eq => Ok(equal),
        _ => block.emit(Operation::Not(equal), span),
    }
}
