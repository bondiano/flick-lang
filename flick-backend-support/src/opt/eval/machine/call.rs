//! Global lookup, dictionary application, and class method dispatch.

#[cfg(feature = "typed-ir")]
use std::collections::BTreeMap;
use std::ptr;
use std::rc::Rc;

use flick_ir::{Dict, Expr, ExprKind, Lang, TypeRef};

use super::apply::is_builtin_method;
use super::generate::shown_list_element;
use super::structural::shows_structure;
use super::{Control, FrameKind, Machine};
use crate::opt::eval::StopReason;
use crate::opt::eval::value::{
    CLOSURE_BYTES, Callable, Copying, DictValue, Env, SLOT_BYTES, Value, empty_dicts, empty_values,
    find_field, rc_str,
};
#[cfg(feature = "typed-ir")]
use crate::opt::types::{has_free_type_var, match_type};

#[cfg(feature = "typed-ir")]
fn def_env_for_global<'a>(
    caller_env: &Env<'a>,
    type_params: &[String],
    type_args: &[TypeRef],
    body: &Expr,
    site_ty: Option<&TypeRef>,
) -> Env<'a> {
    let pairs = if !type_params.is_empty() && type_params.len() == type_args.len() {
        caller_env.compose_types(type_params, type_args)
    } else if let (Some(template), Some(expected)) = (&body.ty, site_ty)
        && has_free_type_var(template)
    {
        let concrete = caller_env.instantiate_type(expected);
        let mut subst = BTreeMap::new();
        match_type(template, &concrete, &mut subst);
        subst.into_iter().collect()
    } else {
        Vec::new()
    };
    Env::for_def(pairs)
}

#[cfg(not(feature = "typed-ir"))]
fn def_env_for_global<'a>(
    _caller_env: &Env<'a>,
    _type_params: &[String],
    _type_args: &[TypeRef],
    _body: &Expr,
    _site_ty: Option<&TypeRef>,
) -> Env<'a> {
    Env::for_def()
}

#[cfg(feature = "typed-ir")]
fn def_env_for_method<'a>(body: &Expr, expected: Option<&TypeRef>) -> Env<'a> {
    let pairs = if let (Some(template), Some(concrete)) = (&body.ty, expected)
        && has_free_type_var(template)
    {
        let mut subst = BTreeMap::new();
        match_type(template, concrete, &mut subst);
        subst.into_iter().collect()
    } else {
        Vec::new()
    };
    Env::for_def(pairs)
}

#[cfg(not(feature = "typed-ir"))]
fn def_env_for_method<'a>(_body: &Expr, _expected: Option<&TypeRef>) -> Env<'a> {
    Env::for_def()
}

impl<'a> Machine<'a, '_> {
    pub(super) fn step_global(
        &mut self,
        site: &'a Expr,
        module: &'a str,
        name: &'a str,
        type_args: &'a [TypeRef],
        caller_env: &Env<'a>,
    ) -> Result<Control<'a>, StopReason> {
        if self.lang.is(Lang::FloatInfinity, module, name) {
            return Ok(Control::Return(Value::Float(f64::INFINITY)));
        }
        if self.lang.is(Lang::FloatNan, module, name) {
            return Ok(Control::Return(Value::Float(f64::NAN)));
        }
        if let Some((type_params, dicts, body, copying)) = self.defs.value(module, name)
            && dicts.is_empty()
        {
            let site_ty = site.ty.as_ref();
            let env = def_env_for_global(caller_env, type_params, type_args, body, site_ty);
            if let (ExprKind::Lambda { params, body }, []) = (&body.kind, type_params) {
                self.budget.charge_bytes(CLOSURE_BYTES)?;
                let function = Callable::Closure {
                    env,
                    dict_params: &[],
                    params,
                    body,
                    rec_group: &[],
                    copying,
                    named: Some(site),
                };
                return Ok(Control::Return(Value::Callable(Rc::new(function))));
            }
            return self.enter_global(body, env, copying);
        }
        if let Some(arity) = self.primitives.arity(module, name, self.lang) {
            return self.make_primitive(module, name, arity, empty_dicts());
        }
        Ok(Control::Return(Value::OpaqueGlobal))
    }

    pub(super) fn enter_global(
        &mut self,
        body: &'a Expr,
        env: Env<'a>,
        copying: Copying,
    ) -> Result<Control<'a>, StopReason> {
        if let ExprKind::Lambda { params, body } = &body.kind {
            return self.make_closure(env, &[], params, body, copying);
        }
        if self.active_globals.iter().any(|&p| ptr::eq(p, body)) {
            return Err(StopReason::StepBudget);
        }
        self.push_frame(
            FrameKind::LeaveGlobal {
                prev_copying: self.copying,
            },
            Env::default(),
        )?;
        self.copying = copying;
        self.active_globals.push(body);
        self.record_body_enter(body);
        Ok(Control::Eval { expr: body, env })
    }

    pub(super) fn step_dicts(
        &mut self,
        inner: &'a Expr,
        dicts: &'a [Dict],
        outer_ty: Option<&TypeRef>,
        env: Env<'a>,
    ) -> Result<Control<'a>, StopReason> {
        let vec_bytes = u32::try_from(dicts.len())
            .unwrap_or(u32::MAX)
            .saturating_mul(SLOT_BYTES);
        self.budget.charge_bytes(vec_bytes)?;
        let mut resolved = Vec::new();
        for d in dicts {
            resolved.push(self.resolve_dict(d, &env, 0)?);
        }
        match &inner.kind {
            ExprKind::Con(ctor) if ctor.dicts == resolved.len() => {
                self.budget.charge_bytes(SLOT_BYTES)?;
                Ok(Control::Return(Value::Con {
                    ctor: Rc::new(ctor.clone()),
                    args: empty_values(),
                    dicts: Rc::new(resolved),
                }))
            }
            ExprKind::Global {
                module,
                name,
                type_args,
            } => {
                if let Some((type_params, dict_params, body, copying)) =
                    self.defs.value(module, name)
                    && dict_params.len() == resolved.len()
                {
                    let site_ty = inner.ty.as_ref().or(outer_ty);
                    let base_env = def_env_for_global(&env, type_params, type_args, body, site_ty);
                    let next_env =
                        self.bind_dict_params(&base_env, &[], dict_params, &resolved, 0)?;
                    return self.enter_global(body, next_env, copying);
                }
                if let Some(arity) = self.primitives.arity(module, name, self.lang) {
                    return self.make_primitive(module, name, arity, Rc::new(resolved));
                }
                Err(StopReason::UnknownOp)
            }
            _ => {
                self.push_frame(
                    FrameKind::ApplyDicts {
                        dicts: Rc::new(resolved),
                    },
                    Env::default(),
                )?;
                Ok(Control::Eval { expr: inner, env })
            }
        }
    }

    pub(super) fn step_method(
        &mut self,
        dict: &'a Dict,
        method: &'a str,
        site_ty: Option<&TypeRef>,
        env: &Env<'a>,
    ) -> Result<Control<'a>, StopReason> {
        let resolved = self.resolve_dict(dict, env, 0)?;
        #[cfg(feature = "typed-ir")]
        let expected = site_ty.map(|t| env.instantiate_type(t));
        #[cfg(not(feature = "typed-ir"))]
        let expected: Option<TypeRef> = {
            let _ = site_ty;
            None
        };
        self.enter_method(resolved, method, expected.as_ref(), 0)
    }

    pub(super) fn enter_method(
        &mut self,
        dict: DictValue<'a>,
        method: &'a str,
        expected: Option<&TypeRef>,
        depth: usize,
    ) -> Result<Control<'a>, StopReason> {
        self.budget.check_depth(self.frames.len() + depth)?;
        match dict {
            DictValue::Record(fields) => {
                let scan_steps = u32::try_from(fields.len()).unwrap_or(u32::MAX);
                self.budget.charge_steps(scan_steps)?;
                let val = find_field(&fields, method).ok_or(StopReason::UnknownOp)?;
                Ok(Control::Return(val.clone()))
            }
            DictValue::Super { dict: inner, class } => {
                match self.resolve_super_step(&inner, &class, depth + 1) {
                    Ok(super_dict) => self.enter_method(super_dict, method, expected, depth + 1),
                    Err(StopReason::UnknownOp) => {
                        self.eval_value_super_for_method(&inner, class, method, expected)
                    }
                    Err(reason) => Err(reason),
                }
            }
            DictValue::Value { module, name } => {
                self.eval_value_dict_for_method(&module, &name, method, expected)
            }
            DictValue::Structural { class, fields } => {
                if !shows_structure(&class, method, self.lang) {
                    return Err(StopReason::UnknownOp);
                }
                let bytes =
                    CLOSURE_BYTES.saturating_add(u32::try_from(method.len()).unwrap_or(u32::MAX));
                self.budget.charge_bytes(bytes)?;
                Ok(Control::Return(Value::Callable(Rc::new(
                    Callable::Method {
                        dict: DictValue::Structural { class, fields },
                        name: rc_str(method),
                        args: empty_values(),
                    },
                ))))
            }
            DictValue::Instance {
                module,
                name: instance,
                args,
            } => {
                if is_builtin_method(&module, &instance, args.is_empty(), method, self.lang)
                    || shown_list_element(&module, &instance, &args, method, self.lang).is_some()
                {
                    let bytes = CLOSURE_BYTES
                        .saturating_add(u32::try_from(method.len()).unwrap_or(u32::MAX));
                    self.budget.charge_bytes(bytes)?;
                    return Ok(Control::Return(Value::Callable(Rc::new(
                        Callable::Method {
                            dict: DictValue::Instance {
                                module,
                                name: instance,
                                args,
                            },
                            name: rc_str(method),
                            args: empty_values(),
                        },
                    ))));
                }
                let Some((context, body, copying)) = self.defs.method(&module, &instance, method)
                else {
                    return Err(StopReason::UnknownOp);
                };
                if matches!(body.kind, ExprKind::Abstract(..)) || context.len() != args.len() {
                    return Err(StopReason::UnknownOp);
                }
                let base_bytes = u32::try_from(context.len())
                    .unwrap_or(u32::MAX)
                    .saturating_mul(SLOT_BYTES);
                let base_env = def_env_for_method(body, expected);
                let next_env = self.bind_dict_params(&base_env, &[], context, &args, base_bytes)?;
                if let ExprKind::Lambda { params, body } = &body.kind {
                    return self.make_closure(next_env, &[], params, body, copying);
                }
                self.enter_call_boundary(copying)?;
                self.record_body_enter(body);
                Ok(Control::Eval {
                    expr: body,
                    env: next_env,
                })
            }
        }
    }
}
