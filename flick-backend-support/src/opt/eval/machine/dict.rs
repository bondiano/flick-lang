//! Class dictionary resolution, superclass projection, and named dictionary
//! value evaluation for the CEK machine.

use std::rc::Rc;

use flick_ir::{Dict, Lang};

use super::{Control, FrameKind, Machine};
use crate::opt::eval::StopReason;
use crate::opt::eval::value::{DictValue, Env, SLOT_BYTES, Value, empty_dicts, find_field, rc_str};

impl<'a> Machine<'a, '_> {
    pub(super) fn resolve_dict(
        &mut self,
        dict: &Dict,
        env: &Env<'a>,
        depth: usize,
    ) -> Result<DictValue<'a>, StopReason> {
        self.budget.check_depth(self.frames.len() + depth)?;
        self.budget.charge_steps(1)?;
        match dict {
            Dict::Instance { module, name, args } => {
                let bytes = SLOT_BYTES
                    .saturating_add(
                        u32::try_from(args.len())
                            .unwrap_or(u32::MAX)
                            .saturating_mul(SLOT_BYTES),
                    )
                    .saturating_add(u32::try_from(module.len()).unwrap_or(u32::MAX))
                    .saturating_add(u32::try_from(name.len()).unwrap_or(u32::MAX));
                self.budget.charge_bytes(bytes)?;
                let mut resolved_args = Vec::new();
                for arg in args {
                    resolved_args.push(self.resolve_dict(arg, env, depth + 1)?);
                }
                Ok(DictValue::Instance {
                    module: rc_str(module),
                    name: rc_str(name),
                    args: Rc::new(resolved_args),
                })
            }
            Dict::Structural { class, fields } => {
                let bytes = SLOT_BYTES
                    .saturating_add(
                        u32::try_from(fields.len())
                            .unwrap_or(u32::MAX)
                            .saturating_mul(SLOT_BYTES),
                    )
                    .saturating_add(u32::try_from(class.len()).unwrap_or(u32::MAX));
                self.budget.charge_bytes(bytes)?;
                let mut resolved = Vec::new();
                for field in fields {
                    resolved.push(self.resolve_dict(field, env, depth + 1)?);
                }
                Ok(DictValue::Structural {
                    class: rc_str(class),
                    fields: Rc::new(resolved),
                })
            }
            Dict::Given(name) => env
                .get_dict(name, self.budget)?
                .cloned()
                .ok_or(StopReason::DynamicRead),
            Dict::Value { module, name } => {
                let bytes = SLOT_BYTES
                    .saturating_add(u32::try_from(module.len()).unwrap_or(u32::MAX))
                    .saturating_add(u32::try_from(name.len()).unwrap_or(u32::MAX));
                self.budget.charge_bytes(bytes)?;
                Ok(DictValue::Value {
                    module: rc_str(module),
                    name: rc_str(name),
                })
            }
            Dict::Opened { binder, field } => match env.get(binder, self.budget)? {
                Some(Value::Record(fields)) => {
                    let scan_steps = u32::try_from(fields.len()).unwrap_or(u32::MAX);
                    self.budget.charge_steps(scan_steps)?;
                    match find_field(fields, field) {
                        Some(Value::Dict(d)) => Ok((**d).clone()),
                        Some(_) | None => Err(StopReason::UnsafeContext),
                    }
                }
                Some(_) => Err(StopReason::UnsafeContext),
                None => Err(StopReason::DynamicRead),
            },
            Dict::Field(local) => match env.get(local, self.budget)? {
                Some(Value::Dict(d)) => Ok((**d).clone()),
                Some(_) => Err(StopReason::UnsafeContext),
                None => Err(StopReason::DynamicRead),
            },
            Dict::Super { dict: inner, class } => {
                let resolved = self.resolve_dict(inner, env, depth + 1)?;
                match self.resolve_super_step(&resolved, class, depth + 1) {
                    Ok(super_val) => Ok(super_val),
                    Err(StopReason::UnknownOp) => {
                        let super_bytes = SLOT_BYTES
                            .saturating_add(u32::try_from(class.len()).unwrap_or(u32::MAX));
                        self.budget.charge_bytes(super_bytes)?;
                        Ok(DictValue::Super {
                            dict: Rc::new(resolved),
                            class: rc_str(class),
                        })
                    }
                    Err(reason) => Err(reason),
                }
            }
            _ => Err(StopReason::UnknownOp),
        }
    }

    pub(super) fn resolve_super_step(
        &mut self,
        resolved: &DictValue<'a>,
        class: &str,
        depth: usize,
    ) -> Result<DictValue<'a>, StopReason> {
        self.budget.check_depth(self.frames.len() + depth)?;
        match resolved {
            DictValue::Record(fields) => {
                let scan_steps = u32::try_from(fields.len()).unwrap_or(u32::MAX);
                self.budget.charge_steps(scan_steps)?;
                let (_, val) = fields
                    .iter()
                    .find(|(k, _)| k.strip_prefix('$') == Some(class))
                    .ok_or(StopReason::UnknownOp)?;
                match val {
                    Value::Dict(super_dict) => Ok((**super_dict).clone()),
                    _ => Err(StopReason::UnknownOp),
                }
            }
            DictValue::Instance { module, name, args } => {
                if let Some((context, super_dict)) = self.defs.super_dict(module, name, class)
                    && context.len() == args.len()
                {
                    let base_bytes = u32::try_from(context.len())
                        .unwrap_or(u32::MAX)
                        .saturating_mul(SLOT_BYTES);
                    let next_env =
                        self.bind_dict_params(&Env::default(), &[], context, args, base_bytes)?;
                    return self.resolve_dict(super_dict, &next_env, depth + 1);
                }
                if args.is_empty()
                    && let Some((num_mod, _)) = self.lang.get(Lang::Numeric)
                    && num_mod == &**module
                    && let Some(num_suffix) = name.rsplit(' ').next()
                {
                    let class_short = class.rsplit('.').next().unwrap_or(class);
                    let inst_len = u32::try_from(class_short.len())
                        .unwrap_or(u32::MAX)
                        .saturating_add(1)
                        .saturating_add(u32::try_from(num_suffix.len()).unwrap_or(u32::MAX));
                    let bytes = SLOT_BYTES
                        .saturating_add(u32::try_from(num_mod.len()).unwrap_or(u32::MAX))
                        .saturating_add(inst_len);
                    self.budget.charge_bytes(bytes)?;
                    let mut inst_name =
                        String::with_capacity(class_short.len() + 1 + num_suffix.len());
                    inst_name.push_str(class_short);
                    inst_name.push(' ');
                    inst_name.push_str(num_suffix);
                    return Ok(DictValue::Instance {
                        module: rc_str(num_mod),
                        name: rc_str(&inst_name),
                        args: empty_dicts(),
                    });
                }
                Err(StopReason::UnknownOp)
            }
            DictValue::Super {
                dict: nested,
                class: nested_class,
            } => {
                self.budget.charge_steps(1)?;
                let mid = self.resolve_super_step(nested, nested_class, depth + 1)?;
                self.resolve_super_step(&mid, class, depth + 1)
            }
            DictValue::Structural { .. } | DictValue::Value { .. } => Err(StopReason::UnknownOp),
        }
    }

    pub(super) fn eval_value_dict_for_method(
        &mut self,
        module: &str,
        name: &str,
        method: &'a str,
        expected: Option<&flick_ir::TypeRef>,
    ) -> Result<Control<'a>, StopReason> {
        let Some((_, dicts, body, export_safe)) = self.defs.value(module, name) else {
            return Err(StopReason::UnknownOp);
        };
        if !dicts.is_empty() {
            return Err(StopReason::UnknownOp);
        }
        #[cfg(not(feature = "typed-ir"))]
        let _ = expected;
        self.push_frame(
            FrameKind::DictMethod {
                method,
                #[cfg(feature = "typed-ir")]
                expected: expected.cloned(),
            },
            Env::default(),
        )?;
        #[cfg(feature = "typed-ir")]
        let def_env = Env::for_def(Vec::new());
        #[cfg(not(feature = "typed-ir"))]
        let def_env = Env::for_def();
        self.enter_global(body, def_env, export_safe)
    }

    pub(super) fn eval_value_super_for_method(
        &mut self,
        inner: &DictValue<'a>,
        outer_class: Rc<str>,
        method: &'a str,
        expected: Option<&flick_ir::TypeRef>,
    ) -> Result<Control<'a>, StopReason> {
        let mut classes = vec![outer_class];
        let mut cur = inner;
        loop {
            match cur {
                DictValue::Super { dict, class } => {
                    self.budget.charge_steps(1)?;
                    classes.push(Rc::clone(class));
                    cur = dict;
                }
                DictValue::Value { module, name } => {
                    let Some((_, dicts, body, export_safe)) = self.defs.value(module, name) else {
                        return Err(StopReason::UnknownOp);
                    };
                    if !dicts.is_empty() {
                        return Err(StopReason::UnknownOp);
                    }
                    #[cfg(not(feature = "typed-ir"))]
                    let _ = expected;
                    self.push_frame(
                        FrameKind::DictMethod {
                            method,
                            #[cfg(feature = "typed-ir")]
                            expected: expected.cloned(),
                        },
                        Env::default(),
                    )?;
                    for class in classes {
                        self.push_frame(FrameKind::DictSuper { class }, Env::default())?;
                    }
                    #[cfg(feature = "typed-ir")]
                    let def_env = Env::for_def(Vec::new());
                    #[cfg(not(feature = "typed-ir"))]
                    let def_env = Env::for_def();
                    return self.enter_global(body, def_env, export_safe);
                }
                _ => return Err(StopReason::UnknownOp),
            }
        }
    }
}
