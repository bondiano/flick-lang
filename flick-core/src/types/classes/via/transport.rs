//! Method-level role safety and transport planning for `deriving ... via ...`.

use super::{ViaDirection, ViaMethod, ViaPending, ViaTransport};
use crate::diagnostics::codes;
use crate::iface::{Entity, Namespace};
use crate::syntax::fields::FieldMode;
use crate::types::Checker;
use crate::types::classes::declare::Declared;
use crate::types::lang::{self, Lang};
use crate::types::local_storage::slot_parts;
use crate::types::ty::{Row, Type, fun_stage};
use crate::types::typing::{Constructor, passes_dictionary};

impl Checker<'_> {
    /// Checks and builds transport plans for every method of the derived class.
    pub(super) fn plan_via_methods(
        &mut self,
        d: &Declared<'_>,
        via: &ViaPending,
    ) -> Option<Vec<ViaMethod>> {
        let info = self.class_info(&via.class_module, &via.class_name)?;
        let [class_param] = info.params.as_slice() else {
            return None;
        };
        let shown_strategy = self.show(&via.strategy);
        let mut methods = Vec::with_capacity(info.methods.len());
        let mut ok = true;
        for method in &info.methods {
            let entity = Entity {
                module: via.class_module.clone(),
                namespace: Namespace::Value,
                name: method.clone(),
            };
            let Some(scheme) = self.env.value(&entity).cloned() else {
                continue;
            };
            let (own_constraints, body) = match &scheme {
                Type::Forall {
                    constraints, body, ..
                } => (constraints.get(1..).unwrap_or_default(), body.as_ref()),
                body => (&[][..], body),
            };
            // Reject method-own constraints that depend on the class parameter
            // (passing a dictionary for `T` where `S` expects one is unsound).
            if let Some(bad) = own_constraints
                .iter()
                .find(|c| mentions_var(&self.canon_via_ty(c), class_param))
            {
                let shown_c = self.show(bad);
                self.error(
                    codes::C013,
                    d.span,
                    format!(
                        "cannot derive `{}` via `{shown_strategy}`: method `{method}` has constraint `{shown_c}` mentioning `{class_param}`, which cannot be transported across wrappers",
                        d.instance.name
                    ),
                );
                ok = false;
                continue;
            }
            let own_dicts: Vec<String> = own_constraints
                .iter()
                .filter(|c| passes_dictionary(c))
                .map(|c| self.show_exact(&self.canon(c)))
                .collect();
            let expanded = self.canon_via_ty(body);
            match self.plan_transport(&expanded, class_param, ViaDirection::FromStrategy) {
                Ok(transport) => methods.push(ViaMethod {
                    name: method.clone(),
                    own_dicts,
                    transport,
                }),
                Err(why) => {
                    self.error(
                        codes::C013,
                        d.span,
                        format!(
                            "cannot derive `{}` via `{shown_strategy}`: method `{method}` {why}",
                            d.instance.name
                        ),
                    );
                    ok = false;
                }
            }
        }
        ok.then_some(methods)
    }

    /// Recursively builds a role-safe [`ViaTransport`] for `ty` (already
    /// expanded through transparent aliases) with respect to `class_param`.
    fn plan_transport(
        &self,
        ty: &Type,
        class_param: &str,
        dir: ViaDirection,
    ) -> Result<ViaTransport, String> {
        if !mentions_var(ty, class_param) {
            return Ok(ViaTransport::Identity);
        }
        match ty {
            Type::Var(v) if v == class_param => Ok(ViaTransport::Coerce(dir)),
            Type::Captured { ty: inner, .. } | Type::Bounded { ty: inner, .. } => {
                self.plan_transport(inner, class_param, dir)
            }
            Type::Fun {
                param,
                effects,
                stage,
                result,
                ..
            } => {
                if let Some(eff) = effects
                    && (mentions_var(&eff.services, class_param)
                        || mentions_var(&eff.errors, class_param))
                {
                    return Err(format!(
                        "uses `{class_param}` in effect row of `{}`",
                        self.show(ty)
                    ));
                }
                let stage = fun_stage(effects.as_deref(), *stage);
                let param_plan = self.plan_transport(param, class_param, dir.flip())?;
                let result_plan = self.plan_transport(result, class_param, dir)?;
                if matches!(param_plan, ViaTransport::Identity)
                    && matches!(result_plan, ViaTransport::Identity)
                {
                    Ok(ViaTransport::Identity)
                } else {
                    Ok(ViaTransport::Fun {
                        stage,
                        param: Box::new(param_plan),
                        result: Box::new(result_plan),
                    })
                }
            }
            Type::Tuple(items) => {
                let mut plans = Vec::with_capacity(items.len());
                for item in items {
                    plans.push(self.plan_transport(item, class_param, dir)?);
                }
                if plans.iter().all(|p| matches!(p, ViaTransport::Identity)) {
                    Ok(ViaTransport::Identity)
                } else {
                    Ok(ViaTransport::Tuple(plans))
                }
            }
            Type::Record(row) => self.plan_record_transport(ty, row, class_param, dir),
            Type::Forall {
                vars,
                constraints,
                body,
            } => {
                if vars.iter().any(|v| v.name == class_param) {
                    return Ok(ViaTransport::Identity);
                }
                if constraints
                    .iter()
                    .any(|c| mentions_var(c, class_param) || passes_dictionary(c))
                {
                    return Err(format!(
                        "mentions `{class_param}` under constrained quantified type `{}`",
                        self.show(ty)
                    ));
                }
                self.plan_transport(body, class_param, dir)
            }
            Type::App { .. } | Type::Con { .. } => self.plan_app_transport(ty, class_param, dir),
            _ => Err(format!(
                "uses `{class_param}` in unsupported position `{}`",
                self.show(ty)
            )),
        }
    }

    fn plan_record_transport(
        &self,
        ty: &Type,
        row: &Row,
        class_param: &str,
        dir: ViaDirection,
    ) -> Result<ViaTransport, String> {
        if row.tail.is_some() {
            return Err(format!(
                "mentions `{class_param}` inside open record `{}`",
                self.show(ty)
            ));
        }
        let mut fields: Vec<(String, &Type)> = Vec::with_capacity(row.entries.len());
        for (elem, slot) in &row.entries {
            let (mode, field_ty) = slot_parts(slot);
            if mode != FieldMode::Plain {
                return Err(format!(
                    "mentions `{class_param}` inside mutable or atomic record `{}`",
                    self.show(ty)
                ));
            }
            fields.push((elem.to_string(), field_ty));
        }
        flick_ir::sort_by_utf16(&mut fields, |f| f.0.as_str());
        let mut plans = Vec::with_capacity(fields.len());
        for (label, field_ty) in fields {
            let plan = self.plan_transport(field_ty, class_param, dir)?;
            plans.push((label, plan));
        }
        if plans
            .iter()
            .all(|(_, p)| matches!(p, ViaTransport::Identity))
        {
            Ok(ViaTransport::Identity)
        } else {
            Ok(ViaTransport::Record(plans))
        }
    }

    fn plan_app_transport(
        &self,
        ty: &Type,
        class_param: &str,
        dir: ViaDirection,
    ) -> Result<ViaTransport, String> {
        let (head, args) = ty.spine();
        if head.is_lang(Lang::Option) && args.len() == 1 {
            let inner = self.plan_transport(args[0], class_param, dir)?;
            if matches!(inner, ViaTransport::Identity) {
                return Ok(ViaTransport::Identity);
            }
            let none = self.prelude_ctor(Lang::None, Lang::Option, 0);
            let some = self.prelude_ctor(Lang::Some, Lang::Option, 1);
            return Ok(ViaTransport::Option {
                none,
                some,
                inner: Box::new(inner),
            });
        }
        if head.is_lang(Lang::Result) && args.len() == 2 {
            let err = self.plan_transport(args[0], class_param, dir)?;
            let ok = self.plan_transport(args[1], class_param, dir)?;
            if matches!(err, ViaTransport::Identity) && matches!(ok, ViaTransport::Identity) {
                return Ok(ViaTransport::Identity);
            }
            let err_ctor = self.prelude_ctor(Lang::Err, Lang::Result, 1);
            let ok_ctor = self.prelude_ctor(Lang::Ok, Lang::Result, 1);
            return Ok(ViaTransport::Result {
                err_ctor,
                ok_ctor,
                err: Box::new(err),
                ok: Box::new(ok),
            });
        }
        Err(format!(
            "uses `{class_param}` inside `{}`, which cannot be safely transported across wrappers",
            self.show(ty)
        ))
    }

    fn prelude_ctor(&self, ctor: Lang, ty: Lang, arity: usize) -> Constructor {
        let ctor_item = lang::item(ctor);
        let ty_item = lang::item(ty);
        Constructor {
            module: ctor_item.module.clone(),
            ty: ty_item.name.clone(),
            name: ctor_item.name.clone(),
            arity,
            rep: self
                .env
                .constructor_rep(&ctor_item.module, &ty_item.name, &ctor_item.name),
            dicts: 0,
            fields: Vec::new(),
            type_args: Vec::new(),
        }
    }
}

/// Whether `var` occurs free in `ty` (respecting shadowing by inner `forall`
/// binders).
fn mentions_var(ty: &Type, var: &str) -> bool {
    match ty {
        Type::Var(v) => v == var,
        Type::Con { .. } | Type::Symbol(_) | Type::Meta(_) | Type::Skolem(_) | Type::Error => false,
        Type::App { head, arg } => mentions_var(head, var) || mentions_var(arg, var),
        Type::Fun {
            param,
            effects,
            result,
            ..
        } => {
            mentions_var(param, var)
                || mentions_var(result, var)
                || effects
                    .as_ref()
                    .is_some_and(|e| mentions_var(&e.services, var) || mentions_var(&e.errors, var))
        }
        Type::Erased(inner) => mentions_var(inner, var),
        Type::Tuple(items) => items.iter().any(|t| mentions_var(t, var)),
        Type::Record(row) | Type::Row(row) => {
            row.entries.iter().any(|(_, t)| mentions_var(t, var))
                || row.tail.as_deref().is_some_and(|t| mentions_var(t, var))
        }
        Type::Union(a, b) => mentions_var(a, var) || mentions_var(b, var),
        Type::Without { row, .. } => mentions_var(row, var),
        Type::Captured { ty, .. } | Type::Bounded { ty, .. } => mentions_var(ty, var),
        Type::Forall {
            vars,
            constraints,
            body,
        } => {
            if vars.iter().any(|v| v.name == var) {
                return false;
            }
            constraints.iter().any(|c| mentions_var(c, var)) || mentions_var(body, var)
        }
        Type::Exists { contract, body, .. } => {
            mentions_var(contract, var) || mentions_var(body, var)
        }
        Type::Index(_) => ty.contains(&mut |t| matches!(t, Type::Var(v) if v == var)),
    }
}
