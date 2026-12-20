//! Dictionary stage coercions for variance-matched instances and givens.
//!
//! When a class instance or given matches a wanted constraint by parameter
//! variance (for example `instance RunTick (Unit ->{Tick} Int)` solving
//! `RunTick (Unit -> Int)`, or `instance Default (Box (Unit -> Int))` solving
//! `Default (Box (Unit ->{Tick} Int))`), the underlying dictionary's methods
//! may expect or return a different IR stage (`Stage::Pure` vs
//! `Stage::Runtime`). This module detects such stage mismatches via
//! [`Checker::plan_lift`] and records a synthetic [`DictCoercion`] instance
//! lowered in `ir::lower`.

use std::collections::HashSet;
use std::mem;

use super::{Dict, split};
use crate::iface::{Entity, Namespace};
use crate::types::Checker;
use crate::types::ty::Type;
use crate::types::typing::{DataLift, passes_dictionary};

/// One method of a stage-coerced synthetic dictionary instance.
#[derive(Debug, Clone)]
pub struct CoercedMethod {
    pub name: String,
    pub own_dicts: Vec<String>,
    pub lift: Option<DataLift>,
    pub source_ty: Type,
    pub target_ty: Type,
    #[cfg(not(target_arch = "wasm32"))]
    pub source_ir: Option<flick_ir::TypeRef>,
    #[cfg(not(target_arch = "wasm32"))]
    pub target_ir: Option<flick_ir::TypeRef>,
}

/// Synthetic dictionary instance wrapping a variance-matched `source_dict`
/// whose methods or superclasses cross a `Pure <-> Runtime` stage boundary.
#[derive(Debug, Clone)]
pub struct DictCoercion {
    pub name: String,
    pub class: (String, String),
    pub context: Vec<String>,
    pub source_dict: Dict,
    pub supers: Vec<(String, Dict)>,
    pub methods: Vec<CoercedMethod>,
}

impl Checker<'_> {
    /// Coerces a solved dictionary outcome in place without adding stack locals
    /// to the recursive `solve_instances` frame.
    #[inline(never)]
    pub(super) fn coerce_outcome(
        &mut self,
        head: &Type,
        subst: &[(String, Type)],
        wanted_head: &Type,
        out: &mut super::solve::Outcome,
    ) {
        if let super::solve::Outcome::Solved(dict) = out {
            let src = self.canon(&head.substitute(subst));
            let moved = mem::replace(dict, Dict::Error);
            *dict = self.coerce_dict_if_needed(&src, wanted_head, moved);
        }
    }

    /// Wraps `dict` (which implements `source_head`) in a synthetic coerced
    /// dictionary if any method or superclass of `wanted_head` requires a
    /// `Pure <-> Runtime` stage or data lift relative to `source_head`.
    #[inline(never)]
    #[allow(clippy::too_many_lines)]
    pub(super) fn coerce_dict_if_needed(
        &mut self,
        source_head: &Type,
        wanted_head: &Type,
        dict: Dict,
    ) -> Dict {
        if matches!(dict, Dict::Error) || source_head == wanted_head {
            return dict;
        }
        let Some(((class_mod, class_name), source_args)) = split(source_head) else {
            return dict;
        };
        let Some(((w_mod, w_name), wanted_args)) = split(wanted_head) else {
            return dict;
        };
        if class_mod != w_mod || class_name != w_name {
            return dict;
        }
        let Some(info) = self.class_info(class_mod, class_name) else {
            return dict;
        };
        if info.params.len() != source_args.len() || info.params.len() != wanted_args.len() {
            return dict;
        }
        let src_subst: Vec<(String, Type)> = info
            .params
            .iter()
            .cloned()
            .zip(source_args.into_iter().cloned())
            .collect();
        let dst_subst: Vec<(String, Type)> = info
            .params
            .iter()
            .cloned()
            .zip(wanted_args.into_iter().cloned())
            .collect();

        let is_open = dict_has_free_local(&dict, &HashSet::new());
        let (context, args, base_dict) = if is_open {
            (
                vec!["$src".to_owned()],
                vec![dict],
                Dict::Given("$src".to_owned()),
            )
        } else {
            (Vec::new(), Vec::new(), dict)
        };

        let mut any_changed = false;
        let mut supers = Vec::with_capacity(info.supers.len());
        for sup in &info.supers {
            let src_sup = self.canon(&sup.substitute(&src_subst));
            let dst_sup = self.canon(&sup.substitute(&dst_subst));
            let Some(((_, sup_name), _)) = split(&dst_sup) else {
                continue;
            };
            let raw_sup = Dict::Super {
                dict: Box::new(base_dict.clone()),
                class: sup_name.to_owned(),
            };
            let coerced_sup = self.coerce_dict_if_needed(&src_sup, &dst_sup, raw_sup.clone());
            any_changed |= coerced_sup != raw_sup;
            supers.push((sup_name.to_owned(), coerced_sup));
        }

        let mut methods = Vec::with_capacity(info.methods.len());
        for method in &info.methods {
            let entity = Entity {
                module: class_mod.to_owned(),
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
            let src_ty = self.zonk(&body.substitute(&src_subst));
            let dst_ty = self.zonk(&body.substitute(&dst_subst));
            let lift = self.plan_lift(&src_ty, &dst_ty);
            any_changed |= lift.is_some();
            let own_dicts: Vec<String> = own_constraints
                .iter()
                .map(|c| self.canon(&c.substitute(&dst_subst)))
                .filter(passes_dictionary)
                .map(|c| self.show_exact(&c))
                .collect();
            methods.push(CoercedMethod {
                name: method.clone(),
                own_dicts,
                lift,
                source_ty: src_ty,
                target_ty: dst_ty,
                #[cfg(not(target_arch = "wasm32"))]
                source_ir: None,
                #[cfg(not(target_arch = "wasm32"))]
                target_ir: None,
            });
        }

        if !any_changed {
            return if is_open {
                args.into_iter().next().expect("open dict arg")
            } else {
                base_dict
            };
        }

        if self.classes.ground_class_trace.is_some() {
            self.classes.ground_trace_tainted = true;
        }

        let class_pair = (class_mod.to_owned(), class_name.to_owned());
        if let Some(existing) = self.typing.dict_coercions.iter().find(|c| {
            c.class == class_pair
                && c.context == context
                && c.source_dict == base_dict
                && c.supers == supers
                && c.methods.len() == methods.len()
                && c.methods.iter().zip(&methods).all(|(a, b)| {
                    a.name == b.name && a.lift == b.lift && a.own_dicts == b.own_dicts
                })
        }) {
            return Dict::Instance {
                module: self.env.module.clone(),
                name: existing.name.clone(),
                args,
            };
        }

        let name = format!("$coerce_{class_name}_{}", self.typing.dict_coercions.len());
        self.typing.dict_coercions.push(DictCoercion {
            name: name.clone(),
            class: class_pair,
            context,
            source_dict: base_dict,
            supers,
            methods,
        });
        Dict::Instance {
            module: self.env.module.clone(),
            name,
            args,
        }
    }
}

fn dict_has_free_local(dict: &Dict, bound: &HashSet<&str>) -> bool {
    match dict {
        Dict::Given(name) => !bound.contains(name.as_str()),
        Dict::Field(_) | Dict::Opened { .. } => true,
        Dict::Instance { args, .. } | Dict::Structural { fields: args, .. } => {
            args.iter().any(|d| dict_has_free_local(d, bound))
        }
        Dict::Super { dict, .. } => dict_has_free_local(dict, bound),
        Dict::Apply { func, args } => {
            dict_has_free_local(func, bound) || args.iter().any(|d| dict_has_free_local(d, bound))
        }
        Dict::Lambda { params, body } => {
            let mut next = bound.clone();
            for p in params {
                next.insert(p.as_str());
            }
            dict_has_free_local(body, &next)
        }
        Dict::Value { .. } | Dict::Primitive { .. } | Dict::Site { .. } | Dict::Error => false,
    }
}
