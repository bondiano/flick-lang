//! A signed function that forwards the rows of a callback can be checked at
//! the pure calling convention too. Keep the two sets of facts separate:
//! the same source range can be a runtime application in one and a direct
//! call in the other. The public scheme is always the general one.

use std::collections::HashSet;

use super::{Checker, K, Namespace, State, Type};
use crate::resolve::specializations::fresh_name;
use crate::syntax::attr::{SpecializeMode, no_alloc, optimize_mode};
use crate::syntax::cst::Node;
use crate::types::kinds::Kind;
use crate::types::pure_impls::collapse_repeated_capture;
use crate::types::ty::{ArrowStage, Effects};
use crate::types::{Range, StaticContext, Typing};
use flick_ir::OptimizeMode;

impl Checker<'_> {
    /// Register the candidates before checking callers (including callers in
    /// the same module). Built-in interface-only checking needs them as well.
    pub(super) fn collect_automatic_impls(&mut self) {
        let explicit: HashSet<_> = self
            .typing
            .pure_impls
            .iter()
            .map(|(name, _)| name.clone())
            .collect();
        let excluded = self.specialization_exclusions();
        for item in &self.top.items {
            let ([name], Some((scheme, _))) = (&item.names[..], &item.scheme) else {
                continue;
            };
            if item.decl.kind != K::LetDecl
                || item.group.is_some()
                || !item.function
                || self.typing.specializations.contains_key(&item.decl.range())
                || explicit.contains(name)
                || excluded.contains(&item.decl.range())
                || item.decl.nodes().any(|n| n.kind == K::NativeOverride)
                || !has_effect_parameters(scheme)
            {
                continue;
            }
            let Some(pure) = pure_scheme(&self.exported(scheme)) else {
                continue;
            };
            let helper = fresh_name(name, SpecializeMode::Pure, |n| self.top.declares(n));
            let entity = self.env.entity(Namespace::Value, &helper);
            self.env.set_value(entity, self.live_scheme(&pure));
            self.typing
                .automatic
                .get_or_insert_with(Box::default)
                .specializations
                .insert(item.decl.range(), helper.clone());
            self.typing
                .pure_impls
                .push((name.clone(), vec![(helper, pure)]));
        }
    }

    fn specialization_exclusions(&self) -> HashSet<Range> {
        let mut excluded = HashSet::new();
        if !self.text.contains("@optimize") && !self.text.contains("@no_alloc") {
            return excluded;
        }
        let mut skip = false;
        for node in self.root.into_iter().flat_map(Node::nodes) {
            match node.kind {
                K::Attribute => {
                    skip |= matches!(optimize_mode(node, self.text), Some(Ok(OptimizeMode::None)))
                        || no_alloc(node, self.text).is_some();
                }
                K::Signature => {}
                _ => {
                    if skip && node.kind == K::LetDecl {
                        excluded.insert(node.range());
                    }
                    skip = false;
                }
            }
        }
        excluded
    }

    /// The ordinary pass has already checked every source definition. Only
    /// the selected bodies are revisited, with the original scopes and source
    /// locations, and the same row, constraint and ownership solvers.
    pub(in crate::types) fn check_automatic_impls(
        &mut self,
        typing: &mut Typing,
        context: StaticContext<'_>,
    ) {
        let Some(mut pure) = typing.automatic.take() else {
            return;
        };
        pure.pure_impls.clone_from(&typing.pure_impls);
        pure.declarations.clone_from(&typing.declarations);
        pure.abis.clone_from(&typing.abis);
        pure.passes.clone_from(&typing.passes);
        pure.suspended.clone_from(&typing.suspended);
        // Instance names and coercion indices belong to the module. Both
        // versions must refer to the same dictionaries, emitted just once.
        pure.take_instances_from(typing);
        self.typing = *pure;
        for index in 0..self.top.items.len() {
            let item = &mut self.top.items[index];
            let Some(helper) = self.typing.specializations.get(&item.decl.range()) else {
                continue;
            };
            let name = &item.names[0];
            let marks = &mut self.typing.function_marks;
            for (n, hint) in &typing.function_marks.inline {
                if n == name {
                    marks.inline.push((helper.clone(), *hint));
                }
            }
            for (n, mode) in &typing.function_marks.optimize {
                if n == name {
                    marks.optimize.push((helper.clone(), *mode));
                }
            }
            let entity = self.env.entity(Namespace::Value, helper);
            let scheme = self
                .env
                .value(&entity)
                .expect("registered pure scheme")
                .clone();
            item.scheme = Some((scheme, true));
            item.state = State::Waiting;
            self.check_item(index);
        }
        self.check_local_passes();
        self.func_ref_dictionaries();
        let mut pure = Box::new(self.finish_typing_with(context));
        typing.take_instances_from(&mut pure);
        typing.automatic = Some(pure);
    }
}

fn has_effect_parameters(scheme: &Type) -> bool {
    matches!(scheme, Type::Forall { vars, .. } if vars.iter().any(|v|
        matches!(v.kind, Kind::ServiceRow | Kind::ErrorRow)))
}

/// Specialize only rows shared by the final application and a callback.
/// An unrelated row in a task, a constraint or a nested quantifier is not
/// evidence that a call can use the pure convention.
fn pure_scheme(scheme: &Type) -> Option<Type> {
    let Type::Forall {
        vars,
        constraints,
        body,
    } = scheme
    else {
        return None;
    };
    let mut args = Vec::new();
    let mut arrow = body.as_ref();
    let effects = loop {
        match arrow {
            Type::Captured { ty, .. } | Type::Bounded { ty, .. } => arrow = ty,
            Type::Fun {
                param,
                effects,
                result,
                ..
            } => {
                args.push(param.as_ref());
                if let Some(e) = effects {
                    break e;
                }
                arrow = result;
            }
            _ => return None,
        }
    };
    let rows = [&effects.services, &effects.errors];
    if effects.sync
        || effects.direct
        || effects.provides.is_some()
        || !rows
            .iter()
            .all(|row| matches!(row, Type::Var(_)) || **row == Type::empty_row())
        || !args
            .iter()
            .any(|p| p.contains(&mut |t| same_rows(t, effects)))
    {
        return None;
    }
    let bound = |name: &str| rows.iter().any(|r| matches!(r, Type::Var(n) if n == name));
    let residual = |ty: &Type| {
        ty.contains(&mut |t| match t {
            Type::Var(n) => bound(n),
            Type::Forall { vars, .. } => vars.iter().any(|v| bound(&v.name)),
            _ => false,
        })
    };
    let keep: Vec<_> = vars.iter().filter(|v| !bound(&v.name)).cloned().collect();
    if keep.len() == vars.len() || constraints.iter().any(residual) {
        return None;
    }
    let pure = specialize_arrows(body, effects);
    if residual(&pure) {
        return None;
    }
    if keep.is_empty() && constraints.is_empty() {
        return Some(pure);
    }
    Some(Type::Forall {
        vars: keep,
        constraints: constraints.clone(),
        body: Box::new(pure),
    })
}

fn same_rows(ty: &Type, rows: &Effects) -> bool {
    matches!(ty, Type::Fun { effects: Some(e), .. }
        if e.services == rows.services && e.errors == rows.errors
        && !e.sync && !e.direct && e.provides.is_none())
}

fn specialize_arrows(ty: &Type, rows: &Effects) -> Type {
    let mut specialized = ty.map_children(&mut |t| specialize_arrows(t, rows));
    if same_rows(ty, rows)
        && let Type::Fun { effects, stage, .. } = &mut specialized
    {
        *effects = None;
        *stage = ArrowStage::Pure;
    }
    if matches!(ty, Type::Captured { .. }) && ty.contains(&mut |t| same_rows(t, rows)) {
        collapse_repeated_capture(&mut specialized);
    }
    specialized
}
