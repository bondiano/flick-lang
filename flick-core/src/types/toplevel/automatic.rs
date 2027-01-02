//! A signed function that forwards the rows of a callback can be checked at
//! the pure calling convention too. Keep the two sets of facts separate:
//! the same source range can be a runtime application in one and a direct
//! call in the other. The public scheme is always the general one.

use std::collections::HashSet;

use super::{Checker, K, Namespace, State, Type};
use crate::diagnostics::codes;
use crate::resolve::specializations::fresh_name;
use crate::syntax::attr::{SpecializeMode, no_alloc, optimize_mode};
use crate::syntax::cst::{Node, native_is_pure};
use crate::types::kinds::Kind;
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
        let mut invalid = Vec::new();
        for item in &self.top.items {
            let decl = item.decl;
            if decl.kind != K::LetDecl {
                continue;
            }
            let overrides = || decl.nodes().filter(|n| n.kind == K::NativeOverride);
            let direct = overrides().find(|n| native_is_pure(n, self.text));
            let ([name], Some((scheme, _))) = (&item.names[..], &item.scheme) else {
                continue;
            };
            let candidate = item.group.is_none()
                && item.function
                && !self.typing.specializations.contains_key(&decl.range())
                && !explicit.contains(name)
                && !excluded.contains(&decl.range());
            let pure = if !candidate {
                None
            } else if direct.is_some() {
                self.projected_specialization(&self.exported(scheme), SpecializeMode::Pure)
            } else if has_effect_parameters(scheme) && overrides().next().is_none() {
                self.automatic_specialization(&self.exported(scheme))
            } else {
                None
            };
            let Some(pure) = pure else {
                if let Some(ov) = direct {
                    invalid.push(self.span(ov));
                }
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
        for span in invalid {
            self.error(codes::S014, span, "`@native pure` needs a signed, non-recursive function with a callback to specialize and no separate pure implementation");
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
            let decl = item.decl;
            item.scheme = Some((scheme, true));
            item.state = State::Waiting;
            self.check_item(index);
            if decl.nodes().any(|n| n.kind == K::NativeOverride) {
                let scheme = self.top.items[index].scheme.clone();
                self.check_native_overrides(decl, scheme.as_ref().map(|(s, _)| s), true);
            }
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
