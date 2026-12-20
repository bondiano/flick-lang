//! `retention owner`: what a foreign function keeps until the owner of a region
//! closes may hold only what outlives that owner. A signature with one region
//! gets the constraints that say so; any other has to write them.

use std::slice;

use super::mentions;
use crate::diagnostics::codes;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::classes::args_of;
use crate::types::kinds::Kind;
use crate::types::lang::{self, Lang};
use crate::types::ty::{Binder, Type};

impl Checker<'_> {
    /// What a foreign function keeps until an owner closes may hold only what
    /// outlives that owner: a capture row of a parameter that nothing after
    /// its last parameter shows needs `Fiber.Outlives`.
    pub(super) fn owner_retention(&mut self, scheme: &Type, body: &Type, span: Span) {
        if !owner_classes_loaded() {
            self.error(
                codes::F010,
                span,
                "`retention owner` needs `Fiber.Outlives` and `Fiber.Provided` of the std package, which this build does not load",
            );
            return;
        }
        let Type::Forall {
            vars, constraints, ..
        } = scheme
        else {
            return;
        };
        let outlived = constrained(constraints, Lang::Outlives);
        let kept = self.kept_rows(vars, &outlived, body);
        let unprovided = self.unprovided_rows(vars, constraints, &outlived, body);
        let detached = constrained(constraints, Lang::Detached);
        let undetached = constrained(constraints, Lang::Provided)
            .into_iter()
            .find(|row| !detached.contains(row));
        if let Some(row) = unprovided.first() {
            self.error(
                codes::F002,
                span,
                format!(
                    "with `retention owner` the foreign function keeps work that uses the services `{0}` until its owner closes, so its signature needs `Fiber.Provided {0} s` for the owner's region `s`",
                    row.name
                ),
            );
        }
        if let Some(row) = undetached {
            self.error(
                codes::F002,
                span,
                format!(
                    "with `retention owner` the foreign function keeps work that uses the services `{row}` until its owner closes, so its signature needs `Detached {row}`"
                ),
            );
        }
        if let Some(row) = kept.first() {
            self.error(
                codes::F002,
                span,
                format!(
                    "with `retention owner` the foreign function keeps what `{0}` holds until its owner closes, so its signature needs `Fiber.Outlives {0} s` for the owner's region `s`",
                    row.name
                ),
            );
        }
    }

    /// `scheme` of the foreign declaration `decl` with what `retention owner`
    /// says of its one region: what a capture row keeps outlives it, and what
    /// kept work uses is provided and detached. With other than one region the
    /// signature has to say which.
    pub(in crate::types) fn with_owner_constraints(
        &self,
        decl: &Node,
        group: Option<&Node>,
        scheme: Type,
    ) -> Type {
        if !owner_classes_loaded() {
            return scheme;
        }
        let Type::Forall {
            vars,
            mut constraints,
            body,
        } = scheme
        else {
            return scheme;
        };
        let mut regions = vars.iter().filter(|v| matches!(v.kind, Kind::Region));
        if let (Some(region), None, true) = (
            regions.next(),
            regions.next(),
            keeps_for_owner_in(decl, group, self.text),
        ) {
            let region = Type::Var(region.name.clone());
            let needs = |class, row: &str| {
                Type::apps(
                    Type::lang(class),
                    [Type::Var(row.to_owned()), region.clone()],
                )
            };
            let mut outlived = constrained(&constraints, Lang::Outlives);
            for row in self.kept_rows(&vars, &outlived, &body) {
                constraints.push(needs(Lang::Outlives, &row.name));
                outlived.push(row.name.clone());
            }
            for row in self.unprovided_rows(&vars, &constraints, &outlived, &body) {
                constraints.push(needs(Lang::Provided, &row.name));
            }
            let detached = constrained(&constraints, Lang::Detached);
            for row in constrained(&constraints, Lang::Provided) {
                if !detached.contains(&row) {
                    constraints.push(Type::app(Type::lang(Lang::Detached), Type::Var(row)));
                }
            }
        }
        Type::Forall {
            vars,
            constraints,
            body,
        }
    }

    /// The capture rows `body` keeps past its result and no constraint says
    /// outlive the owner: what follows the last parameter that holds such a
    /// row does not show it.
    fn kept_rows<'b>(
        &self,
        vars: &'b [Binder],
        outlived: &[String],
        body: &Type,
    ) -> Vec<&'b Binder> {
        // a later stage holds what the result shows, though a signature
        // leaves it out
        let body = &self.held_stages(body);
        (vars.iter())
            .filter(|v| {
                let name = slice::from_ref(&v.name);
                if !matches!(v.kind, Kind::CaptureRow) || outlived.contains(&v.name) {
                    return false;
                }
                let (mut rest, mut after) = (body.clone(), None);
                while let Type::Fun { param, result, .. } = self.whnf_captured(&rest).0 {
                    if mentions(&param, name) {
                        after = Some((*result).clone());
                    }
                    rest = *result;
                }
                after.is_some_and(|after| !mentions(&after, name))
            })
            .collect()
    }

    /// The service rows of kept work no constraint says are provided: work
    /// kept until the owner closes runs with the caller's services, which must
    /// outlive the owner too (`docs/formal/runtime.md#a-provide-service-outlives-the-release-of-its-layer`).
    fn unprovided_rows<'b>(
        &self,
        vars: &'b [Binder],
        constraints: &[Type],
        outlived: &[String],
        body: &Type,
    ) -> Vec<&'b Binder> {
        let provided = constrained(constraints, Lang::Provided);
        let held = self.params_of(body);
        (vars.iter())
            .filter(|v| {
                matches!(v.kind, Kind::ServiceRow)
                    && !provided.contains(&v.name)
                    && held
                        .iter()
                        .any(|p| mentions(p, outlived) && mentions(p, slice::from_ref(&v.name)))
            })
            .collect()
    }
}

/// Whether the classes `retention owner` constrains with are loaded: they
/// are std's, which a build of the core modules alone does not have.
fn owner_classes_loaded() -> bool {
    lang::module_of(Lang::Outlives).is_some() && lang::module_of(Lang::Provided).is_some()
}

/// Whether `decl` (or its enclosing `ForeignGroup`) sets `retention owner`
/// after accounting for entry-level overrides and `no retention`.
pub fn keeps_for_owner_in(decl: &Node, group: Option<&Node>, text: &str) -> bool {
    if !matches!(decl.kind, K::ForeignDecl | K::ForeignEntry) {
        return false;
    }
    let meta_retention = |owner: &Node| -> Option<Option<&str>> {
        let mut found = None;
        for item in owner
            .nodes()
            .filter(|n| n.kind == K::ForeignMeta)
            .flat_map(Node::nodes)
        {
            let Some(name) = item.child_tokens().find(|t| t.kind == K::Ident) else {
                continue;
            };
            let word = name.text(text);
            if word == "retention" {
                let value = item.nodes().next().map(|n| {
                    let (s, e) = n.range();
                    text[s as usize..e as usize].trim()
                });
                found = Some(value);
            } else if word == "no"
                && item.nodes().next().is_some_and(|n| {
                    let (s, e) = n.range();
                    text[s as usize..e as usize].trim() == "retention"
                })
            {
                found = Some(None);
            }
        }
        found
    };
    if let Some(entry_ret) = meta_retention(decl) {
        return entry_ret == Some("owner");
    }
    group.and_then(meta_retention) == Some(Some("owner"))
}

/// Whether `decl` is a foreign declaration that says `retention owner`.
pub fn keeps_for_owner(decl: &Node, text: &str) -> bool {
    keeps_for_owner_in(decl, None, text)
}

/// The variables `class` constrains first in `constraints`.
fn constrained(constraints: &[Type], class: Lang) -> Vec<String> {
    (constraints.iter())
        .filter_map(|c| match args_of(c, class)?.first()? {
            Type::Var(v) => Some(v.clone()),
            _ => None,
        })
        .collect()
}
