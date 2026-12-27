//! Original declaration facts retained until ordinary inference has finished.

use std::{fmt, mem};

use super::{Checker, ForeignInfo, ForeignMode, Node, Retention, Span, Type, codes};
use crate::diagnostics::Diagnostic;
use crate::iface::Namespace;
use crate::syntax::cst::foreign_specializations;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::literal;
use crate::types::typing::Range;

pub(in crate::types) struct PendingForeign {
    pub(super) decl: Node,
    /// Enclosing `ForeignGroup` when `decl` is a `ForeignEntry`.
    pub(super) group: Option<Node>,
    pub(super) scheme: Type,
    pub(super) info: ForeignInfo,
    pub(super) retention: Option<Retention>,
    pub(super) arity: Vec<(Node, Option<usize>)>,
    pub(super) catch: Vec<(Node, Node, Option<Type>)>,
    pub(super) span: Span,
    pub(super) name: String,
    pub(super) unknown: Option<Diagnostic>,
    /// Set for a selected `@native` override: `(override_range, backend_id, enabled)`.
    pub(super) native_override: Option<(Range, String, bool)>,
}

impl fmt::Debug for PendingForeign {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PendingForeign")
            .field("name", &self.name)
            .field("span", &self.span)
            .finish_non_exhaustive()
    }
}

impl PendingForeign {
    pub(in crate::types) fn diagnostic(&self) -> Diagnostic {
        self.unknown.clone().unwrap_or_else(|| {
            Diagnostic::error(codes::T013, format!(
                "the type of `{}` is not fully known (`_`) and cannot be generalized; give it a signature",
                self.name,
            ), self.span)
        })
    }
}

impl Checker<'_> {
    /// Share the parsed metadata, but finalize each ABI against its own
    /// signature. The attribute's span is the private binding's identity.
    pub(super) fn queue_foreign_bindings(&mut self, pending: PendingForeign) {
        for (attr, _, host) in foreign_specializations(&pending.decl, self.text) {
            let Some(name) = self.typing.specializations.get(&attr.range()) else {
                continue;
            };
            let span = self.span(attr);
            if pending.info.adapter.has_word("reviewed") {
                self.error(codes::S014, span, "a review covers one host symbol. Declare the specialization as a separate `foreign` with its own review");
                continue;
            }
            let inline = pending
                .decl
                .nodes()
                .filter(|n| n.kind == K::ForeignSource)
                .any(|s| {
                    s.child_tokens()
                        .any(|t| t.kind == K::Ident && t.text(self.text) == "inline")
                });
            if inline
                || literal::string_value(host.text(self.text)).is_empty()
                || self
                    .typing
                    .specializations
                    .contains_key(&pending.decl.range())
            {
                self.error(codes::S014, span, "a specialized host symbol needs a general module or global binding and a non-empty name");
                continue;
            }
            let entity = self.env.entity(Namespace::Value, name);
            if let Some(scheme) = self.env.value(&entity) {
                self.typing.pending_foreigns.push(PendingForeign {
                    decl: pending.decl.clone(),
                    group: pending.group.clone(),
                    scheme: scheme.clone(),
                    info: pending.info.clone(),
                    retention: pending.retention,
                    arity: pending.arity.clone(),
                    catch: pending.catch.clone(),
                    name: name.clone(),
                    span,
                    unknown: None,
                    native_override: None,
                });
            }
        }
        self.typing.pending_foreigns.push(pending);
    }

    pub(in crate::types) fn finish_foreigns(&mut self) {
        for pending in mem::take(&mut self.typing.pending_foreigns) {
            let scheme = self.resolved_witness_type(&pending.scheme);
            if self.owner_type_is_pending(&scheme) {
                self.defer_foreign(pending, &scheme);
                continue;
            }
            self.finalized_foreign_info(pending, &scheme);
        }
    }

    pub(super) fn defer_foreign(&mut self, mut pending: PendingForeign, scheme: &Type) {
        let shown = self.show(scheme);
        let diagnostic = Diagnostic::error(
            codes::T013,
            format!(
                "the type of `{}` is not fully known (`{shown}`) and cannot be generalized; give it a signature",
                pending.name,
            ),
            pending.span,
        );
        let diagnostic = self
            .diagnostics
            .iter()
            .find(|existing| existing.code == codes::T013 && existing.span == Some(pending.span))
            .cloned()
            .unwrap_or_else(|| {
                self.diagnostics.push(diagnostic.clone());
                diagnostic
            });
        pending.unknown = Some(diagnostic);
        self.typing.pending_foreigns.push(pending);
    }

    pub(super) fn validate_prepared_meta(
        &mut self,
        pending: &mut PendingForeign,
        mode: ForeignMode,
        body: &Type,
        stages: usize,
    ) {
        pending.info.arity = None;
        for (node, arity) in &pending.arity {
            if arity.is_some_and(|n| n <= stages) {
                pending.info.arity = *arity;
            } else {
                self.report_meta_for_entry(
                    codes::F001,
                    self.span(node),
                    pending.span,
                    format!(
                        "`arity` takes the number of JS arguments, at most the {stages} parameters of the signature"
                    ),
                );
            }
        }
        for (item, mapping, error) in &pending.catch {
            if mode == ForeignMode::Pure {
                pending.info.catch = None;
                self.report_meta_for_entry(
                    codes::F001,
                    self.span(item),
                    pending.span,
                    "a `foreign pure` call cannot throw: `catch` needs another mode".to_owned(),
                );
            } else if let Some(error) = error {
                self.check_catch_mapping(mapping, body, error, pending.span);
            }
        }
    }
}
