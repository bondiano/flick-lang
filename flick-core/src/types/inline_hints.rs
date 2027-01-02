//! `@inline`, `@optimize` and `@no_alloc` before a top-level function. An attribute before
//! the signature or the `let` belongs to the one function they declare, so a
//! function takes at most one of each, and only a Flick function with a body
//! takes one. Malformed attributes and those outside the top level, as before
//! a module or an import, are syntax errors and are skipped here.

use flick_ir::{InlineHint, OptimizeMode};

use super::Checker;
use super::bindings::let_parts;
use super::toplevel::next_non_attr;
use crate::diagnostics::{Diagnostic, codes};
use crate::iface::Namespace;
use crate::source::FileId;
use crate::syntax::attr::{inline_hint, no_alloc, optimize_mode};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::lex;

/// An attribute that belongs to one Flick function with a body.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum FunctionAttribute {
    Inline,
    Optimize,
    NoAlloc,
}

impl FunctionAttribute {
    /// Whether `node` is this attribute, written correctly.
    fn is(self, node: &Node, text: &str) -> bool {
        match self {
            Self::Inline => inline_hint(node, text).is_some_and(|hint| hint.is_ok()),
            Self::Optimize => optimize_mode(node, text).is_some_and(|mode| mode.is_ok()),
            Self::NoAlloc => no_alloc(node, text).is_some_and(|condition| condition.is_ok()),
        }
    }
}

impl Checker<'_> {
    /// Reports a second `attribute` of one top-level function and one before a
    /// declaration that is no function, and keeps the first of each function.
    pub(super) fn check_function_attribute(
        &mut self,
        attribute: FunctionAttribute,
        decls: &[&Node],
    ) {
        let mut pending: Vec<&Node> = Vec::new();
        for (i, &decl) in decls.iter().enumerate() {
            match decl.kind {
                K::Attribute => {
                    if attribute.is(decl, self.text)
                        && self.directly_before(decl, decls.get(i + 1).copied())
                    {
                        pending.push(decl);
                    }
                }
                // a hint before the signature waits for the definition below it
                K::Signature => {
                    if !next_non_attr(decls, i).is_some_and(|next| self.pairs(decl, next)) {
                        pending.clear();
                    }
                }
                K::LetDecl => {
                    if pending.is_empty() {
                        continue;
                    }
                    let name = let_parts(decl, self.text).name.map(|name| {
                        self.typing
                            .specializations
                            .get(&decl.range())
                            .cloned()
                            .unwrap_or(name)
                    });
                    match name {
                        Some(name) if self.is_function_value(&name) => match attribute {
                            FunctionAttribute::Inline => {
                                self.repeated_hints(&pending, &name);
                                self.record_hint(pending[0], name);
                            }
                            FunctionAttribute::Optimize => self.record_optimize(&pending, name),
                            FunctionAttribute::NoAlloc => self.demand_no_alloc(&pending, name),
                        },
                        Some(name) => {
                            self.misplaced_attribute(
                                attribute,
                                &pending,
                                &format!(": `{name}` is no function"),
                            );
                        }
                        None => self.misplaced_attribute(
                            attribute,
                            &pending,
                            ", not a destructuring `let`",
                        ),
                    }
                    pending.clear();
                }
                K::RecGroup => {
                    self.misplaced_attribute(
                        attribute,
                        &pending,
                        ": put it before one function of the `rec` group",
                    );
                    pending.clear();
                    let members: Vec<&Node> = decl
                        .nodes()
                        .filter(|n| n.kind == K::Members)
                        .flat_map(Node::nodes)
                        .collect();
                    self.check_function_attribute(attribute, &members);
                }
                K::ForeignGroup => {
                    self.misplaced_attribute(attribute, &pending, ", not a `foreign` declaration");
                    pending.clear();
                    let members: Vec<&Node> = decl
                        .nodes()
                        .filter(|n| n.kind == K::Members)
                        .flat_map(Node::nodes)
                        .collect();
                    self.check_function_attribute(attribute, &members);
                }
                // the parser reports a broken declaration, the syntax check a hint before a module
                K::Error | K::InlineModuleDecl | K::ModuleApplyDecl => pending.clear(),
                kind => {
                    let what = match kind {
                        K::ForeignDecl | K::ForeignEntry => ", not a `foreign` declaration",
                        K::TypeDecl | K::TypeLetDecl => ", not a type",
                        K::ErrorDecl => ", not an error type",
                        K::KindDecl => ", not a kind",
                        K::ClassDecl => ", not a class",
                        K::InstanceDecl | K::DerivingDecl => ", not an instance",
                        K::ServiceDecl => ", not a service",
                        K::ModuleTypeDecl => ", not a module type",
                        _ => ", not this declaration",
                    };
                    self.misplaced_attribute(attribute, &pending, what);
                    pending.clear();
                }
            }
        }
    }

    /// A hint inside a record field or a constructor.
    pub(super) fn function_attribute_on_part(&mut self, parent: K, node: &Node) {
        let what = match parent {
            K::RecordTypeField => ", not a record field",
            K::Variant => ", not a constructor",
            _ => return,
        };
        for attribute in [
            FunctionAttribute::Inline,
            FunctionAttribute::Optimize,
            FunctionAttribute::NoAlloc,
        ] {
            if attribute.is(node, self.text) {
                self.misplaced_attribute(attribute, &[node], what);
            }
        }
    }

    /// Whether only blanks and comments stand between `hint` and `next` in the
    /// source. The checked tree leaves out the module header, imports and
    /// inline modules, so a hint before them would reach the declaration after
    /// them; a plugin's expansion stands where its block was written.
    fn directly_before(&self, hint: &Node, next: Option<&Node>) -> bool {
        let Some(next) = next else {
            return true;
        };
        let (start, end) = (hint.range().1, next.range().0);
        end >= self.generated
            || self
                .text
                .get(start as usize..end as usize)
                .is_some_and(|gap| {
                    lex(gap, FileId::default())
                        .0
                        .iter()
                        .all(|t| t.kind.is_trivia())
                })
    }

    fn is_function_value(&self, name: &str) -> bool {
        let entity = self.env.entity(Namespace::Value, name);
        self.env
            .value(&entity)
            .is_some_and(|t| self.is_function_or_error(t))
    }

    /// Keeps the first hint of a function for the lowering; a second one
    /// is an error already.
    fn record_hint(&mut self, hint: &Node, name: String) {
        if let Some(Ok(argument)) = inline_hint(hint, self.text)
            && let Some(hint) = InlineHint::from_argument(argument)
        {
            self.typing.function_marks.inline.push((name, hint));
        }
    }

    fn record_optimize(&mut self, hints: &[&Node], name: String) {
        let Some((&first, rest)) = hints.split_first() else {
            return;
        };
        for &again in rest {
            let diagnostic = Diagnostic::error(
                codes::T147,
                format!("`{name}` already has `@optimize`: keep one mode"),
                self.span(again),
            )
            .with_related(self.span(first), "the first `@optimize`");
            self.diagnostic(diagnostic);
        }
        let Some(Ok(mode)) = optimize_mode(first, self.text) else {
            return;
        };
        if mode == OptimizeMode::None && self.requests_inlining(&name) {
            self.error(
                codes::T147,
                self.span(first),
                format!("`{name}` cannot combine `@optimize(none)` with a request to inline it"),
            );
        }
        self.typing.function_marks.optimize.push((name, mode));
    }

    pub(super) fn requests_inlining(&self, name: &str) -> bool {
        (self.typing.function_marks.inline.iter())
            .any(|(hinted, hint)| hinted == name && *hint != InlineHint::Never)
    }

    fn misplaced_attribute(&mut self, attribute: FunctionAttribute, nodes: &[&Node], what: &str) {
        let (code, name) = match attribute {
            FunctionAttribute::Inline => (codes::T113, "@inline"),
            FunctionAttribute::Optimize => (codes::T147, "@optimize"),
            FunctionAttribute::NoAlloc => (codes::T144, "@no_alloc"),
        };
        for &node in nodes {
            let message = format!("`{name}` belongs before a Flick function with a body{what}");
            self.error(code, self.span(node), message);
        }
    }

    fn repeated_hints(&mut self, hints: &[&Node], name: &str) {
        let Some((&first, rest)) = hints.split_first() else {
            return;
        };
        let written = |hint: &Node| match inline_hint(hint, self.text) {
            Some(Ok(mode)) if !mode.is_empty() => format!("`@inline {mode}`"),
            _ => "`@inline`".to_owned(),
        };
        let kept = written(first);
        for &hint in rest {
            let again = written(hint);
            let message = if again == kept {
                format!("`{name}` already has {kept}: a function takes one hint")
            } else {
                format!("`{name}` has conflicting hints {kept} and {again}: keep one")
            };
            let diagnostic = Diagnostic::error(codes::T112, message, self.span(hint))
                .with_related(self.span(first), "the first hint");
            self.diagnostic(diagnostic);
        }
    }
}
