//! `@inline`, `@inline always` and `@inline never` before a top-level
//! function. A hint before the signature or the `let` belongs to the one
//! function they declare, so a function takes at most one, and only a Flick
//! function with a body takes one. Malformed hints and hints outside the top
//! level, as before a module or an import, are syntax errors and are skipped
//! here.

use flick_ir::InlineHint;

use super::Checker;
use super::bindings::let_parts;
use super::toplevel::next_non_attr;
use crate::diagnostics::{Diagnostic, codes};
use crate::iface::Namespace;
use crate::source::FileId;
use crate::syntax::attr::inline_hint;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::lex;

const BELONGS: &str = "`@inline` belongs before a Flick function with a body";

impl Checker<'_> {
    /// Reports a second hint of one top-level function (`FLICK-T112`) and a
    /// hint before a declaration that is no function (`FLICK-T113`).
    pub(super) fn check_inline_hints(&mut self, decls: &[&Node]) {
        let mut pending: Vec<&Node> = Vec::new();
        for (i, &decl) in decls.iter().enumerate() {
            match decl.kind {
                K::Attribute => {
                    if inline_hint(decl, self.text).is_some_and(|hint| hint.is_ok())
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
                    match let_parts(decl, self.text).name {
                        Some(name) if self.is_function_value(&name) => {
                            self.repeated_hints(&pending, &name);
                            self.record_hint(pending[0], name);
                        }
                        Some(name) => {
                            self.misplaced_hints(&pending, &format!(": `{name}` is no function"));
                        }
                        None => self.misplaced_hints(&pending, ", not a destructuring `let`"),
                    }
                    pending.clear();
                }
                K::RecGroup => {
                    self.misplaced_hints(
                        &pending,
                        ": put it before one function of the `rec` group",
                    );
                    pending.clear();
                    let members: Vec<&Node> = decl
                        .nodes()
                        .filter(|n| n.kind == K::Members)
                        .flat_map(Node::nodes)
                        .collect();
                    self.check_inline_hints(&members);
                }
                K::ForeignGroup => {
                    self.misplaced_hints(&pending, ", not a `foreign` declaration");
                    pending.clear();
                    let members: Vec<&Node> = decl
                        .nodes()
                        .filter(|n| n.kind == K::Members)
                        .flat_map(Node::nodes)
                        .collect();
                    self.check_inline_hints(&members);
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
                    self.misplaced_hints(&pending, what);
                    pending.clear();
                }
            }
        }
    }

    /// A hint inside a record field or a constructor.
    pub(super) fn inline_on_part(&mut self, parent: K, node: &Node) {
        let what = match parent {
            K::RecordTypeField => ", not a record field",
            K::Variant => ", not a constructor",
            _ => return,
        };
        if inline_hint(node, self.text).is_some_and(|hint| hint.is_ok()) {
            self.misplaced_hints(&[node], what);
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
            self.typing.inline_hints.push((name, hint));
        }
    }

    fn misplaced_hints(&mut self, hints: &[&Node], what: &str) {
        for &hint in hints {
            self.error(codes::T113, self.span(hint), format!("{BELONGS}{what}"));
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
