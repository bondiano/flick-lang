//! T036–T039: a function too long, nested too deep, with too many branches
//! or parameters, past the `[lint]` thresholds; and the functions whose
//! signatures name a service a plugin watches, which that plugin is told of.

use super::super::Checker;
use super::super::let_parts;
use super::super::sections::{section_arity, section_holes};
use super::super::ty::Type;
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::source::Span;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::patterns::{clause_arity, is_pattern};
use crate::syntax::{cst::Node, structure, sugar};
use flick_plugin::{Binding, CallSite};

fn anonymous_arity(node: &Node, text: &str) -> usize {
    match node.kind {
        K::FunExpr => node.nodes().filter(|n| is_pattern(n.kind)).count(),
        K::ClauseFunExpr => clause_arity(node),
        K::UseStmt => sugar::use_parts(node).patterns.len(),
        K::SectionExpr => section_arity(&section_holes(node, text)),
        _ => 0,
    }
}

impl Checker<'_> {
    /// Count positions in one parameter list. A pattern or callback takes
    /// one position regardless of the number of names or arrows inside it.
    pub(in crate::types) fn parameter_lint(
        &mut self,
        node: &Node,
        name: Option<&str>,
        at: Span,
        params: usize,
    ) {
        let limit = self
            .top
            .parameter_limit(&self.env.module, self.text, node)
            .unwrap_or(self.options.thresholds.params);
        if params <= limit as usize || at.start >= self.generated {
            return;
        }
        let subject = name.map_or_else(|| "this function".to_owned(), |n| format!("`{n}`"));
        self.lint(
            codes::T039,
            format!("{subject} takes {params} parameters, more than {limit}"),
            at,
            |_| ("group related parameters into a record", Vec::new(), false),
        );
    }

    pub(super) fn anonymous_parameters(&mut self, node: &Node) {
        let at = match node.child_tokens().next() {
            Some(keyword) if node.kind != K::SectionExpr => self.token_span(keyword),
            _ => self.span(node),
        };
        self.parameter_lint(node, None, at, anonymous_arity(node, self.text));
    }

    /// The lints of a function `decl`, a `let` with parameters; other
    /// declarations have none.
    pub(super) fn structure(&mut self, decl: &Node) {
        let parts = let_parts(decl, self.text);
        let body = (!parts.params.is_empty()).then_some(parts.body).flatten();
        let (Some(body), Some(pattern)) = (body, parts.pattern) else {
            return;
        };
        let name = parts.name.unwrap_or_default();
        let at = self.span(pattern);
        let limits = self.options.thresholds;
        let warn =
            |code, message: String| Diagnostic::new(code, Severity::Warning, message).with_span(at);

        let structure = structure::measure(body, self.text, limits);
        let lines = structure.lines;
        if lines > limits.function_lines {
            self.diagnostics.push(
                warn(
                    codes::T036,
                    format!(
                        "`{name}` is {lines} lines long, more than {}",
                        limits.function_lines
                    ),
                )
                .with_fix(|| ("split it into smaller functions", Vec::new())),
            );
        }
        let complexity = structure.complexity;
        if complexity > limits.complexity {
            self.diagnostics.push(
                warn(
                    codes::T038,
                    format!(
                        "`{name}` has a complexity of {complexity}, more than {}",
                        limits.complexity
                    ),
                )
                .with_fix(|| {
                    (
                        "move some of its branches into functions of their own",
                        Vec::new(),
                    )
                }),
            );
        }
        self.parameter_lint(decl, Some(&name), at, parts.params.len());
        for nesting in structure.nesting {
            self.diagnostics.push(
                Diagnostic::new(
                    codes::T037,
                    Severity::Warning,
                    format!(
                        "nested {} levels deep, more than {}",
                        nesting.depth, limits.nesting
                    ),
                )
                .with_span(Span::new(self.file, nesting.span.start, nesting.span.end))
                .with_fix(|| ("move the inner part into a function of its own", Vec::new())),
            );
        }
        self.named_in_signature(&name, at, decl);
    }

    /// The services a plugin watches that the signature of the top-level
    /// function `name` names: each is a place its plugin is told of, at the
    /// function's name, with what the function gives at last.
    fn named_in_signature(&mut self, name: &str, at: Span, decl: &Node) {
        let Some(signed) = self.signed_type(name) else {
            return;
        };
        let (mut ty, constrained) = match &signed {
            Type::Forall {
                body, constraints, ..
            } => (&**body, !constraints.is_empty()),
            other => (other, false),
        };
        let mut found: Vec<(&str, &str)> = Vec::new();
        while let Type::Fun {
            effects, result, ..
        } = ty
        {
            if let Some(effects) = effects
                && let Type::Row(row) = &effects.services
            {
                let named = row.entries.iter().filter_map(|(l, _)| l.name());
                for service in named.filter_map(|n| n.rsplit_once('.')) {
                    if self.options.watched.holds(service.0, service.1) && !found.contains(&service)
                    {
                        found.push(service);
                    }
                }
            }
            ty = result;
        }
        if let Type::Captured { ty: inner, .. } = ty {
            ty = inner;
        }
        let span = |(start, end)| flick_plugin::Span { start, end };
        for (module, service) in found {
            self.typing.call_sites.push(CallSite {
                module: module.to_owned(),
                name: service.to_owned(),
                span: span((at.start, at.end)),
                arguments: Vec::new(),
                refinement: None,
                generated: at.start >= self.generated,
                tagged: None,
                lacking: None,
                binding: Some(Binding {
                    module: self.env.module.clone(),
                    name: Some(name.to_owned()),
                    span: span(decl.range()),
                    constrained,
                    in_function: false,
                    applied: 0,
                    gives: Some(self.fact_type(ty)),
                }),
            });
        }
    }
}

/// Built-in modules skip shape lints when compiling a user's project.
/// Check the shipped sources here, including the arity passed to the host.
#[test]
fn built_in_functions_fit_the_default_parameter_limit() {
    use crate::types::{builtin_sources, check_each};

    let limit = structure::Thresholds::default().params as usize;
    check_each(builtin_sources(), false, |module, typing| {
        let text = module.text;
        let mut pending = vec![module.tree];
        while let Some(node) = pending.pop() {
            let count = match node.kind {
                K::LetDecl => let_parts(node, text).params.len(),
                K::ForeignDecl | K::ForeignEntry => {
                    let Some(info) = typing.foreigns.get(&node.range()) else {
                        continue;
                    };
                    info.js_arity()
                }
                _ => anonymous_arity(node, text),
            };
            if count > limit {
                let line = text[..node.range().0 as usize].split('\n').count();
                panic!(
                    "{}:{line} takes {count} parameters, more than {limit}",
                    module.name
                );
            }
            pending.extend(node.nodes());
        }
    });
}
