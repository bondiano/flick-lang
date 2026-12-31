//! T097: a `fun`, a section, an application hole or a composition that a
//! shorter unambiguous form spells the same. Each replacement desugars back to
//! the function it replaces: a section or an application hole is checked and
//! lowered as exactly that `fun` (`types/sections.rs`, `types/holes.rs`), so
//! types, stages, captures and the order of evaluation stay; a reference or
//! a partial application only where making it runs nothing
//! ([`forwarding`]). A candidate must cost strictly less: fewer tokens, then
//! the earlier family of reference, accessor, bare operator, partial
//! application, operator section, application hole, simple anonymous section,
//! composition, lambda. Numbered placeholders (`_1`, `_2`) and complex bodies
//! (control flow, record spreads, multi-field records, nested compound
//! expressions) stay opt-in syntax and are never forced by T097.

mod declarations;
mod forwarding;
mod sections;

#[cfg(feature = "ide")]
pub(crate) use sections::is_compound_expr;
use sections::simple_anonymous_body;
pub(crate) use sections::{has_excluded_construct, placeable, section_text};

use super::super::holes::has_hole;
use super::super::pipes::composes;
use super::super::sections::section_holes;
use std::ptr;

use super::super::{Checker, ShortFunctions};
use super::single;
use crate::diagnostics::{Cost, Diagnostic, Rewrite, Safety, Severity, codes};
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer;

/// The families of function forms, cheapest first, for ties in length.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Family {
    Reference = 0,
    Accessor = 1,
    Operator = 2,
    PartialApplication = 3,
    OperatorSection = 4,
    ApplicationHole = 5,
    Anonymous = 6,
    Numbered = 7,
    Composition = 8,
    Lambda = 9,
}

impl Family {
    /// The stable id of the rule that rewrites a function to this family.
    fn rule(self) -> &'static str {
        match self {
            Family::Reference => "canonical.reference",
            Family::Accessor => "canonical.accessor",
            Family::Operator => "canonical.operator",
            Family::PartialApplication => "canonical.partial-application",
            Family::OperatorSection => "canonical.operator-section",
            Family::ApplicationHole => "canonical.application-hole",
            Family::Anonymous => "canonical.anonymous-section",
            Family::Numbered => "canonical.numbered-section",
            Family::Composition => "canonical.composition",
            Family::Lambda => "canonical.lambda",
        }
    }

    /// Why a rewrite to this family keeps the function. A reference or a
    /// partial application drops the `fun`, which the checker shows runs
    /// nothing when it is made; the other forms desugar to the `fun`.
    fn safety(self) -> Safety {
        match self {
            Family::Reference | Family::PartialApplication => Safety::ProvenSafe,
            _ => Safety::DesugaringEquivalent,
        }
    }

    /// Whether this family's unparenthesized spelling is an application
    /// (`f a` or `f a _`), which needs parentheses in a tighter syntactic position.
    fn is_application(self) -> bool {
        matches!(self, Family::PartialApplication | Family::ApplicationHole)
    }
}

/// A function: its parameters' uses, in order, and the expression it returns.
struct Function<'n> {
    family: Family,
    /// Whether it is a declaration's parameters and body.
    declaration: bool,
    /// Whether it is checked against a plain type of its own (see
    /// `declarations`), so that more heads may stand for it.
    own_type: bool,
    /// Each parameter's uses in `body`, by range.
    uses: Vec<Vec<(u32, u32)>>,
    body: &'n Node,
}

impl Checker<'_> {
    pub(super) fn canonical_lints(&mut self, node: &Node) {
        if self.options.thresholds.short_functions == ShortFunctions::Off {
            return;
        }
        // the `fun` and the parentheses around it go together
        match node.kind {
            K::ParenExpr => {
                if let Some(inner) = node.nodes().next() {
                    self.shorten_expression(node, inner);
                }
            }
            K::Block => {
                if let Some(only) = single(node) {
                    self.shorten_expression(only, only);
                }
                for decl in node.nodes().filter(|n| n.kind == K::LetDecl) {
                    self.shorten_declaration(decl, false);
                }
            }
            K::SourceFile => {
                for decl in node.nodes().filter(|n| n.kind == K::LetDecl) {
                    self.shorten_declaration(decl, true);
                }
            }
            K::SectionExpr => self.shorten(node, self.section_function(node), None),
            _ => {}
        }
    }

    /// `expr`, written as `whole`, when it is a `fun`, an application hole
    /// or a composition with a shorter form.
    fn shorten_expression(&mut self, whole: &Node, expr: &Node) {
        match expr.kind {
            K::FunExpr => self.shorten(whole, self.lambda_function(expr), None),
            // where a `FuncRef` is expected, the hole may be needed as written
            K::AppExpr if has_hole(expr) && !self.is_func_ref_lambda(expr) => {
                self.shorten(whole, forwarding::hole_function(expr), None);
            }
            K::BinExpr if composes(expr) => {
                if let Some(form) = self.composition_form(expr) {
                    let forms = vec![(form, Family::Anonymous)];
                    self.rewrite(whole, Family::Composition, forms, None);
                }
            }
            _ => {}
        }
    }

    /// Reports `function`, written as `whole`, when a shorter form spells it.
    /// `declaration` is the range of a declaration's parameters and body,
    /// which the form replaces after an `=`.
    fn shorten(
        &mut self,
        whole: &Node,
        function: Option<Function>,
        declaration: Option<(u32, u32)>,
    ) {
        let Some(function) = function else { return };
        let forms = self.shorter_forms(&function);
        self.rewrite(whole, function.family, forms, declaration);
    }

    /// Reports the cheapest of `forms` when it costs less than `whole`, a
    /// function of `family`.
    fn rewrite(
        &mut self,
        whole: &Node,
        family: Family,
        forms: Vec<(String, Family)>,
        declaration: Option<(u32, u32)>,
    ) {
        // code a plugin generated has no source to rewrite
        if whole.range().0 >= self.generated || whole.tokens().iter().any(|t| t.kind.is_comment()) {
            return;
        }
        let (start, end) = declaration.unwrap_or_else(|| whole.range());
        let written = self.text[start as usize..end as usize].trim().to_owned();
        let before = (tokens(&written), family);
        let needs_parens = declaration.is_none() && self.needs_parens(whole);
        let Some((form, after)) = forms
            .into_iter()
            .map(|(text, family)| {
                let text = if declaration.is_some() {
                    format!("= {text}")
                } else if needs_parens && family.is_application() {
                    // `f a` or `f a _` needs parentheses where a surrounding
                    // call or postfix step binds tighter than application
                    format!("({text})")
                } else {
                    text
                };
                let cost = (tokens(&text), family);
                (text, cost)
            })
            .min_by(|a, b| a.1.cmp(&b.1).then_with(|| a.0.cmp(&b.0)))
        else {
            return;
        };
        if after >= before {
            return;
        }
        if declaration.is_some() && self.typing.keep_rec_for_lint(whole.range()) {
            return;
        }
        let severity = if self.options.thresholds.short_functions == ShortFunctions::Require {
            Severity::Error
        } else {
            Severity::Warning
        };
        let shown = if declaration.is_some() {
            self.source_of(whole).trim()
        } else {
            &written
        };
        let message = format!("`{shown}` is shorter with `{form}`, the same function");
        let edit = self.edit(start, end, &form);
        let rewrite = Rewrite {
            rule: after.1.rule().into(),
            safety: after.1.safety(),
            costs: [before, after].map(|(tokens, family)| Cost {
                tokens: u32::try_from(tokens).unwrap_or(u32::MAX),
                rank: family as u8,
            }),
            before: self.text[start as usize..end as usize].to_owned(),
        };
        let diagnostic = Diagnostic::new(codes::T097, severity, message)
            .with_span(self.span(whole))
            .with_rewrite(format!("write `{form}`"), edit, rewrite);
        self.diagnostic(diagnostic);
    }

    /// Whether an unparenthesized application (`f a` or `f a _`) needs outer
    /// parentheses where `whole` stands in the syntax tree.
    fn needs_parens(&self, whole: &Node) -> bool {
        match self.root.and_then(|root| parent_of(root, whole)) {
            Some(parent) => matches!(
                parent.kind,
                K::AppExpr
                    | K::FieldExpr
                    | K::IndexExpr
                    | K::QuestionExpr
                    | K::MetaItem
                    | K::OpenExpr
            ),
            None => matches!(whole.kind, K::ParenExpr | K::SectionExpr),
        }
    }

    /// `fun x y -> e` with plain parameters, none rebound inside `e`.
    fn lambda_function<'n>(&self, fun: &'n Node) -> Option<Function<'n>> {
        // where a `FuncRef` is expected, the `fun` may be needed as written
        if self.is_func_ref_lambda(fun) {
            return None;
        }
        let params: Vec<&Node> = fun.nodes().filter(|n| n.kind != K::Block).collect();
        let body = fun.nodes().find(|n| n.kind == K::Block).and_then(single)?;
        self.function_of(&params, body)
    }

    /// The function of `params`, each a plain name not bound again, and
    /// `body`.
    fn function_of<'n>(&self, params: &[&Node], body: &'n Node) -> Option<Function<'n>> {
        // a statement stands between no parentheses
        if matches!(body.kind, K::AssignStmt | K::DeferStmt) {
            return None;
        }
        let names: Vec<&str> = params
            .iter()
            .map(|p| (p.kind == K::VarPat).then(|| self.source_of(p).trim()))
            .collect::<Option<_>>()?;
        let mut uses = vec![Vec::new(); names.len()];
        let mut rebound = false;
        walk(body, &mut |n| match n.kind {
            K::VarPat if names.contains(&self.source_of(n).trim()) => rebound = true,
            // a parameter written to is a variable, not a hole
            K::AssignStmt
                if n.nodes()
                    .next()
                    .is_some_and(|target| names.contains(&self.source_of(target).trim())) =>
            {
                rebound = true;
            }
            K::NameExpr => {
                if let Some(i) = names.iter().position(|&x| x == self.source_of(n).trim()) {
                    uses[i].push(n.range());
                }
            }
            _ => {}
        });
        (!rebound).then_some(Function {
            family: Family::Lambda,
            declaration: false,
            own_type: false,
            uses,
            body,
        })
    }

    /// The function a section stands for.
    fn section_function<'n>(&self, section: &'n Node) -> Option<Function<'n>> {
        if section.has_token(K::Comma) {
            return None;
        }
        let holes = section_holes(section, self.text);
        let numbered = section.nodes().next().is_some_and(|b| {
            let mut found = false;
            walk(b, &mut |n| found |= n.kind == K::PlaceholderExpr);
            found
        });
        let arity = holes.iter().map(|&(_, i)| i as usize).max()?;
        let mut uses = vec![Vec::new(); arity];
        for (range, index) in holes {
            uses[index as usize - 1].push(range);
        }
        Some(Function {
            family: if numbered {
                Family::Numbered
            } else {
                Family::Anonymous
            },
            declaration: false,
            own_type: false,
            uses,
            body: section.nodes().next()?,
        })
    }

    /// Each shorter spelling of `f` with its family.
    fn shorter_forms(&self, f: &Function) -> Vec<(String, Family)> {
        let mut out = Vec::new();
        let once = f.uses.iter().all(|u| u.len() == 1);
        let body = f.body;
        let is_use = |n: &Node, i: usize| f.uses[i].first() == Some(&n.range());
        let mentions = |n: &Node| {
            let (s, e) = n.range();
            f.uses.iter().flatten().any(|&(a, b)| s <= a && b <= e)
        };
        // `x.a.?b` → `.a.?b`; a declaration keeps `x.a`, which checks its
        // result against a higher-rank signature as `.a` does not
        if f.uses.len() == 1 && once && body.kind == K::FieldExpr && !f.declaration {
            let mut receiver = body;
            while receiver.kind == K::FieldExpr {
                receiver = receiver.nodes().next().unwrap_or(receiver);
                if receiver.kind != K::FieldExpr {
                    break;
                }
            }
            if is_use(receiver, 0) {
                let (_, from) = receiver.range();
                let (_, to) = body.range();
                out.push((
                    self.text[from as usize..to as usize].to_owned(),
                    Family::Accessor,
                ));
            }
        }
        if body.kind == K::BinExpr
            && let Some(op) = body.child_tokens().find(|t| t.kind.is_section_op())
            && let [lhs, rhs] = body.nodes().collect::<Vec<_>>()[..]
        {
            let op_text = op.text(self.text);
            // `a + b` → `(+)`
            if f.uses.len() == 2 && once && is_use(lhs, 0) && is_use(rhs, 1) {
                out.push((format!("({op_text})"), Family::Operator));
            }
            if f.uses.len() == 1 && once && !has_excluded_construct(body) {
                if is_use(lhs, 0) && !mentions(rhs) && op.kind != K::Minus {
                    out.push((
                        format!("({op_text} {})", self.source_of(rhs).trim()),
                        Family::OperatorSection,
                    ));
                }
                if is_use(rhs, 0) && !mentions(lhs) {
                    out.push((
                        format!("({} {op_text})", self.source_of(lhs).trim()),
                        Family::OperatorSection,
                    ));
                }
            }
        }
        // `not x` → `not`, the function `Bool -> Bool` a bare `not` is
        if body.kind == K::PrefixExpr
            && body
                .child_tokens()
                .next()
                .is_some_and(|t| t.kind == K::NotKw)
            && let [operand] = body.nodes().collect::<Vec<_>>()[..]
            && f.uses.len() == 1
            && once
            && is_use(operand, 0)
        {
            out.push(("not".to_owned(), Family::Operator));
        }
        out.extend(self.forwarding_forms(f));
        out.extend(self.identity_form(f));
        // a hole alone is no section: `fun x -> x` is `identity`, above
        let bare = f.uses.iter().flatten().any(|&r| r == body.range());
        // only unambiguous single-parameter anonymous sections are enforced;
        // numbered placeholders (`_1`, `_2`) and complex bodies stay opt-in
        let short = !self.source_of(body).contains('\n') && f.uses.len() == 1;
        if short
            && !bare
            && once
            && f.family != Family::Anonymous
            && let Some(&use_range) = f.uses[0].first()
            && simple_anonymous_body(body, use_range)
            && placeable(body, use_range, true)
        {
            out.push((
                section_text(self.text, body, &f.uses, true),
                Family::Anonymous,
            ));
        }
        out
    }
}

/// The immediate parent node of `target` under `root`.
pub(super) fn parent_of<'n>(root: &'n Node, target: &Node) -> Option<&'n Node> {
    if ptr::eq(root, target) {
        return None;
    }
    let (start, end) = target.range();
    let mut at = root;
    loop {
        if at.nodes().any(|child| ptr::eq(child, target)) {
            return Some(at);
        }
        at = at.nodes().find(|child| {
            let (s, e) = child.range();
            s < e && s <= start && end <= e
        })?;
    }
}

/// Calls `f` on `node` and every node under it.
fn walk(node: &Node, f: &mut impl FnMut(&Node)) {
    f(node);
    for child in node.nodes() {
        walk(child, f);
    }
}

/// The number of tokens of `text`, trivia aside.
fn tokens(text: &str) -> usize {
    let (tokens, _) = lexer::lex(text, FileId::default());
    tokens.iter().filter(|t| !t.kind.is_trivia()).count()
}

#[cfg(test)]
#[path = "canonical_tests.rs"]
mod tests;
