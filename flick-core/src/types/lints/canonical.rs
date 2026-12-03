//! T097: a `fun`, a section, an application hole or a composition that a
//! shorter form spells the same. Each replacement desugars back to the
//! function it replaces: a section or an application hole is checked and
//! lowered as exactly that `fun` (`types/sections.rs`, `types/holes.rs`), so
//! types, stages, captures and the order of evaluation stay; a reference or
//! a partial application only where making it runs nothing
//! ([`forwarding`]). A candidate must cost strictly less: fewer tokens, then
//! the earlier family of reference, accessor, bare operator, partial
//! application, operator section, application hole, anonymous section,
//! numbered section, composition, lambda.

mod forwarding;

use super::super::holes::has_hole;
use super::super::pipes::composes;
use super::super::sections::section_holes;
use std::fmt::Write as _;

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
}

/// A function: its parameters' uses, in order, and the expression it returns.
struct Function<'n> {
    family: Family,
    /// Whether it is a declaration's parameters and body.
    declaration: bool,
    /// Each parameter's uses in `body`, by range.
    uses: Vec<Vec<(u32, u32)>>,
    body: &'n Node,
}

/// What may not stand between a section's parentheses and its hole: an owner
/// of holes of its own, or a barrier.
fn owns_holes(kind: K) -> bool {
    matches!(
        kind,
        K::ParenExpr
            | K::TupleExpr
            | K::SectionExpr
            | K::OperatorSection
            | K::FunExpr
            | K::LetDecl
            | K::TaskExpr
            | K::LazyExpr
            | K::ScopeExpr
            | K::ProvideExpr
            | K::PluginExpr
    )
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

    /// `let f x = x + 1` as `let f = (+ 1)`: a private or local declaration
    /// with plain parameters, keeping its name, signature and documentation.
    fn shorten_declaration(&mut self, decl: &Node, top: bool) {
        let Some(params) = decl.nodes().find(|n| n.kind == K::Params) else {
            return;
        };
        // a result annotation, `rec`, a contract, an attribute or a native
        // body is written on the parameters, and a public declaration keeps
        // its own
        let written_form = decl.has_token(K::Colon)
            || decl.has_token(K::RecKw)
            || decl.has_token(K::MutKw)
            || decl.has_token(K::LazyKw)
            || decl.has_token(K::AssertKw)
            || decl
                .nodes()
                .any(|n| matches!(n.kind, K::Contract | K::Attribute | K::NativeOverride));
        let name = decl.nodes().next().map_or("", |n| self.source_of(n).trim());
        if written_form || (top && self.exposes(name)) {
            return;
        }
        let Some(body) = decl.nodes().find(|n| n.kind == K::Block) else {
            return;
        };
        let params: Vec<&Node> = params.nodes().collect();
        let function = single(body)
            .and_then(|b| self.function_of(&params, b))
            .map(|f| Function {
                declaration: true,
                ..f
            });
        let (start, _) = params.first().map_or((0, 0), |p| p.range());
        let (_, end) = body.range();
        self.shorten(decl, function, Some((start, end)));
    }

    /// Whether the module's `exposing` names `name`, or exposes everything.
    fn exposes(&self, name: &str) -> bool {
        let Some(root) = self.root else { return true };
        root.nodes()
            .filter(|n| n.kind == K::ModuleHeader)
            .flat_map(|h| h.nodes().filter(|n| n.kind == K::Exposing))
            .any(|exposing| {
                exposing.has_token(K::DotDot)
                    || exposing.nodes().any(|item| {
                        let text = self.source_of(item).trim();
                        text == ".." || text == name
                    })
            })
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
        let Some((form, after)) = forms
            .into_iter()
            .map(|(text, family)| {
                let text = if declaration.is_some() {
                    format!("= {text}")
                } else if whole.kind == K::ParenExpr && text.contains(' ') && !text.starts_with('(')
                {
                    // `f a` or `f a _` keeps the parentheses it replaces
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
            rule: after.1.rule(),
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
            if f.uses.len() == 1 && once {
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
        let placeable = |anonymous: bool| {
            f.uses
                .iter()
                .flatten()
                .all(|&range| Self::placeable(body, range, anonymous))
        };
        // a hole alone is no section: `fun x -> x` is `identity`
        let bare = f.uses.iter().flatten().any(|&r| r == body.range());
        // a section reads as one expression of at most two parameters
        let short = !self.source_of(body).contains('\n') && f.uses.len() <= 2;
        if short && !bare && f.uses.iter().all(|u| !u.is_empty()) {
            if f.uses.len() == 1 && once && f.family != Family::Anonymous && placeable(true) {
                out.push((self.section_text(body, f, true), Family::Anonymous));
            }
            // a numbered section is for a repeated or reordered parameter:
            // `fun a b -> f a b` and `fun a b -> a + g b` keep their names
            let mut firsts: Vec<(u32, u32)> =
                f.uses.iter().filter_map(|u| u.first().copied()).collect();
            let in_order = firsts.windows(2).all(|w| w[0] < w[1]);
            firsts.clear();
            if f.family == Family::Lambda && !(once && in_order) && placeable(false) {
                out.push((self.section_text(body, f, false), Family::Numbered));
            }
        }
        out
    }

    /// Whether the use at `range` would be a hole of parentheses around
    /// `body`: nothing between owns it, and an `_` is no application argument.
    fn placeable(body: &Node, range: (u32, u32), anonymous: bool) -> bool {
        fn path<'n>(node: &'n Node, range: (u32, u32), out: &mut Vec<(&'n Node, usize)>) -> bool {
            for (i, child) in node.nodes().enumerate() {
                let (s, e) = child.range();
                if s <= range.0 && range.1 <= e {
                    out.push((node, i));
                    return child.range() == range || path(child, range, out);
                }
            }
            false
        }
        let mut steps = Vec::new();
        if body.range() != range && !path(body, range, &mut steps) {
            return false;
        }
        let inner = steps.iter().skip(1).all(|(n, _)| !owns_holes(n.kind));
        let root = body.range() == range || !owns_holes(body.kind) || body.kind == K::TupleExpr;
        let argument = steps
            .last()
            .is_some_and(|(n, i)| n.kind == K::AppExpr && *i > 0);
        inner && root && !(anonymous && argument)
    }

    /// `body` as a section: each use of parameter `i` written `_i`, or `_`.
    fn section_text(&self, body: &Node, f: &Function, anonymous: bool) -> String {
        let (start, end) = body.range();
        let mut uses: Vec<((u32, u32), usize)> = (f.uses.iter().enumerate())
            .flat_map(|(i, u)| u.iter().map(move |&r| (r, i + 1)))
            .collect();
        uses.sort_unstable();
        let mut out = String::new();
        let mut at = start as usize;
        for ((s, e), i) in uses {
            out.push_str(&self.text[at..s as usize]);
            if anonymous {
                out.push('_');
            } else {
                let _ = write!(out, "_{i}");
            }
            at = e as usize;
        }
        out.push_str(&self.text[at..end as usize]);
        if body.kind == K::TupleExpr {
            out
        } else {
            format!("({out})")
        }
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
