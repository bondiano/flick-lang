//! Attach coverage examples and the source of a redundant pattern to
//! diagnostics, keeping their spans aligned with the unguarded matrix.

use std::slice;

use super::{Checker, Coverage, Ctor, MISSING_SHOWN, Pat, Type, VariantRows};
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::patterns::clause_arity;

impl Checker<'_> {
    pub fn exhaustive(&mut self, node: &Node, arms: &[(Pat, bool, Span)], ty: &Type, domain: &Pat) {
        let (rows, spans): (Vec<_>, Vec<_>) = arms
            .iter()
            .filter(|(_, guarded, _)| !guarded)
            .map(|(pat, _, span)| (vec![pat.clone()], *span))
            .unzip();
        let variants = VariantRows::new(&rows);
        let facts = Coverage::new(self);
        let tys = slice::from_ref(ty);
        let mut count = 0;
        let written = node.nodes().filter(|n| n.kind == K::MatchArm);
        for ((pat, guarded, span), arm) in arms.iter().zip(written) {
            let previous = Previous {
                rows: &rows[..count],
                spans: &spans[..count],
                variants: variants.as_ref(),
                types: tys,
                facts: &facts,
                domain,
            };
            if let Some(d) = previous.unreachable(self, pat, *span, "arm") {
                self.diagnostic(d);
            } else if let Pat::Or(parts) = pat
                && node.kind == K::MatchExpr
                && let Some(pattern) = arm.nodes().next().filter(|p| p.kind == K::OrPat)
            {
                // A live alternative can share its body with a dead one.
                // Only earlier unguarded arms are known to have consumed a value.
                for (part, written) in parts.iter().zip(pattern.nodes()) {
                    if let Some(d) =
                        previous.unreachable(self, part, self.span(written), "alternative")
                    {
                        self.diagnostic(d);
                    }
                }
            }
            if !guarded {
                count += 1;
            }
        }
        let clause = node.kind == K::ClauseFunExpr;
        let arity = if clause { clause_arity(node) } else { 1 };
        let Some(witness) = self.useful_at(&rows, slice::from_ref(domain), tys, &facts) else {
            return;
        };
        let first = self.show_arm(&witness[0], arity);
        let start = node.range().0;
        let (span, subject) = if clause {
            let keyword = node
                .child_tokens()
                .next()
                .map_or_else(|| self.span(node), |t| self.token_span(t));
            (keyword, "function clauses do not cover every input")
        } else {
            // A missing subject is an empty recovery node with range 0..0.
            let end = node
                .nodes()
                .next()
                .map_or(start, |s| s.range().1.max(start));
            (
                Span::new(self.file, start, end),
                "`match` does not cover every value",
            )
        };
        let (missing, complete) = self.arm_patterns(rows, arms, ty, arity, domain);
        let message = missing_message(subject, &first, &missing, complete);
        self.diagnostics
            .push(Diagnostic::error(codes::T009, message, span).with_fix(|| {
                let title = match &missing[..] {
                    _ if !complete => format!("add the first {} missing arms", missing.len()),
                    [one] => format!("add an arm `| {one} -> todo`"),
                    _ => "add the missing arms".to_owned(),
                };
                (
                    title,
                    self.missing_arms(node, &missing).into_iter().collect(),
                )
            }));
    }
}

/// The rows that can cover a new pattern. Preserve the fast lookup of
/// named constructors when locating a single arm to point at.
struct Previous<'a> {
    rows: &'a [Vec<Pat>],
    spans: &'a [Span],
    variants: Option<&'a VariantRows<'a>>,
    types: &'a [Type],
    facts: &'a Coverage,
    domain: &'a Pat,
}

impl Previous<'_> {
    /// Intersect a candidate with the known head, leaving every payload
    /// position to the same usefulness check as an unrestricted match.
    fn covered(&self, checker: &Checker<'_>, rows: &[Vec<Pat>], pat: &Pat) -> bool {
        let query = match (self.domain, pat) {
            (Pat::Ctor(..), Pat::Wild) => self.domain,
            (Pat::Ctor(known, _), Pat::Ctor(c, _)) if known != c => return true,
            (Pat::Ctor(..), Pat::Or(parts)) => {
                return parts.iter().all(|p| self.covered(checker, rows, p));
            }
            _ => pat,
        };
        checker
            .useful_at(rows, slice::from_ref(query), self.types, self.facts)
            .is_none()
    }

    fn unreachable(
        &self,
        checker: &Checker<'_>,
        pat: &Pat,
        span: Span,
        what: &str,
    ) -> Option<Diagnostic> {
        let matching = match (self.variants, pat) {
            (Some(index), Pat::Ctor(ctor @ Ctor::Variant { .. }, _)) => Some((index, ctor)),
            _ => None,
        };
        let filtered: Option<Vec<_>> =
            matching.map(|(index, ctor)| index.matching(self.rows, ctor).cloned().collect());
        let prior = filtered.as_deref().unwrap_or(self.rows);
        let covered = |rows| self.covered(checker, rows, pat);
        if !covered(prior) {
            return None;
        }
        let warning = |reason: &str| {
            Diagnostic::new(
                codes::T010,
                Severity::Warning,
                format!("this {what} is never reached: {reason}"),
            )
            .with_span(span)
        };
        if covered(&[]) {
            if let Pat::Ctor(..) = self.domain {
                return Some(warning(&format!(
                    "the matched value is known to be `{}`",
                    checker.show_pat(self.domain, false)
                )));
            }
            return Some(warning("no value of the matched type is built so"));
        }
        let mut diagnostic = warning("the arms above match every value it matches");
        // Several arms together may be exhaustive. A related location must
        // itself cover every value of the unreachable pattern.
        if let Some(position) = prior.iter().position(|row| covered(slice::from_ref(row))) {
            let at = match matching {
                Some((index, ctor)) => index
                    .matching_indices(self.rows.len(), ctor)
                    .nth(position)
                    .expect("same matching rows"),
                None => position,
            };
            diagnostic = diagnostic.with_related(
                self.spans[at],
                "this pattern already matches every such value",
            );
        }
        Some(diagnostic)
    }
}

fn missing_message(subject: &str, first: &str, missing: &[String], complete: bool) -> String {
    // A concrete list length is a better single example than the rest
    // pattern that covers every remaining length in the fix.
    if missing.len() < 2 {
        return format!("{subject}: `{first}` is not matched");
    }
    let count = missing.len().min(MISSING_SHOWN);
    let shown = &missing[..count];
    let last = &shown[count - 1];
    let prefix = shown[..count - 1].join("`, `");
    let mut message = format!("{subject}: `{prefix}` and `{last}` are not matched");
    let rest = missing.len() - count;
    if !complete {
        message.push_str(". Other patterns are also missing");
    } else if rest == 1 {
        message.push_str(". 1 more pattern is missing");
    } else if rest > 1 {
        return format!("{message}. {rest} more patterns are missing");
    }
    message
}
