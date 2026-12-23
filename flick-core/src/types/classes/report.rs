//! Diagnostics for unresolved class constraints and resolution budgets.

use std::mem;

use super::capability::{capability_code, capability_of, class_name, is_capability_constraint};
use super::solve::Outcome;
use super::{Wanted, WantedSite, args_of, split};
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::Elem;
use crate::types::lang::Lang;
use crate::types::ty::Type;

impl Checker<'_> {
    pub(super) fn report_classes(&mut self, left: Vec<(Wanted, Outcome)>) {
        let mut budget = false;
        let trusted = mem::take(&mut self.cx.trusted);
        for (w, outcome) in left {
            if self.explained(w.span) {
                continue;
            }
            let constraint = self.canon(&w.constraint);
            if matches!(outcome, Outcome::Missing(..) | Outcome::Stuck)
                && let WantedSite::Await(operand) = w.site
                && let Some(args) = args_of(&constraint, Lang::Awaitable)
                && let Some(input) = args.first()
            {
                self.missing_awaitable(operand, input);
                continue;
            }
            if matches!(outcome, Outcome::Missing(..) | Outcome::Stuck)
                && let WantedSite::Index(container, _) = w.site
                && let Some(args) = args_of(&constraint, Lang::Index)
                && let Some(input) = args.first()
            {
                self.missing_index(container, input);
                continue;
            }
            if matches!(outcome, Outcome::Missing(..) | Outcome::Stuck)
                && let WantedSite::IndexMut(container) = w.site
                && let Some(args) = args_of(&constraint, Lang::IndexMut)
                && let Some(input) = args.first()
            {
                self.missing_index_mut(container, input);
                continue;
            }
            match outcome {
                Outcome::Missing(part, reason) => {
                    self.missing(&constraint, &part, reason.as_deref(), w.span);
                }
                Outcome::Conflict(part, paths, held) => {
                    self.conflicting_evidence(&part, &paths, held, w.span);
                }
                // a route that is no path has its error where it is written;
                // services still unknown at the end are none, so no `control` or `abort` one
                Outcome::Stuck
                    if trusted
                        || args_of(&constraint, Lang::PathParams).is_some()
                        || args_of(&constraint, Lang::Detached).is_some()
                        || args_of(&constraint, Lang::NoControl).is_some()
                        || args_of(&constraint, Lang::Dup).is_some()
                        || args_of(&constraint, Lang::Discard).is_some()
                        || is_capability_constraint(&constraint) => {}
                Outcome::Stuck => {
                    let shown = if matches!(constraint, Type::Forall { .. }) {
                        self.show_exact(&constraint)
                    } else {
                        self.show(&constraint)
                    };
                    let candidates = self.candidates(&constraint);
                    self.diagnostics.push(
                        Diagnostic::error(
                            codes::C002,
                            format!("cannot choose an instance for `{shown}`: a type in it is not known here; {candidates}"),
                            w.span,
                        ).with_fix(|| ("annotate the type of the value", Vec::new())),
                    );
                }
                Outcome::Budget(chain) if !budget => {
                    budget = true;
                    self.over_budget(&constraint, &chain, w.span);
                }
                _ => {}
            }
        }
    }

    /// Two evidence paths for `part`: `FLICK-T115` when one is evidence a
    /// matched value holds, which is never merged with another path.
    pub(in crate::types) fn conflicting_evidence(
        &mut self,
        part: &Type,
        paths: &[String],
        held: bool,
        span: Span,
    ) {
        let shown = self.show(part);
        let matched = paths.join(" and ");
        if held {
            self.error(
                codes::T115,
                span,
                format!(
                    "conflicting evidence for `{shown}`: matched by {matched}; evidence a matched constructor holds was built where this code cannot see, so it is not merged with other evidence"
                ),
            );
        } else {
            self.error(
                codes::C003,
                span,
                format!("conflicting evidence for `{shown}`: matched by {matched}"),
            );
        }
    }

    /// An error inside or around `span` already explains a failure there.
    fn explained(&self, span: Span) -> bool {
        self.diagnostics.iter().any(|d| {
            d.severity == Severity::Error
                && d.span.is_some_and(|s| {
                    s.file == span.file && s.start <= span.end && span.start <= s.end
                })
        })
    }

    /// Where a closure written in the call at `call` captures storage that
    /// only its owner may use, and what it captures.
    fn capture_in_call(&self, call: Span) -> Option<(Span, String)> {
        let within = |node: &Node, at: Span| {
            let (start, end) = node.range();
            start <= at.start && at.end <= end
        };
        // the outermost application whose head is the called function
        let mut node = self.root?;
        while !(node.kind == K::AppExpr && self.span(node).start == call.start) {
            node = node.nodes().find(|child| within(child, call))?;
        }
        self.cx
            .closures
            .iter()
            .filter(|(span, _)| span.file == call.file && within(node, *span))
            .find_map(|(span, held)| {
                let (name, ty) = held.iter().find_map(|(name, ty)| {
                    let name = name.as_ref()?;
                    (!self.reach_holds(ty, false)).then_some((name, ty))
                })?;
                let used = (node.tokens().into_iter()).find(|t| {
                    t.kind == K::Ident && t.start >= span.start && t.text(self.text) == name
                })?;
                let shown = self.show(ty);
                Some((
                    self.token_span(used),
                    format!("captures `{name}` of type `{shown}`"),
                ))
            })
    }

    fn missing(&mut self, constraint: &Type, part: &Type, reason: Option<&str>, span: Span) {
        let whole = if matches!(constraint, Type::Forall { .. }) {
            self.show_exact(constraint)
        } else {
            self.show(constraint)
        };
        let shown = self.show(part);
        let rigid = part.contains(&mut |t| matches!(t, Type::Skolem(_) | Type::Var(_)));
        let mut message = match (&reason, rigid) {
            (Some(reason), _) => format!("`{shown}` does not hold: {reason}"),
            (None, true) => format!("cannot deduce `{shown}` from the constraints in scope"),
            (None, false) => format!("no instance for `{shown}`"),
        };
        if whole != shown {
            message = format!("{message}, needed for `{whole}`");
        }
        let capability = capability_of(part);
        let mut diagnostic = if let Some((class, arg)) = capability {
            let resolved = self.store.resolve(arg);
            let is_capture_row = matches!(
                &resolved,
                Type::Row(row)
                    if row
                        .entries
                        .iter()
                        .any(|(e, _)| matches!(e, Elem::Owner | Elem::Capture(_)))
            );
            let message = match reason {
                Some(reason) if is_capture_row => format!(
                    "the captured environment is not `{}`: {reason}",
                    class_name(class)
                ),
                Some(reason) => format!(
                    "`{}` is not `{}`: {reason}",
                    self.show(&self.unhide_rows(arg)),
                    class_name(class)
                ),
                None => message,
            };
            let diagnostic = Diagnostic::error(capability_code(class), message, span);
            match is_capture_row.then(|| self.capture_in_call(span)).flatten() {
                Some((at, captured)) => diagnostic.with_related(at, captured),
                None => diagnostic,
            }
        } else if reason.is_none() && !rigid {
            let candidates = self.candidates(part);
            Diagnostic::error(codes::C001, format!("{message}; {candidates}"), span)
        } else if args_of(constraint, Lang::Detached).is_some()
            || args_of(constraint, Lang::NoControl).is_some()
        {
            Diagnostic::error(codes::E017, message, span)
        } else {
            Diagnostic::error(codes::C001, message, span)
        };
        if rigid && reason.is_none() {
            let ownership_arg = args_of(part, Lang::Dup)
                .map(|a| (true, a))
                .or_else(|| args_of(part, Lang::Discard).map(|a| (false, a)));
            if let Some((is_dup, args)) = ownership_arg
                && let Some(arg) = args.first().copied()
                && matches!(arg, Type::Skolem(_) | Type::Var(_))
            {
                let var = self.show(arg);
                let hint = if is_dup {
                    format!("add `Dup {var} =>` or relax the binder with `forall (affine {var}).`")
                } else {
                    format!(
                        "add `Discard {var} =>` or relax the binder with `forall (linear {var}).`"
                    )
                };
                diagnostic = diagnostic.with_fix(move || (hint, Vec::new()));
            } else {
                diagnostic = diagnostic
                    .with_fix(|| (format!("add `{shown} =>` to the signature"), Vec::new()));
            }
        }
        self.diagnostics.push(diagnostic);
    }

    /// The instances of the class of `c`, for a diagnostic.
    fn candidates(&self, c: &Type) -> String {
        let Some((class, _)) = split(c) else {
            return String::new();
        };
        let names: Vec<String> = self
            .env
            .instances()
            .filter(|i| split(&i.head).is_some_and(|(k, _)| k == class))
            .map(|i| format!("`{}`", i.name))
            .collect();
        match names.len() {
            0 => format!("`{}` has no instances", class.1),
            n if n <= 6 => format!("instances of `{}`: {}", class.1, names.join(", ")),
            n => format!(
                "instances of `{}`: {}, and {} more",
                class.1,
                names[..5].join(", "),
                n - 5
            ),
        }
    }

    pub(in crate::types) fn over_budget(&mut self, constraint: &Type, chain: &[Type], span: Span) {
        let limits = self.options.limits;
        let what = if chain.len() > limits.depth as usize {
            format!("{} nested constraints", limits.depth)
        } else {
            format!("{} steps", limits.steps)
        };
        let short = |t: &Type| {
            let s = self.show(t);
            match s.char_indices().nth(60) {
                Some((i, _)) => format!("`{}…`", &s[..i]),
                None => format!("`{s}`"),
            }
        };
        let mut links: Vec<String> = chain.iter().take(3).map(short).collect();
        if chain.len() > 5 {
            links.push("…".to_owned());
        }
        links.extend(
            chain
                .iter()
                .skip(3.max(chain.len().saturating_sub(2)))
                .map(short),
        );
        let shown = short(constraint);
        self.diagnostics.push(
            Diagnostic::error(
                codes::C009,
                format!(
                    "resolving {shown} exceeds the budget of {what}: {}",
                    links.join(" -> ")
                ),
                span,
            ).with_fix(|| ("simplify the types involved, or raise `solver-steps` or `solver-depth` in `[build]` of `flick.toml`", Vec::new())),
        );
    }
}

impl Checker<'_> {
    /// `t` as its signature writes it: a bare type's hidden capture row has
    /// no spelling.
    fn unhide_rows(&self, t: &Type) -> Type {
        match t {
            Type::Captured { ty, captures, .. } | Type::Bounded { ty, captures }
                if self.is_hidden_row(captures) =>
            {
                self.unhide_rows(ty)
            }
            _ => t.map_children(&mut |c| self.unhide_rows(c)),
        }
    }
}
