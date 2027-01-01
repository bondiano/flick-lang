//! Reporting a hold whose bound lacks what it holds: `FLICK-G001` where the
//! bound is written, `FLICK-G002` where it was inferred or a scope ends.

use super::owner::{BARE_FUNCTION, BARE_FUNCTION_ADVICE};
use super::solve::{OWNER_ADVICE, Summary};
use super::{DeferredHold, Hold, Visible, is_owner_atom};
use crate::diagnostics::{Diagnostic, Edit, codes};
use crate::types::kinds::Kind;
use crate::types::ty::{self, Norm, Type};
use crate::types::{Checker, Elem};

impl Checker<'_> {
    /// An inferred qualifier lacks only what its value takes out of a scope;
    /// a written one lacks what it does not allow.
    pub(super) fn report_hold(&mut self, hold: &Hold, atom: &Type, bound: &Norm) {
        let label = if is_owner_atom(atom) {
            Elem::Owner
        } else {
            ty::capture_label(atom).unwrap_or_else(|| Elem::named(""))
        };
        let holder = hold
            .held
            .iter()
            .find(|(_, ty)| self.captures_of(ty).get(&label).is_some())
            .and_then(|(name, _)| name.clone());
        let (region, scope) = self.describe(atom);
        let subject = match &holder {
            Some(name) => format!("this {} uses `{name}`, which holds {region}", hold.what),
            None => format!("this {} holds {region}", hold.what),
        };
        if self.diagnostics.iter().any(|d| {
            d.span
                .is_some_and(|s| s.start <= hold.span.start && hold.span.end <= s.end)
                && [codes::G001, codes::G002].contains(&d.code)
        }) {
            return;
        }
        let reader = matches!(atom, Type::Skolem(s) if self.cx.regions.lent.contains(s));
        // storage only its owner may use is no matter of a scope: whatever
        // bound the qualifier, the value's type says it holds none
        let expected = match &hold.expected {
            Some(expected) if is_owner_atom(atom) => Some(expected),
            expected => expected.as_ref().filter(|_| hold.written),
        };
        if is_owner_atom(atom) && expected.is_none() {
            let allowed = self.owner_bound_text(bound);
            self.diagnostics.push(
                Diagnostic::error(
                    codes::G001,
                    format!("{subject}, but its qualifier {allowed}"),
                    hold.span,
                )
                .with_fix(|| (OWNER_ADVICE.to_owned(), Vec::new())),
            );
            return;
        }
        let diagnostic = match expected {
            None if reader => Diagnostic::error(
                codes::G002,
                format!("{subject}, so it cannot leave the function that lent the reader"),
                hold.span,
            )
            .with_fix(|| {
                (
                    "build a list with `[for …]`, or iterate the sequence in that function",
                    Vec::new(),
                )
            }),
            None if self.handler_region(atom) => Diagnostic::error(
                codes::G002,
                format!("{subject}: `resume` stays in the arms of its handler"),
                hold.span,
            ),
            None => Diagnostic::error(
                codes::G002,
                format!("{subject}, so it cannot leave the `scope` that owns the region"),
                hold.span,
            ),
            Some(expected) => {
                let allowed = self.owner_bound_text(bound);
                // the bound of a variable is of the whole value, not of its type
                let whole = matches!(hold.visible, Visible::Regions);
                let shown = if whole {
                    self.whnf_captured(expected).0
                } else {
                    expected.clone()
                };
                let what = format!("the expected type `{}`", self.show_exact(&shown));
                let mut edits = Vec::new();
                let advice = self.hold_advice(hold, atom, reader, whole, &mut edits);
                Diagnostic::error(
                    codes::G001,
                    format!("{subject}, but {what} {allowed}"),
                    hold.span,
                )
                .with_fix(|| (advice, edits))
            }
        };
        let ends = if self.handler_region(atom) {
            "the handler ends here"
        } else {
            "the region's scope ends here"
        };
        let diagnostic = match scope {
            Some(span) => diagnostic.with_related(span, ends),
            None => diagnostic,
        };
        self.diagnostics.push(diagnostic);
    }
    pub(super) fn report_one_hold(&mut self, hold: &DeferredHold) {
        let Summary {
            hidden: actual,
            bound,
            ..
        } = self.summary(hold);
        // a type with a part that is unknown, which was reported, does not say
        // what its values may hold
        let mut unknown = false;
        if let Some(expected) = &hold.expected {
            (self.store.zonk(expected)).visit(&mut |t| unknown |= *t == Type::Error);
        }
        if unknown || bound.tails.contains(&Type::Error) || actual.tails.contains(&Type::Error) {
            return;
        }
        let lacking: Vec<Type> = actual
                .entries
                .into_iter()
                .filter(|(label, _)| bound.get(label).is_none())
                .map(|(_, atom)| atom)
                // a region never solved comes from an error reported already
                .filter(|atom| !matches!(self.store.resolve(atom), Type::Meta(_)))
                .collect();
        // a body that stands for a native type's binding is G4's to bound
        let trusted =
            || (hold.expected.as_ref()).is_some_and(|ty| self.covers_native(ty, hold.span));
        if let Some(atom) = lacking.first().filter(|_| !trusted()) {
            self.report_hold(hold, atom, &bound);
        }
    }
    /// What a bound allows, as a diagnostic says it.
    pub(super) fn owner_bound_text(&self, bound: &Norm) -> String {
        // storage only its owner may use is what a bare type admits, which
        // the type itself says
        let allowed: Vec<String> = (bound.entries.iter())
            .filter(|(label, _)| *label != Elem::Owner)
            .map(|(_, t)| self.describe(t).0)
            .collect();
        if allowed.is_empty() {
            "holds no captures".to_owned()
        } else {
            format!("allows only {}", allowed.join(", "))
        }
    }

    /// What to do about a value whose qualifier, written or expected, does
    /// not allow `atom`: `edits` receives an edit that adds a region.
    fn hold_advice(
        &self,
        hold: &Hold,
        atom: &Type,
        reader: bool,
        whole: bool,
        edits: &mut Vec<Edit>,
    ) -> String {
        if reader {
            "build a list with `[for …]`, or iterate the sequence in the function that builds it"
                .to_owned()
        } else if is_owner_atom(atom) && hold.what == BARE_FUNCTION {
            BARE_FUNCTION_ADVICE.to_owned()
        } else if is_owner_atom(atom) {
            OWNER_ADVICE.to_owned()
        } else if whole {
            "the qualifier of a type variable bounds the whole value it stands for: pass a value that holds no more".to_owned()
        } else if !self.is_region(atom, &[]) {
            let what = match self.atom_kind(atom, &[]) {
                Some(Kind::ErrorRow) => "the error row",
                _ => "the type variable",
            };
            format!(
                "a qualifier names regions, not {what} `{}`: build the value without what holds it, such as with `match` instead of a callback that uses it",
                self.show_exact(atom)
            )
        } else {
            let region = self.show_exact(atom);
            // shortcut: only a qualifier written in braces gets the edit, not `T` or `T^c`; upgrade when the type of a value leads to where it is written.
            edits.extend(
                self.local_place(&hold.bound)
                    .adding(&region, self.text)
                    .map(|(span, replacement)| Edit { span, replacement }),
            );
            format!("add the region to the qualifier: `T^{{{region}}}`")
        }
    }
}
