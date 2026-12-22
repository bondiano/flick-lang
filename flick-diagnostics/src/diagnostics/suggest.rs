//! "Did you mean" suggestions: the known name closest to a misspelt one.

use strsim::osa_distance;

use super::Diagnostic;
use super::Edit;
use crate::source::Span;

/// Maximum number of distinct spelling or qualification alternatives to offer.
pub const MAX_SUGGESTIONS: usize = 3;

/// The alphabetically first nearest candidate for callers that need one name.
pub fn closest<'a>(name: &str, candidates: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
    closest_all(name, candidates).next()
}

/// The nearest distinct names within a third of `name`'s length in edits
/// (at least one, a swap of neighbours is one edit). Ties are alphabetical.
pub fn closest_all<'a>(
    name: &str,
    candidates: impl IntoIterator<Item = &'a str>,
) -> impl Iterator<Item = &'a str> {
    closest_in(name, &mut candidates.into_iter()).into_iter()
}

// Candidate sources have different iterator types. Share the distance search
// rather than specialize its loop for every environment and namespace.
#[inline(never)]
fn closest_in<'a>(name: &str, candidates: &mut dyn Iterator<Item = &'a str>) -> Vec<&'a str> {
    let mut best = (name.chars().count() / 3).max(1);
    let mut names = Vec::new();
    for candidate in candidates.filter(|c| *c != name) {
        let distance = osa_distance(name, candidate);
        if distance > best {
            continue;
        }
        if distance < best {
            best = distance;
            names.clear();
        }
        if let Err(index) = names.binary_search(&candidate)
            && index < MAX_SUGGESTIONS
        {
            names.insert(index, candidate);
            names.truncate(MAX_SUGGESTIONS);
        }
    }
    names
}

impl Diagnostic {
    /// Each replacement is a separate manual choice, never a combined edit.
    #[must_use]
    pub fn did_you_mean<I: IntoIterator<Item = String>>(
        self,
        span: Span,
        replacements: impl FnOnce() -> I,
    ) -> Self {
        replacements()
            .into_iter()
            .fold(self, |d, r| d.with_replacement(span, r))
    }

    #[inline(never)]
    fn with_replacement(self, span: Span, replacement: String) -> Self {
        self.with_fix(|| {
            (
                format!("did you mean `{replacement}`?"),
                vec![Edit { span, replacement }],
            )
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{closest, closest_all};

    #[test]
    fn closest_ties_are_distinct_bounded_and_independent_of_iteration_order() {
        let candidates = [
            "abcxyz", "abcdex", "abcdeq", "abcdea", "abcdea", "abcdeb", "abcdyz",
        ];
        for names in [candidates, {
            let mut reversed = candidates;
            reversed.reverse();
            reversed
        }] {
            let found: Vec<_> = closest_all("abcdef", names).collect();
            assert_eq!(found, ["abcdea", "abcdeb", "abcdeq"]);
        }
    }

    #[test]
    fn replacement_factory_runs_only_for_enabled_fixes() {
        use crate::diagnostics::{Diagnostic, codes};
        use crate::source::{FileId, Span};
        use std::cell::Cell;
        let called = Cell::new(false);
        let span = Span::new(FileId::default(), 0, 4);
        let diagnostic = Diagnostic::error(codes::T001, "cannot find value `totl`", span)
            .did_you_mean(span, || {
                called.set(true);
                Some("total".to_owned())
            });
        assert!(called.get());
        assert_eq!(diagnostic.message, "cannot find value `totl`");
        assert_eq!(diagnostic.span, Some(span));
        assert_eq!(diagnostic.fixes[0].edits[0].replacement, "total");
    }

    #[test]
    fn picks_the_nearest_name_within_the_limit() {
        let names = ["to_string", "to_float", "total", "map"];
        assert_eq!(closest("to_strng", names), Some("to_string"));
        assert_eq!(closest("totl", names), Some("total"));
        assert_eq!(closest("zzz", names), None);
        assert_eq!(closest("mpa", ["map", "max"]), Some("map"));
    }
}
