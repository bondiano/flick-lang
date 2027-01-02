use std::borrow::Cow;
use std::cmp::{Ordering, Reverse};

use serde::{Deserialize, Serialize};

use crate::source::Span;

use super::{Code, codes};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Severity {
    Error,
    Warning,
    Note,
}

/// Its serialized form is what a cache keeps, not what `render` prints.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub code: Code,
    pub severity: Severity,
    pub message: String,
    /// `None` for project/CLI diagnostics that have no source location.
    pub span: Option<Span>,
    pub related: Vec<Related>,
    /// The checker relied on an error type while forming this diagnostic.
    pub(crate) incomplete: bool,
    pub fixes: Vec<Fix>,
    /// Values with which a contract does not hold.
    pub counterexample: Option<Box<Counterexample>>,
}

/// Values as the source would write them, each with its name.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Counterexample {
    /// The parameters of the function, in their order. One that is missing may
    /// have any value.
    pub arguments: Vec<(String, String)>,
    /// The functions that it calls, with a result that the contract of each
    /// allows: no input, and maybe never returned.
    pub calls: Vec<(String, String)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Related {
    pub span: Span,
    pub message: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Fix {
    pub message: String,
    pub edits: Vec<Edit>,
    /// Keeps the program's meaning, so `flick check --fix` applies it.
    pub safe: bool,
    /// The evidence of a canonical rewrite, for a fix that is one.
    pub rewrite: Option<Rewrite>,
}

/// What a canonical rewrite records so that every caller, `flick check
/// --fix`, `flick fmt` and the editor, can check it before making it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Rewrite {
    /// The stable id of the rule, such as `canonical.operator-section`.
    pub rule: Cow<'static, str>,
    pub safety: Safety,
    /// The cost of the written form and of its replacement; the second is
    /// strictly less.
    pub costs: [Cost; 2],
    /// The text the fix's one edit replaces, as it was checked: a source
    /// that no longer reads it there is stale.
    pub before: String,
}

/// Why a rewrite keeps the program's meaning. The first two may be made
/// without asking; the last two only on a user's request.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Safety {
    /// Both forms desugar to the same function.
    DesugaringEquivalent,
    /// The typed program shows them equal.
    ProvenSafe,
    /// A change of meaning or of evaluation the user chooses.
    ManualRefactoring,
    Unsupported,
}

impl Safety {
    pub fn automatic(self) -> bool {
        matches!(self, Safety::DesugaringEquivalent | Safety::ProvenSafe)
    }
}

/// A form's cost: its tokens, then the rank of its family, compared in
/// that order.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Cost {
    pub tokens: u32,
    pub rank: u8,
}

impl Fix {
    /// Whether `text`, the source of the fix's file, still reads what the
    /// rewrite was checked against; a fix without a rewrite has nothing to
    /// compare.
    pub fn current(&self, text: &str) -> bool {
        let Some(rewrite) = &self.rewrite else {
            return true;
        };
        let [edit] = &self.edits[..] else {
            return false;
        };
        text.get(edit.span.range()) == Some(rewrite.before.as_str())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Edit {
    pub span: Span,
    pub replacement: String,
}

impl Diagnostic {
    /// Sorts by where each stands in its file, those of no place first; one
    /// function, so the sort is compiled once.
    #[inline(never)]
    pub fn sort_by_span(diagnostics: &mut [Diagnostic]) {
        sort_dyn(diagnostics, &mut |a, b| {
            a.span
                .map(|s| (s.start, s.end))
                .cmp(&b.span.map(|s| (s.start, s.end)))
        });
    }

    #[inline(never)]
    pub fn new(code: Code, severity: Severity, message: impl Into<String>) -> Self {
        Diagnostic {
            code,
            severity,
            message: message.into(),
            span: None,
            related: Vec::new(),
            incomplete: false,
            fixes: Vec::new(),
            counterexample: None,
        }
    }

    #[inline(never)]
    pub fn error(code: Code, message: impl Into<String>, span: Span) -> Self {
        Diagnostic::new(code, Severity::Error, message).with_span(span)
    }

    /// A warning about code nothing uses: an import, a variable, a private
    /// definition. Editors grey such code out.
    pub fn unnecessary(&self) -> bool {
        [
            codes::R012,
            codes::R013,
            codes::R014,
            codes::R020,
            codes::T059,
            codes::T092,
        ]
        .contains(&self.code)
    }

    #[must_use]
    #[cfg_attr(target_arch = "wasm32", inline(never))]
    pub fn with_span(self, span: Span) -> Self {
        Diagnostic {
            span: Some(span),
            ..self
        }
    }

    #[must_use]
    #[inline(never)]
    pub fn with_related(mut self, span: Span, message: impl Into<String>) -> Self {
        self.related.push(Related {
            span,
            message: message.into(),
        });
        self
    }

    /// `d` with another severity, keeping its other fields.
    #[must_use]
    pub fn with_severity(mut self, severity: Severity) -> Self {
        self.severity = severity;
        self
    }
    #[must_use]
    pub fn with_incomplete(mut self, incomplete: bool) -> Self {
        self.incomplete = incomplete;
        self
    }

    /// Whether the checker relied on an error type while forming it.
    pub fn incomplete(&self) -> bool {
        self.incomplete
    }

    /// `f` of every span it holds, for a cache that names files its own way.
    pub fn each_span_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        self.span.iter_mut().for_each(&mut *f);
        self.related.iter_mut().for_each(|r| f(&mut r.span));
        for fix in &mut self.fixes {
            fix.edits.iter_mut().for_each(|e| f(&mut e.span));
        }
    }

    /// Builds a suggested fix only when diagnostic fixes are enabled.
    #[must_use]
    pub fn with_fix<M: Into<String>>(self, fix: impl FnOnce() -> (M, Vec<Edit>)) -> Self {
        self.attach_fix(false, fix)
    }

    /// [`Self::with_fix`] for a fix that `flick check --fix` applies.
    #[must_use]
    pub fn with_safe_fix<M: Into<String>>(self, fix: impl FnOnce() -> (M, Vec<Edit>)) -> Self {
        self.attach_fix(true, fix)
    }

    fn attach_fix<M: Into<String>>(self, safe: bool, fix: impl FnOnce() -> (M, Vec<Edit>)) -> Self {
        let (message, edits) = fix();
        self.push_fix(safe, message.into(), edits)
    }

    // Fix factories have distinct closure types at each diagnostic site.
    // Share attachment after the lazy factory has produced its payload.
    #[inline(never)]
    fn push_fix(mut self, safe: bool, message: String, edits: Vec<Edit>) -> Self {
        self.fixes.push(Fix {
            message,
            edits,
            safe,
            rewrite: None,
        });
        self
    }

    /// A canonical rewrite: one edit, safe when `rewrite`'s safety lets it
    /// be made without asking.
    #[must_use]
    pub fn with_rewrite(mut self, message: String, edit: Edit, rewrite: Rewrite) -> Self {
        self.fixes.push(Fix {
            message,
            edits: vec![edit],
            safe: rewrite.safety.automatic(),
            rewrite: Some(rewrite),
        });
        self
    }
}

/// `text` with `fixes` made, each whole or not at all: a fix with an edit
/// that overlaps one of a fix taken before it is left out, for a later pass.
pub fn apply_fixes(text: &str, fixes: Vec<&[Edit]>) -> String {
    let mut out = text.to_owned();
    for edit in taken(fixes) {
        out.replace_range(edit.span.range(), &edit.replacement);
    }
    out
}

/// The edits of `fixes`, last first, each fix whole or not at all: one with
/// an edit that overlaps an edit of a fix already taken is left out.
pub fn taken(fixes: Vec<&[Edit]>) -> Vec<&Edit> {
    let overlaps = |a: &Edit, b: &Edit| {
        a.span.start < b.span.end && b.span.start < a.span.end
            || a.span.start == b.span.start && a.span.end == b.span.end
    };
    let mut taken: Vec<&Edit> = Vec::new();
    for fix in fixes {
        if !fix.iter().any(|e| taken.iter().any(|t| overlaps(e, t))) {
            taken.extend(fix);
        }
    }
    sort_dyn(&mut taken, &mut |a, b| {
        Reverse((a.span.start, a.span.end)).cmp(&Reverse((b.span.start, b.span.end)))
    });
    taken
}

fn sort_dyn<T>(slice: &mut [T], cmp: &mut dyn FnMut(&T, &T) -> Ordering) {
    slice.sort_by(cmp);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::{FileId, SourceMap};
    use std::cell::Cell;
    use std::slice;

    #[test]
    fn fix_factories_preserve_the_primary_diagnostic() {
        let called = Cell::new(0);
        let span = Span::new(FileId::default(), 1, 4);
        let diagnostic = Diagnostic::error(codes::T001, "cannot find value `totl`", span)
            .with_related(span, "used here")
            .with_fix(|| {
                called.set(called.get() + 1);
                (
                    "did you mean `total`?",
                    vec![Edit {
                        span,
                        replacement: "total".into(),
                    }],
                )
            })
            .with_safe_fix(|| {
                called.set(called.get() + 1);
                (
                    "remove the annotation",
                    vec![Edit {
                        span,
                        replacement: String::new(),
                    }],
                )
            });
        assert_eq!(diagnostic.code, codes::T001);
        assert_eq!(diagnostic.severity, Severity::Error);
        assert_eq!(diagnostic.message, "cannot find value `totl`");
        assert_eq!(diagnostic.span, Some(span));
        assert_eq!(
            diagnostic.related,
            [Related {
                span,
                message: "used here".into()
            }]
        );
        assert_eq!(called.get(), 2);
        assert_eq!(diagnostic.fixes[0].edits[0].replacement, "total");
        assert!(!diagnostic.fixes[0].safe);
        assert_eq!(diagnostic.fixes[1].edits[0].replacement, "");
        assert!(diagnostic.fixes[1].safe);
    }

    #[test]
    fn a_cache_gives_back_the_diagnostic_it_kept() {
        let span = Span::new(FileId::new(3), 1, 4);
        let edit = Edit {
            span,
            replacement: "f".into(),
        };
        let rewrite = Rewrite {
            rule: "canonical.reference".into(),
            safety: Safety::ProvenSafe,
            costs: [Cost { tokens: 3, rank: 1 }, Cost { tokens: 1, rank: 0 }],
            before: "fun".into(),
        };
        let plugin = codes::plugin("some-plugin", "L001").expect("a plugin's code");
        for code in (codes::REGISTRY.iter().map(|info| info.code)).chain([plugin]) {
            let mut kept = Diagnostic::new(code, Severity::Warning, "said")
                .with_span(span)
                .with_related(span, "here")
                .with_incomplete(true)
                .with_rewrite("write `f`".into(), edit.clone(), rewrite.clone());
            let json = serde_json::to_string(&kept).expect("a diagnostic to keep");
            let mut back: Diagnostic = serde_json::from_str(&json).expect("a kept diagnostic");
            assert_eq!(back, kept);
            let mut places = 0;
            for d in [&mut kept, &mut back] {
                d.each_span_mut(&mut |span| {
                    places += 1;
                    span.file = FileId::default();
                });
            }
            assert_eq!(places, 6);
            assert!(!format!("{back:?}").contains("FileId(3)"));
        }
    }

    #[test]
    fn apply_fixes_takes_each_fix_whole_or_not_at_all() {
        let file = SourceMap::default().add("a.fl", "");
        let edit = |start, end, replacement: &str| Edit {
            span: Span::new(file, start, end),
            replacement: replacement.to_owned(),
        };
        let (a, b, c) = (edit(5, 9, ""), edit(19, 23, ""), edit(17, 20, "x"));
        let text = "let a : T = 1\nlet b : T = 2";
        assert_eq!(
            apply_fixes(
                text,
                vec![
                    slice::from_ref(&a),
                    slice::from_ref(&c),
                    slice::from_ref(&b)
                ]
            ),
            "let a = 1\nletx: T = 2"
        );
        // the fix of `c` and `a` overlaps the one of `b`, so none of it is made
        assert_eq!(
            apply_fixes(text, vec![&[b], &[c, a]]),
            "let a : T = 1\nlet b = 2"
        );
    }
}
