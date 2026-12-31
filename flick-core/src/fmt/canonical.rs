//! The canonical forms a formatter writes before the layout: the safe
//! fixes of the shorter function forms (`FLICK-T097`) and of the provider
//! lists (`FLICK-T141`) an analysis reports, made and analysed again until
//! none is left. `flick fmt`, the language server and the browser
//! compiler each analyse with what they hold (a project on disk, the open
//! documents, one module) and share this loop.

use crate::diagnostics::{Code, Diagnostic, Edit, apply_fixes, codes};
use crate::source::FileId;

/// How many times the forms are analysed and shortened at most: each pass
/// makes functions strictly shorter or merges blocks, so a fixed point comes
/// long before.
pub const PASSES: usize = 10;

/// The codes whose safe fixes write the canonical forms.
pub const CODES: [Code; 2] = [codes::T097, codes::T141];

/// The edits of the safe [`CODES`] fixes of `diagnostics` in `file`, whose
/// source is `text`; a fix checked against another text is left out.
#[must_use]
pub fn shortenings<'d>(diagnostics: &'d [Diagnostic], file: FileId, text: &str) -> Vec<&'d [Edit]> {
    (diagnostics.iter())
        .filter(|d| CODES.contains(&d.code))
        .flat_map(|d| &d.fixes)
        .filter(|fix| fix.safe && fix.edits.first().is_some_and(|e| e.span.file == file))
        .filter(|fix| fix.current(text))
        .map(|fix| fix.edits.as_slice())
        .collect()
}

/// The edits of every safe fix of `diagnostics` in `file`, whose source is
/// `text`, a fix checked against another text aside: what `flick check
/// --fix` makes.
#[must_use]
pub fn safe_fixes<'d>(diagnostics: &'d [Diagnostic], file: FileId, text: &str) -> Vec<&'d [Edit]> {
    (diagnostics.iter())
        .flat_map(|d| &d.fixes)
        .filter(|fix| fix.safe && fix.edits.first().is_some_and(|e| e.span.file == file))
        .filter(|fix| fix.current(text))
        .map(|fix| fix.edits.as_slice())
        .collect()
}

/// A text's diagnostics and the file it was read as.
type Analysis = Option<(Vec<Diagnostic>, FileId)>;

/// `text` in its canonical function forms: `analyze` gives the diagnostics
/// of a text and the file it read it as. `Err` holds the text the passes
/// reached when they were not enough.
pub fn canonical(text: &str, analyze: impl FnMut(&str) -> Analysis) -> Result<String, String> {
    settle(text, analyze, shortenings)
}

/// `text` with every safe fix made, analysed again until none is left, as
/// [`canonical`] does with the shorter forms.
pub fn fixed(text: &str, analyze: impl FnMut(&str) -> Analysis) -> Result<String, String> {
    settle(text, analyze, safe_fixes)
}

fn settle(
    text: &str,
    mut analyze: impl FnMut(&str) -> Analysis,
    select: for<'d> fn(&'d [Diagnostic], FileId, &str) -> Vec<&'d [Edit]>,
) -> Result<String, String> {
    let mut current = text.to_owned();
    for _ in 0..PASSES {
        let Some((diagnostics, file)) = analyze(&current) else {
            return Ok(current);
        };
        let fixes = select(&diagnostics, file, &current);
        if fixes.is_empty() {
            return Ok(current);
        }
        current = apply_fixes(&current, fixes);
    }
    Err(current)
}

#[cfg(test)]
mod tests {
    use super::{PASSES, canonical};
    use crate::diagnostics::{Cost, Diagnostic, Edit, Fix, Rewrite, Safety, codes};
    use crate::source::{FileId, SourceMap, Span};

    fn shorten(file: FileId, at: u32, with: &str) -> Diagnostic {
        let mut d = Diagnostic::error(codes::T097, "shorter", Span::new(file, at, at + 1));
        d.fixes.push(Fix {
            message: "write it".into(),
            edits: vec![Edit {
                span: Span::new(file, at, at + 1),
                replacement: with.into(),
            }],
            safe: true,
            rewrite: None,
        });
        d
    }

    #[test]
    fn shortens_until_no_fix_is_left_and_reports_a_loop_that_never_settles() {
        let file = SourceMap::default().add("a.fl", "");
        // each pass shortens one `x`: two passes, then a fixed point
        let settled = canonical("xx", |text| {
            let at = text.find('x');
            Some((
                at.map(|at| shorten(file, u32::try_from(at).unwrap_or(0), "y"))
                    .into_iter()
                    .collect(),
                file,
            ))
        });
        assert_eq!(settled, Ok("yy".to_owned()));
        let mut passes = 0;
        let unsettled = canonical("a", |_| {
            passes += 1;
            Some((vec![shorten(file, 0, "a")], file))
        });
        assert_eq!(unsettled, Err("a".to_owned()));
        assert_eq!(passes, PASSES);
    }

    #[test]
    fn a_rewrite_checked_against_other_text_is_not_made() {
        let file = SourceMap::default().add("a.fl", "");
        let stale = |before: &str| {
            let mut d = shorten(file, 0, "y");
            d.fixes[0].rewrite = Some(Rewrite {
                rule: "canonical.operator".into(),
                safety: Safety::DesugaringEquivalent,
                costs: [Cost { tokens: 2, rank: 9 }, Cost { tokens: 1, rank: 2 }],
                before: before.to_owned(),
            });
            d
        };
        assert_eq!(
            canonical("x", |_| Some((vec![stale("z")], file))),
            Ok("x".to_owned())
        );
        // the same rewrite on the text it was checked against is made
        let made = canonical("x", |text| {
            Some((
                vec![stale("x")]
                    .into_iter()
                    .filter(|_| text == "x")
                    .collect(),
                file,
            ))
        });
        assert_eq!(made.as_deref(), Ok("y"));
    }
}
