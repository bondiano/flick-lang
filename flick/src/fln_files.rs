//! Standalone `.fln` (Flick Literal Notation) checking and formatting helpers
//! shared by CLI commands (`flick check`, `flick fmt`) and `flick lsp`.

use std::ffi::OsStr;
use std::path::Path;

use flick_core::diagnostics::{Diagnostic, codes};
use flick_core::source::{FileId, Span};
use fln::{LayoutOptions, ParseError, format_text_with_options, parse_spanned_recover};

/// Whether `path` has a `.fln` file extension.
#[must_use]
pub fn is_fln_path(path: &Path) -> bool {
    path.extension().and_then(OsStr::to_str) == Some("fln")
}

/// Whether `path` (as a CLI path string) has a `.fln` file extension.
#[must_use]
pub fn is_fln_str(path: &str) -> bool {
    is_fln_path(Path::new(path))
}

fn parse_error_to_diagnostic(file: FileId, len: u32, err: &ParseError) -> Diagnostic {
    let sp = err.span();
    let start = u32::try_from(sp.start).unwrap_or(len).min(len);
    let end = u32::try_from(sp.end).unwrap_or(len).min(len).max(start);
    let msg = if err.expected().is_empty() {
        err.message().to_owned()
    } else {
        format!("{}; expected {}", err.message(), err.expected().join(", "))
    };
    Diagnostic::error(codes::S007, msg, Span::new(file, start, end))
}

/// Parses `.fln` text with recovery and converts syntax errors to Flick diagnostics.
#[must_use]
pub fn parse_diagnostics(file: FileId, source_name: &str, text: &str) -> Vec<Diagnostic> {
    let output = parse_spanned_recover(source_name, text);
    let len = u32::try_from(text.len()).unwrap_or(u32::MAX);
    output
        .errors
        .iter()
        .map(|err| parse_error_to_diagnostic(file, len, err))
        .collect()
}

/// Formats `.fln` text into Flick's canonical layout while preserving comments.
///
/// # Errors
/// Returns syntax diagnostics with source spans when `text` is not valid FLN.
pub fn format_fln(file: FileId, source_name: &str, text: &str) -> Result<String, Vec<Diagnostic>> {
    match format_text_with_options(source_name, text, LayoutOptions::flick()) {
        Ok(mut formatted) => {
            if !formatted.ends_with('\n') {
                formatted.push('\n');
            }
            Ok(formatted)
        }
        Err(err) => {
            let diags = parse_diagnostics(file, source_name, text);
            if diags.is_empty() {
                let len = u32::try_from(text.len()).unwrap_or(u32::MAX);
                Err(vec![parse_error_to_diagnostic(file, len, &err)])
            } else {
                Err(diags)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn format_fln_preserves_interior_and_outer_comments_while_formatting() {
        let input = "// header\nApp.Config {\n  /// doc\n  host   =   \"localhost\" // trailing\n  /* block */\n  port  =  8080u16\n}\n// footer\n";
        let expected = "// header\nApp.Config {\n  /// doc\n  host = \"localhost\" // trailing\n  /* block */\n  port = 8080u16\n}\n// footer\n";
        let formatted = format_fln(FileId::default(), "config.fln", input).expect("valid fln");
        assert_eq!(formatted, expected);
        // Formatting is idempotent.
        let again = format_fln(FileId::default(), "config.fln", &formatted).expect("idempotent");
        assert_eq!(again, expected);
    }

    #[test]
    fn format_fln_reports_syntax_errors_with_s007() {
        let errs = format_fln(FileId::default(), "bad.fln", "{ a = [ }").expect_err("invalid fln");
        assert!(!errs.is_empty());
        assert!(errs.iter().all(|d| d.code == codes::S007));
    }
}
