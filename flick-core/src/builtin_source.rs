//! Build-time removal of embedded builtin documentation, never user sources.

use std::fmt;

use crate::diagnostics::Diagnostic;
use crate::source::{FileId, Span};
use crate::syntax::{kind::SyntaxKind as K, lexer};

#[derive(Debug)]
pub enum Error {
    Lexical(Vec<Diagnostic>),
    CliHelp(Span),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lexical(diagnostics) => {
                for (i, diagnostic) in diagnostics.iter().enumerate() {
                    if i != 0 {
                        f.write_str("; ")?;
                    }
                    write!(f, "{}: {}", diagnostic.code, diagnostic.message)?;
                    if let Some(span) = diagnostic.span {
                        write!(f, " (bytes {}..{})", span.start, span.end)?;
                    }
                }
                Ok(())
            }
            Self::CliHelp(span) => write!(
                f,
                "builtin `cli` at bytes {}..{} uses documentation as runtime help; preserve that help before disabling builtin-docs",
                span.start, span.end,
            ),
        }
    }
}

fn is_collapsible_trivia(kind: K) -> bool {
    matches!(
        kind,
        K::Whitespace | K::Newline | K::DocComment | K::LineComment
    )
}

pub fn without_docs(text: &str) -> Result<String, Error> {
    let file = FileId::default();
    let (tokens, diagnostics) = lexer::lex(text, file);
    if !diagnostics.is_empty() {
        return Err(Error::Lexical(diagnostics));
    }
    // `cli "name" { … }` takes the help of its clauses from their `///`
    let words: Vec<_> = tokens.iter().filter(|t| !t.kind.is_trivia()).collect();
    if let Some(w) = words.windows(2).find(|w| {
        w[0].kind == K::Ident
            && &text[w[0].start as usize..w[0].end as usize] == "cli"
            && w[1].kind == K::String
    }) {
        return Err(Error::CliHelp(Span::new(file, w[0].start, w[0].end)));
    }
    let mut stripped = String::with_capacity(text.len());
    let mut i = 0;
    while i < tokens.len() {
        if !is_collapsible_trivia(tokens[i].kind) {
            let token = tokens[i];
            stripped.push_str(&text[token.start as usize..token.end as usize]);
            i += 1;
            continue;
        }
        let start = i;
        while i < tokens.len() && is_collapsible_trivia(tokens[i].kind) {
            i += 1;
        }
        let run = &tokens[start..i];
        let newline_count = run.iter().filter(|t| t.kind == K::Newline).count();
        if newline_count <= 2 {
            for token in run {
                if !matches!(token.kind, K::DocComment | K::LineComment) {
                    stripped.push_str(&text[token.start as usize..token.end as usize]);
                }
            }
        } else {
            let first_nl = run
                .iter()
                .position(|t| t.kind == K::Newline)
                .expect("newline_count > 2");
            let second_nl = first_nl
                + 1
                + run[first_nl + 1..]
                    .iter()
                    .position(|t| t.kind == K::Newline)
                    .expect("newline_count > 2");
            let last_nl = run
                .iter()
                .rposition(|t| t.kind == K::Newline)
                .expect("newline_count > 2");
            for token in &run[..first_nl] {
                if token.kind == K::Whitespace {
                    stripped.push_str(&text[token.start as usize..token.end as usize]);
                }
            }
            let nl1 = run[first_nl];
            let nl2 = run[second_nl];
            stripped.push_str(&text[nl1.start as usize..nl1.end as usize]);
            stripped.push_str(&text[nl2.start as usize..nl2.end as usize]);
            for token in &run[last_nl + 1..] {
                if token.kind == K::Whitespace {
                    stripped.push_str(&text[token.start as usize..token.end as usize]);
                }
            }
        }
    }
    Ok(stripped)
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};

    use super::*;
    use crate::diagnostics::codes;
    use crate::source::SourceMap;

    #[test]
    fn strips_only_doc_tokens_and_preserves_code_locations() {
        let text = concat!(
            "/// Документация 😀\r\n",
            "module Probe exposing (..)\r\n",
            "//// ordinary /// comment\r\n",
            "// line comment 1\r\n",
            "// line comment 2\r\n",
            "\r\n",
            "/* outer /// cli\r\n\r\n\r\n  /* nested /// */ end */\r\n",
            "  /// member λ\r\n",
            r#"let escaped = "é /// \" \\ \u{1F600}""#,
            "\r\n",
            "let triple = \"\"\"\r\n/// literal 😀\r\n\r\n\r\n// not stripped\r\n\"\"\"\r\n",
            "let raw = r##\"/// raw \\q\r\n\r\n\r\n/// still raw\"##\r\n",
            "let cli_name = \"cli\" /// trailing help\r\n",
            "  /// doc 1\r\n",
            "  /// doc 2\r\n",
            "  /// doc 3\r\n",
            "  let indented = 1 // eol\r\n",
            "/// end",
        );
        let expected = concat!(
            "\r\n",
            "module Probe exposing (..)\r\n",
            "\r\n",
            "/* outer /// cli\r\n\r\n\r\n  /* nested /// */ end */\r\n",
            "  \r\n",
            r#"let escaped = "é /// \" \\ \u{1F600}""#,
            "\r\n",
            "let triple = \"\"\"\r\n/// literal 😀\r\n\r\n\r\n// not stripped\r\n\"\"\"\r\n",
            "let raw = r##\"/// raw \\q\r\n\r\n\r\n/// still raw\"##\r\n",
            "let cli_name = \"cli\" \r\n",
            "\r\n",
            "  let indented = 1 \r\n",
        );
        let stripped = without_docs(text).expect("valid builtin text");
        assert_eq!(stripped, expected);
        assert_eq!(
            without_docs(&stripped).expect("stripped builtin text"),
            stripped
        );

        let mut sources = SourceMap::default();
        let before = sources.add("before.fl", text);
        let after = sources.add("after.fl", stripped.as_str());
        let (before_tokens, errors) = lexer::lex(text, before);
        assert!(errors.is_empty());
        let (after_tokens, errors) = lexer::lex(&stripped, after);
        assert!(errors.is_empty());
        let code = |tokens: Vec<lexer::RawToken>| {
            tokens
                .into_iter()
                .filter(|token| !token.kind.is_trivia())
                .collect::<Vec<_>>()
        };
        let before_tokens = code(before_tokens);
        let after_tokens = code(after_tokens);
        assert_eq!(before_tokens.len(), after_tokens.len());
        for (a, b) in before_tokens.iter().zip(after_tokens.iter()) {
            assert_eq!(a.kind, b.kind);
            assert_eq!(
                &text[a.start as usize..a.end as usize],
                &stripped[b.start as usize..b.end as usize],
            );
        }
        // Only one block comment should remain; no doc or line comments.
        let (after_all, _) = lexer::lex(&stripped, after);
        assert!(
            !after_all
                .iter()
                .any(|t| matches!(t.kind, K::DocComment | K::LineComment))
        );
        assert_eq!(
            after_all
                .iter()
                .filter(|t| t.kind == K::BlockComment)
                .count(),
            1
        );
    }

    #[test]
    fn returns_real_lexical_diagnostics_without_stripping_first() {
        for (text, code) in [
            ("/// header\nlet x = \"\\q\"", codes::S005),
            ("/// header\nlet x = r#\"open", codes::S004),
            ("/// header\n/* open", codes::S004),
            ("/// header\n\tlet x = 1", codes::S009),
        ] {
            let Error::Lexical(actual) = without_docs(text).expect_err("invalid builtin text")
            else {
                panic!("expected real lexical diagnostics for {text:?}");
            };
            let (_, expected) = lexer::lex(text, FileId::default());
            assert_eq!(actual.len(), expected.len());
            assert_eq!(actual[0].code, code);
            for (a, b) in actual.iter().zip(expected.iter()) {
                assert_eq!((a.code, &a.message, a.span), (b.code, &b.message, b.span));
            }
        }
    }

    #[test]
    fn rejects_cli_help_but_not_cli_in_literals_or_comments() {
        let text = "/// help\nlet command = cli \"demo\" {}";
        let Error::CliHelp(span) = without_docs(text).expect_err("semantic CLI documentation")
        else {
            panic!("builtin CLI help must not be silently removed");
        };
        assert_eq!(&text[span.range()], "cli");
        let text = "let word = \"cli ///\"\n/* cli /// */\n//// cli";
        assert_eq!(
            without_docs(text).expect("literal and ordinary comments"),
            "let word = \"cli ///\"\n/* cli /// */\n"
        );
    }

    #[test]
    fn without_docs_handles_crlf_triple_quotes_raw_strings_and_block_comments() {
        let text = concat!(
            "// bof 1\r\n",
            "// bof 2\r\n",
            "// bof 3\r\n",
            "/// bof doc\r\n",
            "module Edge exposing (..)\r\n\r\n\r\n\r\n",
            "let multi = \"\"\"\r\n\r\n\r\n\r\n/// keep\r\n// keep\r\n\"\"\"\r\n",
            "let raw = r##\"\n\n\n\n // not comment\n\n\n\"##\r\n",
            "/* // inside \n\n\n\n /* nested // */ \n\n\n */\r\n\r\n\r\n\r\n",
            "let x = 1\r\n",
            "// eof 1\r\n",
            "// eof 2\r\n",
            "// eof 3",
        );
        let stripped = without_docs(text).expect("edge fixture strips cleanly");
        assert!(stripped.contains("\"\"\"\r\n\r\n\r\n\r\n/// keep\r\n// keep\r\n\"\"\""));
        assert!(stripped.contains("r##\"\n\n\n\n // not comment\n\n\n\"##"));
        assert!(stripped.contains("/* // inside \n\n\n\n /* nested // */ \n\n\n */"));
        assert!(stripped.contains("module Edge exposing (..)\r\n\r\nlet multi"));
        assert!(stripped.contains("*/\r\n\r\nlet x = 1\r\n"));
        assert!(!stripped.contains("bof 1"));
        assert!(!stripped.contains("eof 1"));
        assert!(!stripped.contains("\r\n\r\n\r\n\r\nlet multi"));
        assert_eq!(without_docs(&stripped).expect("idempotent"), stripped);
    }

    #[test]
    fn without_docs_is_idempotent_and_preserves_tokens_across_all_package_sources() {
        fn collect_fl(dir: &Path, out: &mut Vec<PathBuf>) {
            for entry in fs::read_dir(dir).expect("read packages dir") {
                let path = entry.expect("dir entry").path();
                if path.is_dir() {
                    collect_fl(&path, out);
                } else if path.extension().is_some_and(|e| e == "fl") {
                    out.push(path);
                }
            }
        }
        let packages_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages");
        let mut files = Vec::new();
        collect_fl(&packages_dir, &mut files);
        files.sort();
        assert!(!files.is_empty(), "expected .fl files in packages/");

        let mut stripped_count = 0usize;
        for path in files {
            let source = fs::read_to_string(&path).expect("read .fl source");
            match without_docs(&source) {
                Err(Error::CliHelp(_)) => {
                    assert!(
                        source.contains("cli "),
                        "unexpected CliHelp for {}",
                        path.display()
                    );
                }
                Err(err) => panic!("unexpected error stripping {}: {err}", path.display()),
                Ok(stripped) => {
                    stripped_count += 1;
                    let twice = without_docs(&stripped).expect("second without_docs succeeds");
                    assert_eq!(
                        twice,
                        stripped,
                        "without_docs is not idempotent for {}",
                        path.display()
                    );
                    let (before, before_errs) = lexer::lex(&source, FileId::default());
                    let (after, after_errs) = lexer::lex(&stripped, FileId::default());
                    assert!(
                        before_errs.is_empty(),
                        "{}: {:?}",
                        path.display(),
                        before_errs
                    );
                    assert!(
                        after_errs.is_empty(),
                        "{}: {:?}",
                        path.display(),
                        after_errs
                    );
                    assert!(
                        !after
                            .iter()
                            .any(|t| matches!(t.kind, K::DocComment | K::LineComment)),
                        "doc/line comments survived in {}",
                        path.display()
                    );
                    let before_code: Vec<_> = before
                        .iter()
                        .filter(|t| !t.kind.is_trivia())
                        .map(|t| (t.kind, &source[t.start as usize..t.end as usize]))
                        .collect();
                    let after_code: Vec<_> = after
                        .iter()
                        .filter(|t| !t.kind.is_trivia())
                        .map(|t| (t.kind, &stripped[t.start as usize..t.end as usize]))
                        .collect();
                    assert_eq!(
                        before_code,
                        after_code,
                        "non-trivia token mismatch in {}",
                        path.display()
                    );
                }
            }
        }
        assert!(
            stripped_count > 100,
            "expected > 100 package .fl files, got {stripped_count}"
        );
    }
}
