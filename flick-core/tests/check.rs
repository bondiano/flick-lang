//! Checker fixture harness: `tests/check/pass/**/*.fl` must produce no
//! diagnostics; `tests/check/fail/**/*.fl` declares its expected diagnostics in
//! annotation comments (format in `docs/src/content/docs/contributing/testing.md`). Each directory of
//! `tests/check/projects/` is one project checked as a whole; annotations in
//! any of its files, `#` comments in `flick.toml`, are its expectations.
//! Reports a diff per file.

#[cfg(feature = "native-project")]
#[path = "check/projects.rs"]
mod projects;

#[cfg(feature = "native-project")]
use std::io;
use std::path::Path;
#[cfg(feature = "native-project")]
use std::path::PathBuf;
#[cfg(feature = "native-project")]
use std::slice;
use std::{fmt, fs};

use flick_core::diagnostics::codes::Area;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::fmt::canonical;
use flick_core::implicit_packages::IMPLICIT_PACKAGES;
#[cfg(feature = "native-project")]
use flick_core::project::{self, Host};
use flick_core::source;
use flick_core::source::{FileId, SourceFile, SourceMap};
#[cfg(feature = "native-project")]
use flick_core::syntax::{self, cst::Node, kind::SyntaxKind};
use flick_core::types;
use flick_test_support::{files as fixture_files, par_map};
#[cfg(feature = "native-project")]
use projects::FixtureHost;

/// 1-based `line:col-line:col`, columns in characters, end exclusive.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Pos {
    start: (usize, usize),
    end: (usize, usize),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Expected {
    code: String,
    pos: Option<Pos>,
    /// Substring the diagnostic message must contain (may be empty).
    message: String,
}

impl fmt::Display for Expected {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.code)?;
        if let Some(Pos { start, end }) = self.pos {
            write!(f, " @{}:{}-{}:{}", start.0, start.1, end.0, end.1)?;
        }
        write!(f, " {:?}", self.message)
    }
}

/// Parses annotations; `Err` carries a 1-based line and a reason.
fn parse_annotations(text: &str) -> Result<Vec<Expected>, String> {
    annotations(text, "//")
}

fn annotations(text: &str, comment_prefix: &str) -> Result<Vec<Expected>, String> {
    let mut expected = Vec::new();
    let mut target_line = None;
    for (index, line) in text.lines().enumerate() {
        let number = index + 1;
        let err = |reason: &str| format!("line {number}: {reason}");
        let Some(comment) = line.trim_start().strip_prefix(comment_prefix) else {
            target_line = Some(number);
            continue;
        };
        if let Some(rest) = comment.strip_prefix('~') {
            let (code, rest) = split_word(rest);
            let (pos, message) = match rest.strip_prefix('@') {
                Some(rest) => {
                    let (pos, message) = split_word(rest);
                    (
                        Some(parse_pos(pos).ok_or_else(|| err("bad `@L:C-L:C`"))?),
                        message,
                    )
                }
                None => (None, rest),
            };
            expected.push(annotation(code, pos, message).map_err(|e| err(&e))?);
        } else if comment.trim_start().starts_with('^') {
            let target = target_line.ok_or_else(|| err("`^` annotation has no line above"))?;
            let col = line.chars().position(|c| c == '^').expect("has a caret") + 1;
            let carets = line.chars().skip(col - 1).take_while(|&c| c == '^').count();
            let (code, message) = split_word(
                line.trim_start_matches(|c| c != '^')
                    .trim_start_matches('^'),
            );
            let pos = Pos {
                start: (target, col),
                end: (target, col + carets),
            };
            expected.push(annotation(code, Some(pos), message).map_err(|e| err(&e))?);
        } else {
            target_line = Some(number);
        }
    }
    Ok(expected)
}

fn annotation(code: &str, pos: Option<Pos>, message: &str) -> Result<Expected, String> {
    let plugin = (code.split_once('/')).is_some_and(|(p, c)| codes::plugin(p, c).is_some());
    if !plugin && codes::lookup(code).is_none() {
        return Err(format!("`{code}` is not a registered diagnostic code"));
    }
    Ok(Expected {
        code: code.to_owned(),
        pos,
        message: message.to_owned(),
    })
}

fn split_word(s: &str) -> (&str, &str) {
    let s = s.trim();
    s.split_once(char::is_whitespace)
        .map_or((s, ""), |(word, rest)| (word, rest.trim()))
}

fn parse_pos(s: &str) -> Option<Pos> {
    let lc = |s: &str| {
        let (l, c) = s.split_once(':')?;
        Some((l.parse().ok()?, c.parse().ok()?))
    };
    let (start, end) = s.split_once('-')?;
    Some(Pos {
        start: lc(start)?,
        end: lc(end)?,
    })
}

fn to_pos(file: &SourceFile, start: u32, end: u32) -> Pos {
    let lc = |offset: u32| {
        let (line, _) = file.line_col(offset);
        let line_start = file.line_start(line).expect("line exists") as usize;
        let col = file.text[line_start..offset as usize].chars().count();
        (line as usize + 1, col + 1)
    };
    Pos {
        start: lc(start),
        end: lc(end),
    }
}

/// Warnings about unused code, checked only in files that mention the
/// code: fixtures of other rules bind names they never use.
const UNUSED: [&str; 3] = ["FLICK-R012", "FLICK-R013", "FLICK-R014"];

/// Unused-code warnings, and in syntax fixtures every diagnostic of a later
/// phase, count only in files that mention their code.
fn opted_out(sources: &SourceMap, d: &Diagnostic) -> bool {
    let code = d.code.to_string();
    let Some(file) = d.span.map(|s| sources.get(s.file)) else {
        return false;
    };
    let syntax_fixture = file.path.contains("fail/syntax/") && d.code.area != Area::Syntax;
    (UNUSED.contains(&code.as_str()) || syntax_fixture) && !file.text.contains(&code)
}

/// Matches diagnostics against expectations; returns the diff lines.
fn diff(sources: &SourceMap, actual: &[&Diagnostic], expected: Vec<Expected>) -> Vec<String> {
    let mut missing = expected;
    let mut unexpected = Vec::new();
    for d in actual.iter().filter(|d| !opted_out(sources, d)) {
        let pos = d.span.map(|s| to_pos(sources.get(s.file), s.start, s.end));
        let code = d.code.to_string();
        // help lines read as the message they explain: `message: help`
        let text = d
            .fixes
            .iter()
            .filter(|f| f.edits.is_empty())
            .fold(d.message.clone(), |text, f| {
                format!("{text}: {}", f.message)
            });
        let hit = missing
            .iter()
            .position(|e| e.code == code && e.pos == pos && text.contains(&e.message));
        match hit {
            Some(i) => {
                missing.remove(i);
            }
            None => unexpected.push(Expected {
                code,
                pos,
                message: text,
            }),
        }
    }
    let missing = missing.iter().map(|e| format!("  missing:    {e}"));
    let unexpected = unexpected.iter().map(|e| format!("  unexpected: {e}"));
    missing.chain(unexpected).collect()
}

fn check_fixture(path: &Path, should_fail: bool) -> Vec<String> {
    let mut sources = SourceMap::default();
    let (file, utf8) = sources.add_bytes(
        path.display().to_string(),
        fs::read(path).expect("readable fixture"),
    );
    let mut actual: Vec<_> = utf8.into_iter().collect();
    if actual.is_empty() {
        actual = lone(&mut sources, path, file);
    }
    let expected = match parse_annotations(&sources.get(file).text) {
        Ok(expected) => expected,
        Err(e) => return vec![format!("  bad annotation: {e}")],
    };
    match (should_fail, expected.is_empty()) {
        (true, true) => vec!["  fail fixture declares no expected diagnostics".into()],
        (false, false) => vec!["  pass fixture must not contain annotations".into()],
        _ => diff(&sources, &actual.iter().collect::<Vec<_>>(), expected),
    }
}

/// The diagnostics of checking the file at `path` on its own. Checkout
/// fixtures under `tests/check/{pass,fail}/` explicitly select all official
/// packages; genuine manifest-less runs see only Prelude + `std`.
#[cfg(feature = "native-project")]
fn lone(sources: &mut SourceMap, path: &Path, file: FileId) -> Vec<Diagnostic> {
    struct LoneHost(FixtureHost);
    impl Host for LoneHost {
        fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
            self.0.read(path)
        }
        fn display(&self, path: &Path) -> String {
            self.0.display(path)
        }
        fn packages(&self) -> Option<&'static [&'static str]> {
            Some(IMPLICIT_PACKAGES)
        }
    }
    let tree = syntax::parse(&sources.get(file).text, file).tree;
    if !has_blocks(&tree) {
        return flick_core::check_with_packages(sources, file, IMPLICIT_PACKAGES);
    }
    let host = LoneHost(FixtureHost {
        root: path.parent().unwrap_or(path).to_path_buf(),
    });
    project::check(&host, sources, None, &[path.to_path_buf()])
}

#[cfg(feature = "native-project")]
fn has_blocks(node: &Node) -> bool {
    matches!(node.kind, SyntaxKind::PluginExpr | SyntaxKind::PluginDecl)
        || node.nodes().any(has_blocks)
}

#[cfg(not(feature = "native-project"))]
fn lone(sources: &mut SourceMap, _: &Path, file: FileId) -> Vec<Diagnostic> {
    flick_core::check_with_packages(sources, file, IMPLICIT_PACKAGES)
}

#[test]
fn check_fixtures() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/check");
    let mut cases = Vec::new();
    for (kind, should_fail) in [("pass", false), ("fail", true)] {
        let mut paths = fixture_files(&root.join(kind), "fl");
        paths.sort();
        cases.extend(paths.into_iter().map(|path| (path, should_fail)));
    }
    assert!(
        !cases.is_empty(),
        "no fixtures found under {}",
        root.display()
    );
    let _ = types::builtins();
    let report: Vec<String> = par_map(&cases, |(path, should_fail)| {
        let problems = check_fixture(path, *should_fail);
        if problems.is_empty() {
            return None;
        }
        let name = path
            .strip_prefix(&root)
            .unwrap_or(path)
            .display()
            .to_string();
        Some(format!("{name}:\n{}", problems.join("\n")))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(
        report.is_empty(),
        "fixture mismatches:\n{}",
        report.join("\n")
    );
}

/// Applying every safe `FLICK-T097` fix across `tests/check/fail/lints/`
/// settles and re-checks without errors or remaining T097 reports.
#[test]
fn lint_fixture_t097_fixes_recheck_without_errors() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/check/fail/lints");
    let mut paths = fixture_files(&dir, "fl");
    paths.sort();
    assert!(
        !paths.is_empty(),
        "no lint fixtures found under {}",
        dir.display()
    );
    let _ = types::builtins();
    let mut rewritten = 0usize;
    for path in &paths {
        let original = fs::read_to_string(path).expect("readable lint fixture");
        let name = path.display().to_string();
        let settled = canonical::canonical(&original, |text| {
            let mut sources = SourceMap::default();
            let file = sources.add(name.clone(), text.to_owned());
            let diagnostics = flick_core::check(&sources, file);
            Some((diagnostics, file))
        })
        .unwrap_or_else(|unsettled| {
            panic!(
                "T097 fixes did not settle for {}:\n{unsettled}",
                path.display()
            )
        });
        if settled != original {
            rewritten += 1;
        }
        let mut sources = SourceMap::default();
        let file = sources.add(name, settled.clone());
        let after = flick_core::check(&sources, file);
        let problems: Vec<_> = after
            .iter()
            .filter(|d| d.severity == Severity::Error || d.code == codes::T097)
            .collect();
        assert!(
            problems.is_empty(),
            "lint fixture {} failed after T097 fixes:\n{settled}\n\ndiagnostics: {problems:#?}",
            path.display()
        );
    }
    assert!(
        rewritten > 0,
        "expected at least one lint fixture under {} to apply T097 fixes",
        dir.display()
    );
}

/// The first example of the UI reference, in English and Russian, is code of
/// a passing fixture: the page shows what the checker accepts. Its imports
/// are among the fixture's.
#[test]
fn ui_reference_example_is_a_checked_fixture() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let fixture =
        fs::read_to_string(repo.join("tests/check/pass/ui/save_button.fl")).expect("fixture");
    for page in ["reference/ui.md", "ru/reference/ui.md"] {
        let text = fs::read_to_string(repo.join("docs/src/content/docs").join(page)).expect(page);
        let example = text
            .split("```flick\n")
            .nth(1)
            .and_then(|rest| rest.split("```").next())
            .unwrap_or_else(|| panic!("{page} has no flick example"));
        let mut example = example;
        while let Some((import, rest)) = example.split_once('\n')
            && import.starts_with("import ")
        {
            assert!(
                fixture.lines().any(|line| line == import),
                "save_button.fl lacks `{import}` of {page}"
            );
            example = rest;
        }
        let example = example.trim_start_matches('\n');
        assert!(
            fixture.contains(example),
            "the first example of {page} is not in save_button.fl:\n{example}"
        );
    }
}

#[test]
fn parses_caret_and_explicit_annotations() {
    let text = "let x = 1\n//  ^^^ FLICK-S002 bad thing\n//~ FLICK-P001 no span\n//~ FLICK-S001 @1:1-2:3\n";
    let parsed = parse_annotations(text).expect("valid");
    let shown: Vec<_> = parsed.iter().map(ToString::to_string).collect();
    assert_eq!(
        shown,
        [
            "FLICK-S002 @1:5-1:8 \"bad thing\"",
            "FLICK-P001 \"no span\"",
            "FLICK-S001 @1:1-2:3 \"\"",
        ]
    );
}

#[test]
fn rejects_unknown_codes_and_orphan_carets() {
    assert!(
        parse_annotations("x\n//~ FLICK-Z999\n")
            .expect_err("unknown code")
            .contains("line 2")
    );
    assert!(parse_annotations("// ^^ FLICK-S002\n").is_err());
}

#[test]
fn diff_reports_missing_and_unexpected() {
    let mut sources = SourceMap::default();
    let file = sources.add("t.fl", "ab\nцde\n");
    let actual = [Diagnostic::error(
        codes::S002,
        "boom",
        source::Span::new(file, 5, 7),
    )];
    let ok = parse_annotations("ab\nцde\n//~ FLICK-S002 @2:2-2:4 bo\n").expect("valid");
    let actual: Vec<_> = actual.iter().collect();
    assert_eq!(diff(&sources, &actual, ok), Vec::<String>::new());
    let wrong = parse_annotations("ab\nцde\n//  ^ FLICK-S002\n").expect("valid");
    assert_eq!(
        diff(&sources, &actual, wrong),
        [
            "  missing:    FLICK-S002 @2:5-2:6 \"\"",
            "  unexpected: FLICK-S002 @2:2-2:4 \"boom\""
        ]
    );
}

#[cfg(feature = "native-project")]
#[test]
fn unauthorized_fix_adds_the_error_separator_only_when_needed() {
    struct EditedHost {
        path: PathBuf,
        text: String,
    }
    impl Host for EditedHost {
        fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
            if path == self.path {
                Ok(self.text.as_bytes().to_vec())
            } else {
                fs::read(path)
            }
        }
        fn display(&self, path: &Path) -> String {
            path.display().to_string()
        }
        fn packages(&self) -> Option<&'static [&'static str]> {
            Some(IMPLICIT_PACKAGES)
        }
    }
    let path = fs::canonicalize(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/check/fail/server/auth.fl"),
    )
    .expect("auth fixture path");
    let original = fs::read_to_string(&path).expect("auth fixture");
    for (row, expected) in [
        (
            "{Server.Server, Session}",
            "Server.Server, Session; Server.Unauthorized",
        ),
        (
            "{Server.Server, Session;}",
            "Server.Server, Session; Server.Unauthorized",
        ),
        (
            "{Server.Server, Session; AppError}",
            "Server.Server, Session; AppError, Server.Unauthorized",
        ),
        ("NeedsSession", "...NeedsSession; Server.Unauthorized"),
    ] {
        let mut host = EditedHost {
            path: path.clone(),
            text: original.replace(
                "leaky : Unit ->{Server.Server, Session} String",
                &format!("type alias NeedsSession = {{Server.Server, Session}}\n\nleaky : Unit ->{row} String"),
            ),
        };
        let mut sources = SourceMap::default();
        let diagnostics = project::check(&host, &mut sources, None, slice::from_ref(&path));
        let diagnostic = diagnostics
            .iter()
            .find(|d| d.code == codes::E011 && d.message.contains("`leaky`"))
            .expect("leaky needs Unauthorized");
        let edits: Vec<_> = diagnostic.fixes.iter().flat_map(|f| &f.edits).collect();
        assert_eq!(edits.len(), 1, "{diagnostics:?}");
        host.text
            .replace_range(edits[0].span.range(), &edits[0].replacement);
        assert!(
            host.text
                .contains(&format!("leaky : Unit ->{{{expected}}} String"))
        );
        let diagnostics = project::check(
            &host,
            &mut SourceMap::default(),
            None,
            slice::from_ref(&path),
        );
        assert!(
            !diagnostics
                .iter()
                .any(|d| d.code == codes::E011 && d.message.contains("`leaky`")),
            "{diagnostics:?}"
        );
    }
}

#[test]
fn standalone_check_sees_prelude_and_std_only() {
    let mut sources = SourceMap::default();
    let ok = sources.add(
        "ok.fl",
        "module Main exposing (xs)\n\nxs : List Int\nlet xs = List.map identity [1, 2]\n",
    );
    let diags = flick_core::check(&sources, ok);
    assert!(diags.is_empty(), "{diags:?}");

    let bad_import = sources.add(
        "bad_import.fl",
        "module Main exposing (m)\n\nimport Http.Method\n\nm : Http.Method.Method\nlet m = Http.Method.GET\n",
    );
    let diags = flick_core::check(&sources, bad_import);
    assert!(
        diags
            .iter()
            .any(|d| d.code == codes::R021 && d.message.contains("`http`")),
        "expected R021 for optional package import in standalone check: {diags:?}"
    );

    let bad_block = sources.add(
        "bad_block.fl",
        "module Main exposing (page)\n\npage : Ui\nlet page = ui {\n  heading (text \"hi\")\n}\n",
    );
    let diags = flick_core::check(&sources, bad_block);
    assert!(
        diags
            .iter()
            .any(|d| d.code == codes::R021 && d.message.contains("`ui`")),
        "expected R021 for optional package block in standalone check: {diags:?}"
    );
}
