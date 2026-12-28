use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;

use super::*;
use crate::source::SourceMap;
use crate::syntax::{parse, parse_with_catalog};
use crate::test_ui;
use flick_test_support::files_excluding;

mod accessors;
mod classes;
mod clause_fun;
mod decl;
mod deriving;
mod foreign_meta;
mod holes;
mod layout;
mod let_else;
mod named_params;
mod or_pat;
mod orelse;
mod plugins;
mod provide;
mod record_punning;
mod recursion;
mod sections;
mod storage;
mod type_let;
mod use_stmt;

/// The formatted text, checked to be a fixed point of the formatter, to keep
/// every declaration formatted and to end no line with whitespace.
fn fmt(text: &str) -> String {
    let mut map = SourceMap::default();
    let file = map.add("t.fl", text);
    let (once, kept) = format_reporting(text, file, &|_| None).unwrap_or_else(|d| panic!("{d:?}"));
    assert!(kept.is_empty(), "left as written: {kept:?}\n{once}");
    assert_eq!(
        format(&once, file).as_deref(),
        Ok(once.as_str()),
        "idempotent"
    );
    assert!(
        once.lines().all(|l| l.trim_end() == l),
        "no trailing whitespace:\n{once}"
    );
    once
}

#[test]
fn refuses_files_with_syntax_errors() {
    let mut map = SourceMap::default();
    let file = map.add("t.fl", "let = 1\n");
    let errors = format("let = 1\n", file).expect_err("syntax error");
    assert_eq!(errors[0].code, codes::S007);
}

#[test]
fn leaves_a_declaration_with_a_comment_it_cannot_place_as_written() {
    let src = "f : A -> // why\n    B\nlet  x  =  1\n";
    let mut map = SourceMap::default();
    let file = map.add("t.fl", src);
    let (out, kept) = format_reporting(src, file, &|_| None).expect("formats");
    assert_eq!(out, "f : A -> // why\n    B\nlet x = 1\n");
    assert_eq!(kept, [(0, 21)]);
    assert_eq!(format(&out, file).as_deref(), Ok(out.as_str()));
}

#[test]
fn formats_an_empty_file_and_a_file_of_comments() {
    assert_eq!(fmt(""), "");
    assert_eq!(
        fmt("// only\n\n\n/// a comment\n"),
        "// only\n\n/// a comment\n"
    );
}

/// Include fixtures and tools, but leave local research notes alone.
fn repository_sources(root: &Path) -> Vec<PathBuf> {
    files_excluding(root, "fl", &[root.join("docs/research")])
}

#[test]
fn repository_sources_skip_only_the_root_research_notes() {
    let root = env::temp_dir().join(format!("flick-fmt-sources-{}", process::id()));
    fs::create_dir(&root).expect("create test repository");
    let kept = ["docs/tour", "examples/docs/research", "examples/research"];
    for dir in kept.into_iter().chain(["docs/research/notes"]) {
        let dir = root.join(dir);
        fs::create_dir_all(&dir).expect("create fixture directory");
        fs::write(dir.join("sample.fl"), "").expect("write fixture");
    }
    let sources = repository_sources(&root);
    fs::remove_dir_all(&root).expect("remove test repository");
    assert_eq!(sources, kept.map(|dir| root.join(dir).join("sample.fl")));
}

/// The whole corpus formats without leaving a declaration as written, keeps
/// its meaning (`format` checks it) and is a fixed point after one pass.
#[test]
fn the_repository_formats_canonically_and_idempotently() {
    let sources = repository_sources(&Path::new(env!("CARGO_MANIFEST_DIR")).join(".."));
    assert!(sources.len() > 500, "only {} sources", sources.len());
    let mut problems = Vec::new();
    for path in sources {
        let text = fs::read_to_string(&path).expect("UTF-8 source");
        let mut map = SourceMap::default();
        let file = map.add(path.display().to_string(), text.as_str());
        let plugin_of: super::PluginOf = &test_ui::plugin_of;
        let initial = parse(&text, file);
        let catalog = super::format_catalog(&initial.tree, &text, file, plugin_of);
        let parsed = match catalog.as_deref() {
            Some(cat) => parse_with_catalog(&text, file, cat),
            None => initial,
        };
        // files with syntax errors are fixtures of those errors
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let name = path.display();
        match super::format_reporting(&text, file, plugin_of) {
            Err(e) => problems.push(format!("{name}: {}", e[0].message)),
            Ok((out, kept)) => {
                for (start, _) in kept {
                    let line = text[..start as usize].matches('\n').count() + 1;
                    problems.push(format!("{name}:{line}: left as written"));
                }
                if super::format_with(&out, file, plugin_of).as_deref() != Ok(out.as_str()) {
                    problems.push(format!("{name}: not idempotent"));
                }
            }
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

#[test]
fn formats_variant_forall_with_space_after_dot() {
    let src = "type T =\n  | @meta.tag\n    forall a.Box a\n\ntype AnyBox =\n  | forall (linear b).Pack b (b -> String) : AnyBox\n";
    let expected = "type T = @meta.tag forall a. Box a\n\ntype AnyBox =\n  | forall (linear b). Pack b (b -> String) : AnyBox\n";
    let out = fmt(src);
    assert_eq!(out, expected);
    assert_eq!(
        fmt(&out),
        expected,
        "variant forall formatting must be idempotent"
    );
}

#[test]
fn formats_long_interpolated_string_without_breaking_holes() {
    let src = "module M\n\nlet f a b =\n  Err\n    (EvalError\n      \"invalid binary operator \\{op_name a}: cannot apply to types (\\{type_name a}, \\{type_name b}) for values (\\{repr a}, \\{repr b})\")\n";
    let mut map = SourceMap::default();
    let file = map.add("Interp.fl", src);
    let (out, kept) = format_reporting(src, file, &|_| None).expect("formats cleanly");
    assert!(kept.is_empty(), "declaration left as written: {kept:?}");
    assert_eq!(out, src);
    assert_eq!(format(&out, file).as_deref(), Ok(out.as_str()));
}

#[test]
fn formats_multiple_block_comments_on_the_same_line() {
    assert_eq!(
        fmt("/* a */ /* b */\nmodule M\nlet x = 1\n"),
        "/* a */\n/* b */\nmodule M\nlet x = 1\n"
    );
    assert_eq!(
        fmt("/* a */ /* b */ module M\nlet x = 1\n"),
        "/* a */\n/* b */\nmodule M\nlet x = 1\n"
    );
    assert_eq!(
        fmt("module M\nlet x = 1\n/* a */ /* b */\n"),
        "module M\nlet x = 1\n/* a */\n/* b */\n"
    );
    assert_eq!(
        fmt("/* a */ // b\nmodule M\nlet x = 1\n"),
        "/* a */\n// b\nmodule M\nlet x = 1\n"
    );
    // Trailing comments after code remain attached to the declaration line.
    assert_eq!(
        fmt("module M\nlet x = 1 /* a */ /* b */\n"),
        "module M\nlet x = 1 /* a */ /* b */\n"
    );
}
