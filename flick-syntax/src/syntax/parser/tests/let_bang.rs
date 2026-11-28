use crate::diagnostics::codes;
use crate::source::SourceMap;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::parser::{parse, parse_repl_phrase};

#[test]
fn let_bang_parses_only_in_repl_phrases_and_reports_s019_in_modules() {
    let mut sources = SourceMap::default();
    for phrase in [
        "let! x = task { 6 * 7 }",
        "let! (a, b) = pair",
        "let! { host; port } = cfg",
        "let! () = Platform.stdout_line \"hi\"",
        "let! x =\n  let y = 1\n  y + 1\n",
    ] {
        let file = sources.add("repl", phrase);
        let parsed = parse_repl_phrase(phrase, file);
        assert!(
            parsed.diagnostics.is_empty(),
            "REPL phrase `{phrase}` failed: {:?}",
            parsed.diagnostics
        );
        assert_eq!(parsed.tree.text(phrase), phrase);
        let decl = parsed.tree.nodes().next().expect("a LetDecl");
        assert_eq!(decl.kind, K::LetDecl);
        assert!(decl.has_token(K::Bang));
    }

    // Nested `let!` inside a function is rejected even in REPL phrase mode.
    let nested_src = "let f () =\n  let! x = 1\n  x\n";
    let nested_file = sources.add("repl_nested", nested_src);
    let nested = parse_repl_phrase(nested_src, nested_file);
    assert_eq!(nested.diagnostics.len(), 1, "{:?}", nested.diagnostics);
    assert_eq!(nested.diagnostics[0].code, codes::S019);
    assert!(nested.diagnostics[0].fixes.is_empty());

    // Duplicate bindings in a `let!` pattern still report FLICK-S012.
    let dup_src = "let! (x, x) = pair";
    let dup_file = sources.add("repl_dup", dup_src);
    let dup = parse_repl_phrase(dup_src, dup_file);
    assert_eq!(dup.diagnostics.len(), 1, "{:?}", dup.diagnostics);
    assert_eq!(dup.diagnostics[0].code, codes::S012);

    // Module parser rejects `let!` with FLICK-S019, exact span on `let!`, and no fix.
    let module_src = "let! x = 1\nlet f () =\n  let! (a, b) = pair\n  a\n";
    let module_file = sources.add("mod.fl", module_src);
    let parsed_mod = parse(module_src, module_file);
    assert_eq!(
        parsed_mod.diagnostics.len(),
        2,
        "{:?}",
        parsed_mod.diagnostics
    );
    for d in &parsed_mod.diagnostics {
        assert_eq!(d.code, codes::S019);
        assert!(d.fixes.is_empty(), "expected no unsafe fix: {:?}", d.fixes);
        let span = d.span.expect("span on let!");
        assert_eq!(&module_src[span.start as usize..span.end as usize], "let!");
        assert!(d.message.contains("REPL"));
        assert!(d.message.contains("main"));
    }

    // Space between `let` and `!` is not `let!`.
    let spaced_src = "let !x = 1\n";
    let spaced_file = sources.add("spaced.fl", spaced_src);
    let spaced = parse(spaced_src, spaced_file);
    assert!(
        spaced.diagnostics.iter().all(|d| d.code != codes::S019),
        "{:?}",
        spaced.diagnostics
    );
}
