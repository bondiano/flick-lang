//! Grouped `foreign` blocks sharing a host source, default mode, and metadata
//! (`#2284`):
//!
//! ```flick
//! foreign [pure | effect] from ("./mod.ts" | global "Math")
//!   catch JsError.from_js
//!   cancel signal
//! {
//!   /// Optional doc comment
//!   check : String ->{Async; JsError} List Diagnostic "check"
//!   format_source : String ->{Async; JsError} String "formatSource"
//!     arity 1
//! }
//! ```

use super::{K, Marker, Parser, Sep, decl, types};
use crate::diagnostics::codes;

/// Whether the current position (right after `foreign`) starts a grouped
/// `foreign [pure | effect] from ... { ... }` block rather than a standalone
/// `foreign [mode] name from ...` declaration.
pub(super) fn is_grouped_foreign(p: &Parser) -> bool {
    if p.at(K::FromKw) {
        // `foreign from from "m" "x"` is a standalone binding named `from`.
        return p.nth(1) != K::FromKw;
    }
    let has_mode =
        p.at(K::Ident) && matches!(p.text_of(p.raw()), "pure" | "effect") && p.nth(1) == K::FromKw;
    if !has_mode {
        return false;
    }
    // `foreign pure from from "m" "x"` is a standalone binding named `from`.
    if p.nth(2) == K::FromKw {
        return false;
    }
    // `foreign pure from "m" "x"` (two strings) is a standalone binding named `pure`.
    if p.nth(2) == K::String {
        return p.nth(3) != K::String;
    }
    // `foreign pure from global "Math" ... { ... }` vs standalone `foreign pure from global "x"`.
    if p.nth(2) == K::Ident && (decl::word_at(p, 2, "global") || decl::word_at(p, 2, "inline")) {
        let mut i = p.pos + 3;
        if p.toks.get(i).is_some_and(|t| t.kind == K::String) {
            i += 1;
        }
        let header_col = p.raw().line_indent;
        while let Some(tok) = p.toks.get(i) {
            if tok.kind == K::Eof {
                return false;
            }
            if tok.kind == K::LBrace {
                return true;
            }
            if tok.line_start && tok.col <= header_col {
                return false;
            }
            i += 1;
        }
    }
    false
}

/// Parses the body of a grouped `foreign` block after `foreign` was bumped.
pub(super) fn foreign_group(p: &mut Parser, m: Marker) {
    if p.at(K::Ident) && matches!(p.text_of(p.raw()), "pure" | "effect") {
        p.bump();
    }
    let source = p.start();
    if p.expect(K::FromKw) {
        if p.at_word("global") {
            p.bump();
        } else if p.at_word("inline") {
            let span = p.here_span();
            p.error_at(
                codes::S005,
                span,
                "grouped `foreign` blocks cannot use `from inline`: declare each inline binding separately".into(),
            );
            p.bump();
        }
        p.expect(K::String);
    }
    p.complete(source, K::ForeignSource);
    if p.sep().is_none() && p.raw().line_start && p.raw().kind != K::LBrace {
        p.body_glued(K::ForeignMeta, decl::meta_item, Parser::at_aligned_catch);
    }
    if p.sep() == Some(Sep::Next) && p.raw().kind == K::LBrace {
        p.sep_taken = Some(p.pos);
    }
    p.braces(K::Members, foreign_group_member, |_| false);
    p.complete(m, K::ForeignGroup);
}

fn foreign_group_member(p: &mut Parser) {
    if p.at(K::At) {
        decl::attribute(p);
        return;
    }
    foreign_entry(p);
}

fn foreign_entry(p: &mut Parser) {
    let m = p.start();
    let has_mode =
        p.at(K::Ident) && matches!(p.nth(1), K::Ident | K::FromKw) && p.nth(2) == K::Colon;
    if has_mode {
        let word = p.text_of(p.raw());
        if !matches!(word, "pure" | "effect") {
            p.error_expected("a foreign mode: `pure` or `effect`, or none");
        }
        p.bump();
    }
    if p.at(K::Ident) || p.at(K::FromKw) {
        p.bump_as(K::Ident);
    } else {
        p.expect(K::Ident);
    }
    if p.expect(K::Colon) {
        let prev = p.flags.in_foreign_entry_type;
        p.flags.in_foreign_entry_type = true;
        types::type_(p);
        p.flags.in_foreign_entry_type = prev;
    }
    if p.at(K::String) {
        p.bump();
    }
    if p.sep().is_none() && p.raw().line_start {
        p.body_glued(
            K::ForeignMeta,
            decl::binding_meta_item,
            Parser::at_aligned_catch,
        );
    }
    p.complete(m, K::ForeignEntry);
}

/// Whether token `p.pos + offset` ends the outer type of a `ForeignEntry`
/// rather than continuing a type application.
pub(super) fn at_foreign_entry_type_stop(p: &Parser, offset: usize) -> bool {
    if !p.flags.in_foreign_entry_type {
        return false;
    }
    let idx = p.pos + offset;
    let Some(tok) = p.toks.get(idx) else {
        return false;
    };
    if tok.line_start && matches!(tok.kind, K::Ident | K::CatchKw | K::At) {
        return true;
    }
    if tok.kind == K::String {
        let next = p.toks.get(idx + 1);
        return p.sep_at(idx + 1).is_some()
            || next.is_none_or(|t| t.line_start || matches!(t.kind, K::RBrace | K::Semi | K::Eof));
    }
    false
}

#[cfg(test)]
mod tests {
    use crate::diagnostics::codes;
    use crate::source::FileId;
    use crate::syntax::cst::{
        Node, foreign_entry_host_name, foreign_group_entries, foreign_group_mode, foreign_words,
    };
    use crate::syntax::kind::SyntaxKind as K;
    use crate::syntax::parse;

    #[test]
    fn grouped_foreign_parses_shared_meta_entries_modes_and_opt_outs() {
        let src = r#"module App

foreign from "./compiler.ts"
  catch JsError.from_js
  cancel signal
{
  /// Checks source.
  check : String ->{Async; JsError} List Diagnostic "check"
  compile : String -> String ->{Async; JsError} Generated
  pure version : Unit -> String "getVersion"
    no catch
    no cancel
    arity 0
}
"#;
        let parsed = parse(src, FileId::default());
        assert!(
            parsed.diagnostics.is_empty(),
            "unexpected diagnostics: {:?}",
            parsed.diagnostics
        );
        let group = parsed
            .tree
            .nodes()
            .find(|n| n.kind == K::ForeignGroup)
            .expect("ForeignGroup node");
        assert!(foreign_group_mode(group).is_none());
        let entries: Vec<_> = foreign_group_entries(group).collect();
        assert_eq!(entries.len(), 3);
        assert_eq!(
            foreign_words(entries[0]).1.expect("entry 0 name").text(src),
            "check"
        );
        assert_eq!(
            foreign_entry_host_name(entries[0], src)
                .expect("entry 0 host")
                .0,
            "check"
        );
        assert_eq!(
            foreign_words(entries[1]).1.expect("entry 1 name").text(src),
            "compile"
        );
        assert_eq!(
            foreign_entry_host_name(entries[1], src)
                .expect("entry 1 host")
                .0,
            "compile"
        );
        assert_eq!(
            foreign_words(entries[2]).0.expect("entry 2 mode").text(src),
            "pure"
        );
        assert_eq!(
            foreign_words(entries[2]).1.expect("entry 2 name").text(src),
            "version"
        );
        assert_eq!(
            foreign_entry_host_name(entries[2], src)
                .expect("entry 2 host")
                .0,
            "getVersion"
        );
        let entry2_meta: Vec<_> = entries[2]
            .nodes()
            .filter(|n| n.kind == K::ForeignMeta)
            .flat_map(Node::nodes)
            .collect();
        assert_eq!(entry2_meta.len(), 3);
    }

    #[test]
    fn grouped_foreign_preserves_standalone_from_and_type_level_symbols() {
        let src = r#"module App

from : List a -> Seq a
foreign pure from from "flick:rt" "seqFrom"

foreign pure from global "Math"
  retention call
{
  sin : Float -> Float
  cos : Float -> Float "cos"
  labelled : Label "x" -> Int "labelledJs"
}
"#;
        let parsed = parse(src, FileId::default());
        assert!(
            parsed.diagnostics.is_empty(),
            "unexpected diagnostics: {:?}",
            parsed.diagnostics
        );
        assert!(parsed.tree.nodes().any(|n| n.kind == K::ForeignDecl));
        let group = parsed
            .tree
            .nodes()
            .find(|n| n.kind == K::ForeignGroup)
            .expect("ForeignGroup");
        assert_eq!(
            foreign_group_mode(group).expect("group mode").text(src),
            "pure"
        );
        let entries: Vec<_> = foreign_group_entries(group).collect();
        assert_eq!(entries.len(), 3);
        assert_eq!(
            foreign_entry_host_name(entries[2], src)
                .expect("entry 2 host")
                .0,
            "labelledJs"
        );
    }

    #[test]
    fn grouped_foreign_rejects_inline_source() {
        let src = r#"module App

foreign pure from inline "(x) => x" {
  id : Int -> Int
}
"#;
        let parsed = parse(src, FileId::default());
        assert!(
            parsed.diagnostics.iter().any(|d| d.code == codes::S005),
            "expected S005 for grouped from inline, got {:?}",
            parsed.diagnostics
        );
    }
}
