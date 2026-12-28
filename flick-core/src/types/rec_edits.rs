//! Text edits for recursion markers whose redundancy the checker has established.

use crate::diagnostics::{Diagnostic, Edit, Severity, codes};
use crate::locals::path_to;
use crate::source::{FileId, Span};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::{ast, parse};

impl super::Typing {
    /// Offer optional migrations on request, leaving valid legacy syntax
    /// silent in ordinary builds (including warnings-as-errors builds).
    pub(crate) fn recursion_fixes(&self, tree: &Node, text: &str, file: FileId) -> Vec<Diagnostic> {
        let mut fixes = Vec::new();
        for &range in self.redundant_rec.keys() {
            let path = path_to(tree, range.0);
            let Some(decl) = path.into_iter().find(|node| {
                node.range() == range && matches!(node.kind, K::LetDecl | K::RecGroup)
            }) else {
                continue;
            };
            let Some(marker) = decl.child_tokens().find(|t| t.kind == K::RecKw) else {
                continue;
            };
            if range.1 as usize > text.len() {
                continue;
            }
            let (edit, help) = if decl.kind == K::RecGroup {
                (unwrap_group(decl, text, file), "unwrap the recursive group")
            } else {
                (remove_marker(decl, text, file), "remove `rec`")
            };
            if let Some(edit) = edit {
                fixes.push(
                    Diagnostic::new(
                        codes::T149,
                        Severity::Note,
                        "this `rec` marker is unnecessary",
                    )
                    .with_span(Span::new(file, marker.start, marker.end))
                    .with_safe_fix(|| (help, vec![edit])),
                );
            }
        }
        Diagnostic::sort_by_span(&mut fixes);
        fixes
    }
}

fn remove_marker(decl: &Node, text: &str, file: FileId) -> Option<Edit> {
    let rec = decl.child_tokens().find(|t| t.kind == K::RecKw)?;
    if decl.kind != K::LetDecl || text.get(rec.start as usize..rec.end as usize)? != "rec" {
        return None;
    }
    let after = text[rec.end as usize..].trim_start_matches([' ', '\t']);
    let end = u32::try_from(text.len() - after.len()).ok()?;
    Some(Edit {
        span: Span::new(file, rec.start, end),
        replacement: String::new(),
    })
}

/// Move members to the column of the group. Only whitespace tokens can lose
/// indentation: a newline inside a string or a block comment is part of it.
fn unwrap_group(group: &Node, text: &str, file: FileId) -> Option<Edit> {
    let members = group.nodes().find(|n| n.kind == K::Members)?;
    let mut delimiters = group.child_tokens();
    let rec = delimiters.find(|t| t.kind == K::RecKw)?;
    let open = delimiters.find(|t| t.kind == K::LBrace)?;
    let close = delimiters.find(|t| t.kind == K::RBrace)?;
    let prefix = |at: u32| text.get(..at as usize)?.rsplit('\n').next();
    let indent = prefix(rec.start)?;
    if !indent.trim().is_empty() {
        return None;
    }
    let mut starts = members.nodes().map(|member| member.range().0).peekable();
    let first = *starts.peek()?;
    let strip = prefix(first)?.chars().count().checked_sub(indent.len())?;
    let newline = if text.contains("\r\n") { "\r\n" } else { "\n" };
    let mut separators = members
        .child_tokens()
        .filter(|t| t.kind == K::Semi)
        .peekable();
    let mut out = String::new();
    let mut line_start = false;
    let mut next = rec.end;
    for token in group.tokens() {
        if token.end <= rec.end || token.start >= close.start {
            continue;
        }
        // A plugin expansion may splice tokens from elsewhere in the source.
        if token.start != next {
            return None;
        }
        next = token.end;
        if token == open || separators.next_if_eq(&token).is_some() {
            continue;
        }
        let raw = token.text(text);
        // A semicolon can be followed by a comment before the next member.
        // Break at the declaration itself so it always begins at its column.
        if starts.next_if_eq(&token.start).is_some() {
            out.truncate(out.trim_end_matches([' ', '\t']).len());
            if !out.is_empty() && !out.ends_with('\n') {
                out.push_str(newline);
            }
            out.push_str(indent);
        }
        if line_start && token.kind == K::Whitespace {
            out.push_str(&raw[strip.min(raw.len())..]);
        } else {
            out.push_str(raw);
        }
        line_start = token.kind == K::Newline;
    }
    if next != close.start || starts.peek().is_some() {
        return None;
    }
    let mut replacement = out.trim().to_owned();
    let mut end = close.end;
    // Keep a comment after a standalone closing brace on its own line,
    // especially when the last function already ends in a line comment.
    let suffix = text.get(close.end as usize..)?.split('\n').next()?;
    if prefix(close.start)?.trim().is_empty() && suffix.trim_start().starts_with('/') {
        replacement.push_str(newline);
        replacement.push_str(indent);
        end += u32::try_from(suffix.len() - suffix.trim_start().len()).ok()?;
    }
    if !preserves_members(members, text, indent, &replacement, file) {
        return None;
    }
    Some(Edit {
        span: Span::new(file, rec.start, end),
        replacement,
    })
}

/// Removing braces makes layout significant. Check the rewritten declarations
/// in their original column, including attributes, before offering a safe fix.
fn preserves_members(
    members: &Node,
    text: &str,
    indent: &str,
    replacement: &str,
    file: FileId,
) -> bool {
    let nested;
    let source = if indent.is_empty() {
        replacement
    } else {
        nested = format!("module Inner =\n{indent}{replacement}");
        &nested
    };
    let parsed = parse(source, file);
    if !parsed.diagnostics.is_empty() {
        return false;
    }
    let body = if indent.is_empty() {
        &parsed.tree
    } else {
        let Some(inner) = parsed
            .tree
            .nodes()
            .flat_map(Node::nodes)
            .find(|n| n.kind == K::Members)
        else {
            return false;
        };
        inner
    };
    members
        .nodes()
        .map(|n| ast::lower(n, text, &|_| None))
        .eq(body.nodes().map(|n| ast::lower(n, source, &|_| None)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diagnostics::apply_fixes;
    use crate::implicit_packages::STD;
    use crate::source::SourceMap;

    fn migrate(text: &str) -> String {
        let mut sources = SourceMap::default();
        let file = sources.add("Count.fl", text);
        let diagnostics = crate::check_with_fixes(&sources, file, &[STD]);
        let edits = diagnostics
            .iter()
            .filter(|d| d.code == codes::T149)
            .flat_map(|d| &d.fixes)
            .filter(|f| f.safe)
            .map(|f| f.edits.as_slice())
            .collect();
        apply_fixes(text, edits)
    }

    #[test]
    fn keeps_an_explicit_local_that_shadows_a_parameter() {
        let source = "module App.Count exposing (..)\n\ncount : (Int -> Int) -> Int\nlet count step =\n  let first = step 3\n  let rec step n = if n == 0 then 0 else step (n - 1) + 1\n  let rec go n = if n == 0 then first else go (n - 1)\n  go (step first)\n";
        assert_eq!(migrate(source), source.replace("let rec go", "let go"));
    }

    #[test]
    fn no_migration_in_a_file_with_errors() {
        let source = "module App.Count exposing (..)\n\ncount : Int -> Int\nlet rec count n = count (missing n)\n";
        assert_eq!(migrate(source), source);
    }

    #[test]
    fn removing_an_unused_marker_must_not_introduce_a_short_function_error() {
        let source = "module App.Count exposing (count)\n\nlet rec step x = x + 1\n\ncount : Int -> Int\nlet rec count x = step x\n";
        assert_eq!(
            migrate(source),
            source.replace("let rec count", "let count")
        );
    }

    fn first_edit(node: &Node, text: &str, file: FileId) -> Option<Edit> {
        match node.kind {
            K::RecGroup => unwrap_group(node, text, file),
            K::LetDecl => remove_marker(node, text, file),
            _ => node.nodes().find_map(|n| first_edit(n, text, file)),
        }
    }

    fn check(before: &str, expected: &str) {
        let file = FileId::default();
        let parsed = parse(before, file);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let edit = first_edit(&parsed.tree, before, file).expect("an edit");
        let mut after = before.to_owned();
        after.replace_range(edit.span.range(), &edit.replacement);
        assert_eq!(after, expected);
        let parsed = parse(&after, file);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    }

    #[test]
    fn removes_only_the_marker_and_following_spaces() {
        check(
            "let /* a */ rec   /* b */ go n = go n\n",
            "let /* a */ /* b */ go n = go n\n",
        );
    }

    #[test]
    fn lifts_members_without_editing_comments_or_multiline_strings() {
        check(
            "rec { // one\n  let f x =\n    g \"\"\"\n      hello\n      \"\"\"\n\n  // two\n  let g x = f x\n}\n",
            "// one\nlet f x =\n  g \"\"\"\n      hello\n      \"\"\"\n\n// two\nlet g x = f x\n",
        );
    }

    #[test]
    fn splits_only_the_groups_own_separators() {
        check(
            "rec { let f x = g { a = x; b = \";\" }; let g y = f y.a }\r\n",
            "let f x = g { a = x; b = \";\" }\r\nlet g y = f y.a\r\n",
        );
    }

    #[test]
    fn keeps_member_boundaries_around_comments() {
        check(
            "rec /* tag */ { let f n = g n; /* note */ let g n = f n // end\n} // group\n",
            "/* tag */\nlet f n = g n /* note */\nlet g n = f n // end\n// group\n",
        );
    }

    #[test]
    fn keeps_an_inline_modules_indentation() {
        check(
            "module Inner =\n  rec {\n    let f n = g n\n    let g n =\n      f n\n  }\n",
            "module Inner =\n  let f n = g n\n  let g n =\n    f n\n",
        );
    }
}
