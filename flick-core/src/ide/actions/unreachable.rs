//! An unreachable match arm can be removed only if the resulting match
//! still checks. A rejected arm can carry the only constraint on a type.

use super::super::{Ide, tree};
use super::orelse::has_comment;
use super::{Action, edit, line_start, starts_line, to_u32};
use crate::diagnostics::codes;
use crate::source::FileId;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::is_pattern;

impl Ide<'_> {
    pub(super) fn remove_unreachable_arm(&self, file: FileId, offset: u32) -> Option<Action> {
        let path = tree::path_to(&self.module(file)?.tree, offset);
        let index = path.iter().rposition(|n| n.kind == K::MatchArm)?;
        let arm = path[index];
        let owner = path[index.checked_sub(1)?];
        if !matches!(owner.kind, K::MatchExpr | K::ClauseFunExpr) || !arm.has_token(K::Pipe) {
            return None;
        }
        let pattern = arm.nodes().find(|n| is_pattern(n.kind))?;
        let unreachable = |range| {
            self.analysis.diagnostics.iter().any(|d| {
                d.code == codes::T010
                    && d.span
                        .is_some_and(|s| s.file == file && (s.start, s.end) == range)
            })
        };
        let text = self.text(file);
        if !unreachable(pattern.range()) {
            let (start, end) = pattern.range();
            if pattern.kind != K::OrPat || has_comment(&text[start as usize..end as usize]) {
                return None;
            }
            let parts: Vec<_> = pattern.nodes().map(Node::range).collect();
            let i = parts
                .iter()
                .position(|&(start, end)| start <= offset && offset <= end)?;
            if !unreachable(parts[i]) {
                return None;
            }
            // Remove one separator with the dead alternative. Keep all
            // other patterns, the guard and the shared body byte for byte.
            let (from, to) = if i == 0 {
                (parts[0].0, parts.get(1)?.0)
            } else {
                (parts[i - 1].1, parts[i].1)
            };
            return self.remove_pattern(file, from, to, "remove unreachable alternative");
        }
        if !owner
            .nodes()
            .any(|n| n.kind == K::MatchArm && n.range() != arm.range())
        {
            return None;
        }
        let (start, end) = arm.range();
        let rest = &text[end as usize..];
        let tail = rest.split('\n').next()?.trim_start();
        if has_comment(&text[start as usize..end as usize])
            || tail.starts_with("//")
            || tail.starts_with("/*")
        {
            return None;
        }
        let (from, to) = if starts_line(text, start) && tail.is_empty() {
            // Consume a whole line, including CRLF when present.
            let line = rest.split_inclusive('\n').next().unwrap_or_default();
            (line_start(text, start), end + to_u32(line.len()))
        } else {
            // Inline arms share a line with their neighbours. Keep the
            // whitespace before the next arm or closing delimiter.
            let before = text[..start as usize].trim_end_matches([' ', '\t']);
            (to_u32(before.len()), end)
        };
        self.remove_pattern(file, from, to, "remove unreachable arm")
    }

    fn remove_pattern(&self, file: FileId, from: u32, to: u32, title: &str) -> Option<Action> {
        let mut candidate = self.text(file).to_owned();
        candidate.replace_range(from as usize..to as usize, "");
        self.candidate_checks(file, &candidate, None)
            .then(|| Action {
                title: title.to_owned(),
                kind: "quickfix",
                edits: vec![edit(file, from, to, "")],
            })
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::{action, applied, main};
    use crate::diagnostics::codes;

    const HEAD: &str =
        "module App.Main exposing (..)\n\nf : Bool -> Int\nlet f flag =\n  match flag with";
    const TITLE: &str = "remove unreachable arm";

    #[test]
    fn remove_only_the_covered_alternative_and_keep_the_shared_body() {
        let expected = format!("{HEAD}\n  | true -> 0\n  | false -> 1\n");
        for alternatives in ["true | false", "false | true"] {
            let text = expected.replace("false ->", &format!("{alternatives} ->"));
            let (f, _) = main(&text);
            let at = f.at("App.Main", "true", 1);
            let fix = action(&f, at, at, "remove unreachable alternative").expect("alternative");
            assert_eq!(applied(&text, &fix), expected);
            let live = f.at("App.Main", "false", 0);
            assert!(action(&f, live, live, "remove unreachable").is_none());
            assert!(action(&f, at, at, TITLE).is_none());
        }
    }

    #[test]
    fn a_guard_or_comment_can_prevent_an_alternative_edit() {
        for (first, rest) in [
            ("true when flag", "true | false"),
            ("true", "true /* note */ | false"),
        ] {
            let text = format!("{HEAD}\n  | {first} -> 0\n  | {rest} -> 1\n");
            let (f, _) = main(&text);
            let at = f.at("App.Main", "true", 1);
            assert!(action(&f, at, at, "remove unreachable").is_none());
        }
    }

    #[test]
    fn remove_the_diagnosed_arm_and_keep_the_rest_of_the_match() {
        for (prefix, dead, suffix) in [
            (
                "\n  | true -> 1\n",
                "  | true ->\n    2\n",
                "  | false -> 3\n",
            ),
            (" | true -> 1", " | true -> 2", " | false -> 3\n"),
            ("\r\n  | _ -> 1\r\n", "  | false -> 2\r\n", ""),
        ] {
            let text = format!("{HEAD}{prefix}{dead}{suffix}");
            let (f, _) = main(&text);
            let d = &f.ide().analysis.diagnostics;
            assert_eq!(d.len(), 1, "{text}\n{d:?}");
            assert_eq!(d[0].code, codes::T010);
            let at = d[0].span.expect("unreachable pattern").start;
            let a = action(&f, at, at, TITLE).expect("remove dead arm");
            assert_eq!(a.kind, "quickfix");
            let fixed = applied(&text, &a);
            assert_eq!(fixed, format!("{HEAD}{prefix}{suffix}"));
            let checked = main(&fixed).0;
            let after = &checked.ide().analysis.diagnostics;
            // A complete two-arm Bool match now qualifies for the if rewrite.
            let expected = if suffix.is_empty() {
                vec![]
            } else {
                vec![codes::T046]
            };
            assert_eq!(
                after.iter().map(|d| d.code).collect::<Vec<_>>(),
                expected,
                "{fixed}\n{after:?}"
            );
            let first = f.at("App.Main", "| ", 0);
            assert!(action(&f, first, first, TITLE).is_none());
        }
    }

    #[test]
    fn preserve_comments_and_do_not_confuse_a_nested_warning_with_the_outer_arm() {
        for dead in ["false -> 2 // why", "false -> /* keep */ 2"] {
            let text = format!("{HEAD}\n  | _ -> 1\n  | {dead}\n");
            let (f, _) = main(&text);
            let at = f.at("App.Main", dead, 0);
            assert!(
                f.ide()
                    .analysis
                    .diagnostics
                    .iter()
                    .any(|d| d.code == codes::T010)
            );
            assert!(action(&f, at, at, TITLE).is_none());
        }
        let text =
            format!("{HEAD}\n  | true -> match flag with | _ -> 1 | false -> 2\n  | false -> 3\n");
        let (f, _) = main(&text);
        let at = f.at("App.Main", "true ->", 0);
        assert!(action(&f, at, at, TITLE).is_none());
    }
}
