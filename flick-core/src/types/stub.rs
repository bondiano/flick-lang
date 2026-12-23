//! A fix for a call of a function that does not exist yet: its definition.

use super::Checker;
use super::ty::Type;
use crate::diagnostics::{Edit, Fix, codes};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

/// Only for the definition fix. A pipe supplies its left operand as the
/// last argument of its right-hand call, even when that call is a bare name.
pub(super) struct StubHint<'a> {
    pub result: Option<&'a Type>,
    piped: Option<(&'a Node, &'a Type)>,
}

impl<'a> StubHint<'a> {
    pub fn direct(result: Option<&'a Type>) -> Self {
        Self {
            result,
            piped: None,
        }
    }

    pub fn piped(lhs: &'a Node, arg: &'a Type, result: Option<&'a Type>) -> Self {
        Self {
            result,
            piped: Some((lhs, arg)),
        }
    }
}

impl Checker<'_> {
    /// Gives the "cannot find value" reported for `head` since diagnostic
    /// `since` a fix defining it after the current declaration, with
    /// the types of `args`, the result its caller expects and a `todo` body.
    pub(super) fn stub_fix(
        &mut self,
        since: usize,
        head: &Node,
        args: &[&Node],
        types: &[Type],
        hint: &StubHint<'_>,
    ) {
        let span = self.span(head);
        let name = self.text_of(head);
        let Some(end) = self.current_end() else {
            return;
        };
        let Some(i) = self.diagnostics[since..].iter().position(|d| {
            d.code == codes::T001
                && d.span == Some(span)
                && d.message.starts_with("cannot find value")
        }) else {
            return;
        };
        // `schema T`, as a type's witness was written before `T.schema`
        if let (Some(ty), "schema") = (args.first().filter(|a| self.is_type_path(a)), name.as_str())
        {
            let (start, end) = (span.start, self.span(ty).end);
            let replacement = format!("{}.schema", self.text_of(ty));
            let d = &mut self.diagnostics[since + i];
            d.fixes.push(Fix {
                safe: true,
                rewrite: None,
                message: format!("write `{replacement}`"),
                edits: vec![Edit {
                    span: Span::new(self.file, start, end),
                    replacement,
                }],
            });
            return;
        }
        let mut params: Vec<String> = Vec::new();
        let arguments = args.iter().copied().chain(hint.piped.map(|(node, _)| node));
        for (n, arg) in arguments.enumerate() {
            let named = (arg.kind == K::NameExpr)
                .then(|| self.text_of(arg))
                .filter(|a| !a.contains('.') && a.starts_with(|c: char| c.is_ascii_lowercase()));
            let param = named.unwrap_or_else(|| format!("arg{}", n + 1));
            params.push(if params.contains(&param) {
                format!("{param}{}", n + 1)
            } else {
                param
            });
        }
        // A flat call can have many arguments. Print the slots separately
        // rather than constructing a deeply nested arrow for the printer.
        let slot = |ty: &Type| {
            if self.zonk(ty).contains(&mut |t| matches!(t, Type::Error)) {
                "_".to_owned()
            } else {
                self.show_written(ty)
            }
        };
        let mut signature: Vec<_> = types
            .iter()
            .chain(hint.piped.map(|(_, ty)| ty))
            .map(|arg| {
                let shown = slot(arg);
                if shown.contains("->") {
                    format!("({shown})")
                } else {
                    shown
                }
            })
            .collect();
        signature.push(hint.result.map_or_else(|| "_".to_owned(), slot));
        let stub = format!(
            "\n\n{name} : {}\nlet {name} {} = todo",
            signature.join(" -> "),
            params.join(" ")
        );
        let d = &mut self.diagnostics[since + i];
        d.fixes.push(Fix {
            safe: false,
            rewrite: None,
            message: format!("define `{name}`"),
            edits: vec![Edit {
                span: Span::new(self.file, end, end),
                replacement: stub,
            }],
        });
    }
}

impl Checker<'_> {
    /// Whether `node` names a type, maybe qualified: `Profile`, `App.Profile`.
    fn is_type_path(&self, node: &Node) -> bool {
        let text = self.text_of(node);
        node.kind == K::NameExpr
            && text
                .rsplit('.')
                .next()
                .is_some_and(|last| last.starts_with(|c: char| c.is_ascii_uppercase()))
    }
}

#[cfg(test)]
mod tests {
    use crate::source::SourceMap;
    use crate::types::lint_tests::assert_fix;

    /// `text` after the first fix of the diagnostic with `code`.
    fn fixed(body: &str, code: &str) -> String {
        let text = format!(
            "module Probe exposing (..)\n\ntype Tri = A | B Float | C Float Float\n\n{body}\n"
        );
        let mut sources = SourceMap::default();
        let file = sources.add("Probe.fl", text.clone());
        let diagnostics = crate::check(&sources, file);
        let d = diagnostics
            .iter()
            .find(|d| d.code.to_string() == code)
            .unwrap_or_else(|| panic!("no {code}: {diagnostics:?}"));
        let mut out = text;
        for e in d.fixes[0].edits.iter().rev() {
            out.replace_range(e.span.start as usize..e.span.end as usize, &e.replacement);
        }
        out
    }

    #[test]
    fn a_missing_function_is_defined_after_its_caller() {
        let out = fixed(
            "f : Float -> String\nlet f n = describe n \"x\"",
            "FLICK-T001",
        );
        assert!(
            out.ends_with("let f n = describe n \"x\"\n\ndescribe : Float -> String -> String\nlet describe n arg2 = todo\n"),
            "{out}"
        );
    }

    #[test]
    fn a_stub_uses_the_return_type_expected_at_that_call_only() {
        for (body, signature, params) in [
            (
                "take_int : Int -> Bool\nlet take_int n = n == 0\n\nf : Float -> Bool\nlet f x = take_int (describe x)",
                "Float -> Int",
                "x",
            ),
            (
                "import NonEmpty as NE\n\nf : Int -> NE.NonEmpty Int\nlet f x = describe x",
                "Int -> NE.NonEmpty Int",
                "x",
            ),
            (
                "f : a -> Option a\nlet f x = describe x",
                "a -> Option a",
                "x",
            ),
            (
                "f : (Int -> Bool) -> String -> Bool\nlet f x = describe x",
                "(Int -> Bool) -> String -> Bool",
                "x",
            ),
            (
                "f : Int -> String\nlet f = describe _ true",
                "Int -> Bool -> String",
                "arg1 arg2",
            ),
        ] {
            assert_fix(
                body,
                "FLICK-T001",
                &format!("{body}\n\ndescribe : {signature}\nlet describe {params} = todo"),
            );
        }
    }

    #[test]
    fn a_stub_keeps_a_hole_when_there_is_no_expected_result() {
        let out = fixed("let f = describe \"x\"", "FLICK-T001");
        assert!(
            out.ends_with("describe : String -> _\nlet describe arg1 = todo\n"),
            "{out}"
        );
    }

    #[test]
    fn a_stub_includes_the_piped_argument_and_result() {
        for (call, signature, params) in [
            ("describe <| x", "Int -> String", "x"),
            ("x |> describe", "Int -> String", "x"),
            ("x |> describe true", "Bool -> Int -> String", "arg1 x"),
        ] {
            let body = format!("f : Int -> String\nlet f x = {call}");
            assert_fix(
                &body,
                "FLICK-T001",
                &format!("{body}\n\ndescribe : {signature}\nlet describe {params} = todo"),
            );
        }
    }

    #[test]
    fn schema_of_a_type_is_its_witness_now() {
        let out = fixed(
            "type alias Point = { x : Float }\n  deriving Schema\n\np : Schema Point\nlet p = schema Point",
            "FLICK-T001",
        );
        assert!(out.ends_with("let p = Point.schema\n"), "{out}");
    }

    #[test]
    fn clause_fixes_preserve_curried_columns_and_written_tuples() {
        for (domain, clauses, missing) in [
            (
                "Bool -> Bool",
                "| true, true -> 0\n  | false, false -> 1",
                "  | false, true -> todo\n  | true, false -> todo",
            ),
            (
                "(Bool, Bool)",
                "| (true, true) -> 0\n  | (false, false) -> 1",
                "  | (false, true) -> todo\n  | (true, false) -> todo",
            ),
            (
                "Bool -> Bool -> Bool",
                "| x, y, z when x && y && z -> 1",
                "  | _, _, _ -> todo",
            ),
        ] {
            let text = format!("f : {domain} -> Int\nlet f = fun\n  {clauses}");
            let want = format!("{text}\n{missing}");
            assert_fix(&text, "FLICK-T009", &want);
        }
    }

    #[test]
    fn missing_outer_arms_follow_the_written_inline_arms() {
        for (domain, clauses, fixed) in [
            (
                "Bool -> Bool -> Int",
                "fun | true -> fun | _ -> 0",
                "fun | true -> (fun | _ -> 0)\n  | false -> todo",
            ),
            (
                "Bool -> Int",
                "fun | x when x -> match x with | _ -> 0",
                "fun | x when x -> (match x with | _ -> 0)\n  | _ -> todo",
            ),
            (
                "Bool -> Bool -> Int",
                "fun b -> match b with | true -> fun | _ -> 0",
                "fun b -> match b with | true -> (fun | _ -> 0)\n  | false -> todo",
            ),
            (
                "Bool -> Bool -> Int",
                "(match _1 with | true -> match _2 with | _ -> 0)",
                "(match _1 with\n  | true -> match _2 with | _ -> 0\n  | false -> todo)",
            ),
            (
                "Bool -> Bool -> Int",
                "(match _1 with | true -> match _2 with\n    | _ -> 0)",
                "(match _1 with\n  | true -> match _2 with\n    | _ -> 0\n  | false -> todo)",
            ),
            (
                "Bool -> Bool -> String",
                "(match _1 with | b when b -> match _2 with\n    // keep this comment\n    | _ -> \"  | raw -> text  \" // keep with this arm\n)",
                "(match _1 with\n  | b when b -> match _2 with\n    // keep this comment\n    | _ -> \"  | raw -> text  \" // keep with this arm\n  | _ -> todo\n)",
            ),
            (
                "Bool -> Bool -> Int",
                "(match _1 with | true ->\n    match _2 with\n    | _ -> 0)",
                "(match _1 with | true ->\n    match _2 with\n    | _ -> 0\n  | false -> todo)",
            ),
        ] {
            let text = format!("f : {domain}\nlet f = {clauses}");
            let want = format!("f : {domain}\nlet f = {fixed}");
            assert_fix(&text, "FLICK-T009", &want);
        }
    }

    #[test]
    fn a_non_exhaustive_match_gets_the_missing_arms() {
        let out = fixed(
            "f : Tri -> Float\nlet f t =\n  match t with\n  | A -> 0",
            "FLICK-T009",
        );
        assert!(
            out.ends_with("  | A -> 0\n  | B _ -> todo\n  | C _ _ -> todo\n"),
            "{out}"
        );
    }
}
