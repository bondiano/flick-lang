//! Advice for a failed type comparison. None of these suggestions applies an edit.

use std::fmt::Write;

use super::{Checker, Elem, Lang, Type, uncaptured};

impl Checker<'_> {
    /// Prefer suggestions that address the whole expression before explaining
    /// the pair of subtypes that failed to unify.
    pub(super) fn expression_hint(&self, actual: &Type, expected: &Type) -> Option<String> {
        self.missing_arguments(actual, expected)
            .or_else(|| self.wrapped_value_hint(actual, expected))
    }

    /// Compare the whole expression, not a pair of components found by
    /// unification: matching a list cannot unwrap an option in its elements.
    fn wrapped_value_hint(&self, actual: &Type, expected: &Type) -> Option<String> {
        let actual = self.whnf(actual);
        let (head, args) = actual.spine();
        let (payload, success, failure) = match args[..] {
            [item] if head.is_lang(Lang::Option) => (item, "Some", "None"),
            [_, item] if head.is_lang(Lang::Result) => (item, "Ok", "Err"),
            _ => return None,
        };
        let payload = self.zonk(&self.whnf(payload));
        if payload.contains(&mut |t| matches!(t, Type::Error | Type::Meta(_)))
            || payload != self.zonk(&self.whnf(expected))
        {
            return None;
        }
        let mut hint = format!(
            "match on `{success} value` to get `{}` and handle `{failure}` separately",
            self.show(&payload)
        );
        if let Some(returns) = &self.cx.stage.returns {
            let returns = self.whnf(returns);
            let (result, params) = returns.spine();
            if result == head
                && match (args.as_slice(), params.as_slice()) {
                    ([_], [_]) => true,
                    ([err, _], [target, _]) => self.zonk(err) == self.zonk(target),
                    _ => false,
                }
            {
                let _ = write!(hint, ", or use `?` to return `{failure}` early");
            }
        }
        Some(hint)
    }

    /// Only suggest additional arguments when the whole expression is a
    /// function and its result is known to match the required value.
    fn missing_arguments(&self, actual: &Type, expected: &Type) -> Option<String> {
        // A returned closure can carry a capture qualifier between arrows.
        // Match the source types printed by mismatch_types.
        let actual = uncaptured(&self.zonk(actual));
        let expected = uncaptured(&self.zonk(expected));
        if !actual.is_pure_arrow()
            || matches!(expected, Type::Fun { .. })
            || actual.contains(&mut |t| matches!(t, Type::Error | Type::Meta(_)))
        {
            return None;
        }
        let mut args = Vec::new();
        let mut ty = &actual;
        while let Type::Fun { param, result, .. } = ty {
            if !ty.is_pure_arrow() || matches!(**param, Type::Erased(_)) {
                return None;
            }
            args.push(format!("`{}`", self.show(param)));
            ty = result;
        }
        if *ty != expected {
            return None;
        }
        let result = self.show(ty);
        Some(match args.as_slice() {
            [one] => format!("passing one more argument of type {one} would give `{result}`"),
            _ => format!(
                "passing {} more arguments of types {} would give `{result}`",
                args.len(),
                args.join(", ")
            ),
        })
    }

    pub(super) fn mismatch_hint(&self, a: &Type, b: &Type, actual: &str, expected: &str) -> String {
        let errors = |ty: &Type| ty.spine().0.is_lang(Lang::Errors);
        match (a, b) {
            (Type::Fun { effects: e1, .. }, Type::Fun { effects: e2, .. })
                if e1.is_some() != e2.is_some() =>
            {
                "a pure function `->` and a runtime function `->{…}` are different types".to_owned()
            }
            (x, y) if errors(x) || errors(y) => {
                let (row, other) = if errors(x) { (x, y) } else { (y, x) };
                let shown = self.show(other);
                let named = |label: &Elem| {
                    self.errors_row(row)
                        .is_some_and(|n| n.entries.iter().any(|(l, _)| l == label))
                };
                match self.error_label(other) {
                    None => format!(
                        "`{shown}` is not an error; an error row holds types declared with `type error`, so convert the value into one first"
                    ),
                    // (Errors-In) types a term, not the types built of it
                    Some(label) if named(&label) => format!(
                        "a term of `{shown}` has the type `{}`, but a type built of `{shown}` is not one built of it: build the value again, as `fun x -> f x`",
                        self.show(row)
                    ),
                    Some(_) => {
                        format!("`{shown}` is not one of the errors of `{}`", self.show(row))
                    }
                }
            }
            _ => {
                // here the difference may be the `forall` itself
                let show = |t: &Type| match t {
                    Type::Forall { .. } => self.show_exact(t),
                    _ => self.show(t),
                };
                let (sa, sb) = (show(a), show(b));
                if sa == sb && self.show_qualified(a) != self.show_qualified(b) {
                    format!(
                        "`{}` and `{}` are distinct nominal types; use one module result or convert the values explicitly",
                        self.show_qualified(a),
                        self.show_qualified(b)
                    )
                } else if sa == actual && sb == expected || sa == expected && sb == actual {
                    String::new()
                } else {
                    format!("`{sa}` is not `{sb}`")
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::diagnostics::codes;
    use crate::types::lint_tests::{HEAD, check};

    #[test]
    fn wrapped_value_hints_require_the_success_type_at_the_mismatch_site() {
        for (input, output, expr, hint) in [
            ("Option Int", "Int", "twice n", Some("Some")),
            ("Result String Int", "Int", "twice n", Some("Ok")),
            ("Option Int", "Option Int", "Some (twice n)", Some("`?`")),
            (
                "Result String Int",
                "Result String Int",
                "Ok (twice n)",
                Some("`?`"),
            ),
            ("Result Int String", "Int", "twice n", None),
            ("List (Option Int)", "List Int", "n", None),
        ] {
            let diagnostics = check(&format!(
                "{HEAD}twice : Int -> Int\nlet twice x = x + x\n\nf : {input} -> {output}\nlet f n = {expr}\n"
            ));
            let error = diagnostics
                .iter()
                .find(|d| d.code == codes::T003)
                .expect("mismatch");
            let advice = error.fixes.iter().find(|f| f.message.contains("match on"));
            match hint {
                Some(needle) => {
                    let fix = advice.unwrap_or_else(|| panic!("{error:?}"));
                    assert!(fix.message.contains(needle), "{fix:?}");
                    assert!(fix.edits.is_empty());
                    assert_eq!(fix.message.contains("`?`"), needle == "`?`");
                }
                None => assert!(advice.is_none(), "{error:?}"),
            }
        }
    }

    #[test]
    fn a_missing_argument_hint_requires_a_matching_result() {
        let prefix = format!(
            "{HEAD}format : Int -> Bool -> String\nlet format x b = if b then show x else \"\"\n\nitems : List (Bool -> String)\nlet items = [format 1]\n\n"
        );
        for (ty, expr, hint) in [
            (
                "String",
                "format 1",
                Some("passing one more argument of type `Bool` would give `String`"),
            ),
            (
                "String",
                "format",
                Some("passing 2 more arguments of types `Int`, `Bool` would give `String`"),
            ),
            ("Bool", "format 1", None),
            ("List String", "items", None),
        ] {
            let diagnostics = check(&format!("{prefix}g : {ty}\nlet g = {expr}\n"));
            let [error] = diagnostics.as_slice() else {
                panic!("{diagnostics:?}")
            };
            assert_eq!(error.code, codes::T003, "{error:?}");
            let advice = error
                .fixes
                .iter()
                .find(|f| f.message.contains("more argument"));
            assert_eq!(advice.map(|f| f.message.as_str()), hint, "{error:?}");
            assert!(advice.is_none_or(|f| f.edits.is_empty()));
        }
        let valid = format!("{prefix}g : Bool -> String\nlet g = format 1\n");
        assert!(check(&valid).is_empty());
    }
}
