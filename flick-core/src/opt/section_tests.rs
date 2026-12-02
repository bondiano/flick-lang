//! A section and the explicit function it stands for build to the same
//! release code: the spelling adds no wrapper, allocation or dispatch of its
//! own, as each lowers to that function before the optimizer sees it.

use std::fmt::Write as _;

use super::projection_tests::{app, definition};

/// `js` with each identifier renamed by its first appearance, so two
/// definitions that differ only in the names they bind compare equal.
pub(super) fn alpha(js: &str) -> String {
    let mut names: Vec<String> = Vec::new();
    let mut out = String::new();
    let mut chars = js.char_indices().peekable();
    while let Some((at, c)) = chars.next() {
        if c.is_alphabetic() || c == '_' || c == '$' {
            let mut end = at + c.len_utf8();
            while let Some(&(i, d)) = chars.peek() {
                if !(d.is_alphanumeric() || d == '_' || d == '$') {
                    break;
                }
                end = i + d.len_utf8();
                chars.next();
            }
            let name = &js[at..end];
            let index = names.iter().position(|n| n == name).unwrap_or_else(|| {
                names.push(name.to_owned());
                names.len() - 1
            });
            let _ = write!(out, "v{index}");
        } else {
            out.push(c);
        }
    }
    out
}

#[test]
fn each_section_builds_to_its_explicit_function() {
    for (signature, sugar, explicit) in [
        (
            "List Int -> List Int",
            "xs = List.map (* 2) xs",
            "xs = List.map (fun x -> x * 2) xs",
        ),
        ("Int", "= (_2 - _1) 3 10", "= (fun a b -> b - a) 3 10"),
        (
            "List Int -> Int",
            "xs = List.fold_left (+) 0 xs",
            "xs = List.fold_left (fun a b -> a + b) 0 xs",
        ),
        (
            "List Float -> Float",
            "xs = List.fold_left (+) 0.0 xs",
            "xs = List.fold_left (fun a b -> a + b) 0.0 xs",
        ),
        (
            "List User -> List String",
            "us = List.map (_.name ++ \"!\") us",
            "us = List.map (fun u -> u.name ++ \"!\") us",
        ),
        (
            "List Int -> List Int",
            "xs = List.map (_1 * _1) xs",
            "xs = List.map (fun x -> x * x) xs",
        ),
        (
            "User -> User",
            "= ({ ..._1; name = _1.name ++ \"?\" })",
            "= fun u -> { ...u; name = u.name ++ \"?\" }",
        ),
    ] {
        let js = app(
            "sugar, explicit",
            &format!(
                "sugar : {signature}\nlet sugar {sugar}\n\nexplicit : {signature}\nlet explicit {explicit}\n"
            ),
        );
        let (s, e) = (definition(&js, "sugar"), definition(&js, "explicit"));
        assert_eq!(
            alpha(s.replace("sugar", "f").trim()),
            alpha(e.replace("explicit", "f").trim()),
            "{sugar}\n{s}\n{e}"
        );
    }
}
