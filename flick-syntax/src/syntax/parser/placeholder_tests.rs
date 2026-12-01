use super::tests::{errors, sexp};

#[test]
fn numbered_placeholders_cannot_be_names() {
    for (src, name) in [
        ("let _1 = 10", "_1"),
        ("let f _1 = 1", "_1"),
        ("let f = fun _2 -> 1", "_2"),
        ("let r = { _1 = 1 }", "_1"),
        ("type alias R = { _1 : Int }", "_1"),
        ("f : _1 -> Int", "_1"),
        ("_1 : Int", "_1"),
        ("let r = x._1", "_1"),
        ("let g x =\n  match x with\n  | _1 -> 1", "_1"),
    ] {
        assert_eq!(errors(src), [format!("FLICK-S021 {name}")], "{src}");
    }
}

#[test]
fn numbered_placeholders_outside_a_section_are_reported() {
    assert_eq!(errors("let a = _1"), ["FLICK-S022 _1"]);
    assert_eq!(errors("let a = f _1 x"), ["FLICK-S022 _1"]);
    assert_eq!(errors("let a = _2 - _1"), ["FLICK-S022 _2"]);
    assert_eq!(
        errors("let a = _02 + f _300"),
        ["FLICK-S020 _02", "FLICK-S020 _300"]
    );
}

#[test]
fn a_misused_placeholder_recovers_at_the_next_declaration() {
    assert_eq!(
        errors("let _01 = 1\nlet b = 2\nlet c _3 = 3\nlet d = 4\n"),
        ["FLICK-S020 _01", "FLICK-S021 _3"]
    );
}

#[test]
fn underscore_and_underscored_names_keep_their_meaning() {
    assert_eq!(
        sexp("let g = f _1_value _"),
        "(LetDecl let (VarPat g) = (Block (AppExpr (NameExpr f) (NameExpr _1_value) (HoleExpr _))))"
    );
    assert!(errors("let f _value = match _value with\n  | _ -> value_1").is_empty());
    assert!(errors("f : _ -> Int").is_empty());
}
