use super::tests::{errors, sexp};
use crate::diagnostics::codes;
use crate::source::FileId;
use crate::syntax::parse;

#[test]
fn record_field_punning_parses_in_literals_and_updates_and_rejects_reserved_keywords() {
    let lit = sexp("let r = { a; b; c = 1 }\n");
    assert!(
        lit.contains(
            "(RecordField (NameExpr a)) ; (RecordField (NameExpr b)) ; (RecordField c = (Block (Literal 1)))"
        ),
        "{lit}"
    );
    let update = sexp("let u = { ...state; version; tab }\n");
    assert!(
        update.contains(
            "(RecordSpread ... (NameExpr state)) ; (RecordField (NameExpr version)) ; (RecordField (NameExpr tab))"
        ),
        "{update}"
    );
    assert!(errors("let m = {\n  name\n  email\n}\n").is_empty());
    assert!(errors("let r = { catch = handler; orelse = fallback }\n").is_empty());
    for (src, needle) in [
        ("let r = { catch }\n", "{ catch = handler }"),
        ("let r = { ...base; orelse }\n", "orelse = value"),
    ] {
        let diags = parse(src, FileId::default()).diagnostics;
        assert!(
            diags
                .iter()
                .any(|d| d.code == codes::S007 && d.message.contains(needle)),
            "{src}: {diags:?}"
        );
    }
}

#[test]
fn dotted_record_update_paths_parse_and_reject_missing_equals() {
    let nested = sexp("let next = { ...state; user.address.city = \"London\"; active = true }\n");
    assert!(
        nested.contains(
            "(RecordField user . address . city = (Block (Literal \"London\"))) ; (RecordField active = (Block (Literal true)))"
        ),
        "{nested}"
    );
    assert!(errors("let next = { ...state; user.name = \"Ada\"; user.age = 30 }\n").is_empty());
    assert!(errors("let next = { ...state; catch.handler = f; a.orelse = 1 }\n").is_empty());
    assert!(
        !errors("let bad = { ...state; user.address }\n").is_empty(),
        "dotted record field without `=` must fail to parse"
    );
    assert!(
        !errors("let bad = { ...state; user. }\n").is_empty(),
        "trailing dot in record field path must fail to parse"
    );
}

#[test]
fn optional_record_type_fields_parse_and_reject_mut_or_atomic_modifiers() {
    let rec = sexp("type alias Filter = { slug? : String; tag? : String; limit : Int }\n");
    assert!(
        rec.contains(
            "(RecordTypeField slug ? : (NameType String)) ; (RecordTypeField tag ? : (NameType String)) ; (RecordTypeField limit : (NameType Int))"
        ),
        "{rec}"
    );
    assert!(errors("type alias Open r = { a? : Int | r }\n").is_empty());
    assert!(errors("type alias Contextual = { atomic? : Bool; catch? : String }\n").is_empty());
    for src in [
        "type alias BadMut = { mut count? : Int }\n",
        "type alias BadAtomic = { atomic hits? : Int }\n",
    ] {
        let diags = parse(src, FileId::default()).diagnostics;
        assert!(
            diags
                .iter()
                .any(|d| d.code == codes::S007 && d.message.contains("optional record field")),
            "{src}: {diags:?}"
        );
    }
}

#[test]
fn missing_record_separator_preserves_both_fields_and_offers_one_edit() {
    for (src, end, node) in [
        (
            r#"let r = { name = "Ada" email = "a@b" }"#,
            r#""Ada""#,
            "RecordField",
        ),
        (
            "type alias User = { name : String email : String }",
            "String",
            "RecordTypeField",
        ),
        (
            "let r = { name = f x /* note */ email = g y }",
            "f x",
            "RecordField",
        ),
        (
            "type alias User a = { name : List a email? : String }",
            "List a",
            "RecordTypeField",
        ),
    ] {
        let parsed = super::tests::parse_str(src);
        let [diagnostic] = parsed.diagnostics.as_slice() else {
            panic!("{src}: {:?}", parsed.diagnostics);
        };
        assert_eq!(diagnostic.code, codes::S007);
        assert_eq!(&src[diagnostic.span.expect("next field").range()], "email");
        let at = src.find(end).expect("previous field") + end.len();
        assert_eq!(diagnostic.related.len(), 1);
        assert_eq!(diagnostic.related[0].span.range(), at..at);
        let [fix] = diagnostic.fixes.as_slice() else {
            panic!("{diagnostic:?}")
        };
        assert!(!fix.safe);
        let [edit] = fix.edits.as_slice() else {
            panic!("{fix:?}")
        };
        assert_eq!(edit.span.range(), at..at);
        assert_eq!(edit.replacement, ";");
        let tree = super::tests::sexp_of(&parsed.tree, src);
        assert_eq!(tree.matches(node).count(), 2, "{tree}");
        let mut fixed = src.to_owned();
        fixed.replace_range(edit.span.range(), &edit.replacement);
        assert_eq!(sexp(&fixed).replacen(" ; ", " ", 1), tree);
    }
}

#[test]
fn record_separator_recovery_keeps_applications_and_nested_contexts() {
    for source in [
        "let r = { a = f x; b = y == z }",
        "let r = { a = x = y; b = g (f x) }",
        "let r = { a = { x = f y; z = b }; c = x }",
        "let r = {\n  a = f x\n  b = y\n}",
        "type alias R a r = { a : List a; b : { name : String } | r }",
        "type alias R a = {\n  a : List a\n  b : String\n}",
    ] {
        assert_eq!(errors(source), Vec::<String>::new(), "{source}");
    }
}
