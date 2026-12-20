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
