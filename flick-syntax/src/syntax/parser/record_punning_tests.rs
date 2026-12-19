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
