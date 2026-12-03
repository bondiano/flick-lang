use super::tests::{errors, parse_str, sexp, sexp_of};
use crate::diagnostics::codes;
use crate::syntax::fields::{self, FieldMode};
use crate::syntax::kind::SyntaxKind as K;

#[test]
fn field_modes_retain_the_modifier_span_separately_from_the_label() {
    let src = "type alias T = { title : String; mut atomic : Int; atomic /* count */ catch : Int }";
    let parsed = parse_str(src);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let declaration = parsed.tree.nodes().next().expect("type declaration");
    let record = declaration
        .nodes()
        .find(|n| n.kind == K::RecordType)
        .expect("record type");
    let modes: Vec<_> = record
        .nodes()
        .map(|field| {
            let label = field
                .child_tokens()
                .find(|t| t.kind == K::Ident)
                .expect("field label");
            let span = fields::mode_token(field).map(|t| t.start..t.end);
            (fields::mode(field), span, label.text(src))
        })
        .collect();
    assert_eq!(
        modes,
        [
            (FieldMode::Plain, None, "title"),
            (FieldMode::Mutable, Some(33..36), "atomic"),
            (FieldMode::Atomic, Some(51..57), "catch"),
        ]
    );
}

#[test]
fn field_modes_preserve_labels_and_attribute_order() {
    let src = "type alias Slots = {\n  mut next : Int\n  atomic hits : Int\n  atomic : Bool\n  @skip\n  mut catch : Int\n}";
    assert_eq!(
        sexp(src),
        "(TypeDecl type alias Slots = (RecordType { (RecordTypeField mut next : (NameType Int)) \
         (RecordTypeField atomic hits : (NameType Int)) (RecordTypeField atomic : (NameType Bool)) \
         (RecordTypeField (Attribute @ skip) mut catch : (NameType Int)) }))"
    );
    assert_eq!(parse_str(src).tree.text(src), src);
    // The effect row can still apply an ordinary name `atomic` to a type parameter.
    assert!(errors("f : Unit ->{atomic s} Unit").is_empty());
    // In a same-line field attribute, a bare word before the label is its argument.
    assert!(
        sexp("type alias Old = { @tag atomic field : Int }")
            .contains("(Attribute @ tag atomic) field :")
    );
}

#[test]
fn repeated_field_modes_report_the_second_modifier_and_recover() {
    for (first, duplicate) in [
        ("mut", "mut"),
        ("mut", "atomic"),
        ("atomic", "mut"),
        ("atomic", "atomic"),
    ] {
        let src = format!(
            "type alias Slots = {{ {first} {duplicate} value : Int; next : Bool }}\nlet done = 1"
        );
        let parsed = parse_str(&src);
        assert_eq!(parsed.diagnostics.len(), 1, "{:?}", parsed.diagnostics);
        let d = &parsed.diagnostics[0];
        let start = src.find(first).expect("first modifier in the fixture") + first.len() + 1;
        assert_eq!(
            d.span.expect("duplicate modifier span").range(),
            start..start + duplicate.len()
        );
        assert_eq!(d.code, codes::S007);
        assert_eq!(parsed.tree.text(&src), src);
        let shape = sexp_of(&parsed.tree, &src);
        assert!(
            shape.contains("(RecordTypeField next : (NameType Bool))"),
            "{shape}"
        );
        assert!(
            shape.ends_with("(LetDecl let (VarPat done) = (Block (Literal 1)))"),
            "{shape}"
        );
    }
}
