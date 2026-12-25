//! Closed record overlays retain typed Go storage across changed field types.

use std::collections::BTreeMap;

use flick_backend_support::Known;
use flick_ir::{
    Exports, Expr, ExprKind, FileId, Initialization, Item, ItemKind, Lang, LangItem, Lit, Module,
    Namespace, Span, TypeInterner, TypeRef,
};

use super::{Bindings, Input, go_module};

#[test]
fn closed_record_overlay_keeps_typed_operands_and_result() {
    let span = Span::new(FileId::new(0), 0, 0);
    let mut types = TypeInterner::new();
    let int = types.named("Prelude", "Int", Vec::new());
    let string = types.named("Prelude", "String", Vec::new());
    let left_ty = types.record(
        vec![("x".into(), int.clone()), ("z".into(), int.clone())],
        None,
    );
    let right_ty = types.record(
        vec![("a".into(), int.clone()), ("x".into(), string.clone())],
        None,
    );
    let result_ty = types.record(
        vec![
            ("a".into(), int.clone()),
            ("x".into(), string),
            ("z".into(), int),
        ],
        None,
    );
    let literal = |value| Expr::new(ExprKind::Lit(value), span);
    let left = Expr::with_ty(
        ExprKind::Record(vec![
            ("x".into(), literal(Lit::Int(1))),
            ("z".into(), literal(Lit::Int(2))),
        ]),
        span,
        Some(left_ty),
    );
    let right = Expr::with_ty(
        ExprKind::Record(vec![
            ("a".into(), literal(Lit::Int(3))),
            ("x".into(), literal(Lit::String("right".into()))),
        ]),
        span,
        Some(right_ty),
    );
    let body = Expr::with_ty(
        ExprKind::RecordOverlay(Box::new(left), Box::new(right)),
        span,
        Some(result_ty.clone()),
    );
    let code = emit_body(body, result_ty);
    assert!(!code.contains("flickrt.RecordOverlay("), "{code}");
    assert!(
        code.contains(".f0") && code.contains(".f1"),
        "typed field reads: {code}"
    );
    assert!(
        !code.lines().any(|line| line.contains("flickrt.Value = R_")),
        "record temporaries retain their Go types: {code}"
    );
}

fn language_items() -> Vec<LangItem> {
    [(Lang::Int, "Int"), (Lang::String, "String")]
        .into_iter()
        .map(|(role, name)| LangItem {
            lang: role.name().into(),
            module: "Prelude".into(),
            namespace: Namespace::Type,
            name: name.into(),
            package: None,
        })
        .collect()
}

fn emit_body(body: Expr, result_ty: TypeRef) -> String {
    let span = body.span;
    let lang_items = language_items();
    let lang = Known::of(&lang_items);
    let module = Module {
        builtin: false,
        name: "App".into(),
        items: vec![Item {
            kind: ItemKind::Value {
                name: "result".into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: Some(result_ty),
                inline: None,
                optimize: None,
                body,
            },
            span,
        }],
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
    };
    let empty = BTreeMap::new();
    let bindings = Bindings::parse([]);
    let own = [&module];
    let input = Input {
        own: &own,
        builtins: &[],
        entry: "App",
        suites: &[],
        test: false,
        paths: &empty,
        lines: &[],
        sources: &[],
        foreign: &BTreeMap::new(),
        bindings: &bindings,
        lang: &lang,
    };
    let output = go_module(&input, "App");
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
    output.files.into_iter().next().expect("one Go module").1
}

#[test]
fn fully_overwritten_record_operands_are_evaluated_without_unused_temporaries() {
    let span = Span::new(FileId::new(0), 0, 0);
    let mut types = TypeInterner::new();
    let string = types.named("Prelude", "String", Vec::new());
    let record = types.record(vec![("value".into(), string)], None);
    let operand = |text: &str| {
        Expr::with_ty(
            ExprKind::Record(vec![(
                "value".into(),
                Expr::new(ExprKind::Lit(Lit::String(text.into())), span),
            )]),
            span,
            Some(record.clone()),
        )
    };
    let body = Expr::with_ty(
        ExprKind::RecordOverlay(
            Box::new(operand("overwritten")),
            Box::new(operand("winner")),
        ),
        span,
        Some(record.clone()),
    );
    let code = emit_body(body, record);
    assert_eq!(code.matches("\"overwritten\"").count(), 1, "{code}");
    assert_eq!(code.matches("\"winner\"").count(), 1, "{code}");
    assert!(
        code.find("\"overwritten\"") < code.find("\"winner\""),
        "{code}"
    );
    for line in code
        .lines()
        .filter(|line| line.trim_start().starts_with("var t"))
    {
        let name = line.split_whitespace().nth(1).expect("temporary name");
        let uses = code
            .split(|ch: char| !ch.is_ascii_alphanumeric() && ch != '_')
            .filter(|word| *word == name)
            .count();
        assert!(uses > 1, "unused generated temporary `{name}`: {code}");
    }
}
