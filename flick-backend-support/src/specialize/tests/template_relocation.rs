use super::super::{
    DefKey, SpecializeConfig, specialize, specialize_with_templates, templates::Templates,
};
use super::{app, bare, base_program, empty_mod, fun, lam, span, var};
use crate::layout::PrimitiveTable;
use flick_ir::{Expr, ExprKind, FileId, Item, ItemKind, Lit, Program, Span};

pub(super) fn fixture() -> (Program, Vec<DefKey>) {
    let a = var("a");
    let int = bare("Prelude", "Int");
    let mut modules = Vec::new();
    for (module, value) in [("First", 17), ("Second", 42)] {
        let id = Item {
            span: span(),
            kind: ItemKind::Value {
                name: "id".into(),
                type_params: vec!["a".into()],
                dicts: vec![],
                dict_constraints: vec![],
                ty: Some(fun(a.clone(), a.clone())),
                inline: None,
                optimize: None,
                body: lam(
                    "x",
                    a.clone(),
                    Expr::with_ty(ExprKind::Local("x".into()), span(), Some(a.clone())),
                ),
            },
        };
        let main = Item {
            span: span(),
            kind: ItemKind::Value {
                name: "main".into(),
                type_params: vec![],
                dicts: vec![],
                dict_constraints: vec![],
                ty: Some(int.clone()),
                inline: None,
                optimize: None,
                body: app(
                    Expr::with_ty(
                        ExprKind::Global {
                            module: module.into(),
                            name: "id".into(),
                            type_args: vec![int.clone()],
                        },
                        span(),
                        Some(fun(int.clone(), int.clone())),
                    ),
                    Expr::with_ty(ExprKind::Lit(Lit::Int(value)), span(), Some(int.clone())),
                    Some(int.clone()),
                ),
            },
        };
        modules.push(empty_mod(module, vec![id, main], vec![]));
    }
    let roots = vec![
        ("Second".into(), "main".into()),
        ("First".into(), "id".into()),
        ("First".into(), "main".into()),
    ];
    (base_program(modules), roots)
}

#[test]
fn rebind_template_spans_and_reject_body_or_origin_changes() {
    let (mut program, roots) = fixture();
    let primitives = PrimitiveTable::target_64();
    let config = SpecializeConfig {
        compute_layouts: false,
        ..SpecializeConfig::default()
    };
    let run = |program: &Program, ns: &str, bytes: &[u8]| {
        let mut bank = Templates::new(&program.lang);
        bank.open("First".into(), ns.into(), bytes);
        let result = specialize_with_templates(program, &roots, &primitives, &config, &bank)
            .expect("specialization");
        assert_eq!(
            result,
            specialize(program, &roots, &primitives, &config).expect("clean reference")
        );
        let page = bank.pages().pop().expect("reachable First.id");
        let counters = *page.uses.values().next().expect("one specialized First.id");
        (page.bytes, counters)
    };
    let (page, initial_counts) = run(&program, "locked-origin-a", &[]);
    assert_eq!(initial_counts, (0, 1));
    let first = program
        .modules
        .iter_mut()
        .find(|m| m.name == "First")
        .expect("first module");
    first.each_span_mut(&mut |s| *s = Span::new(FileId::new(1), s.start + 11, s.end + 11));
    assert_eq!(run(&program, "locked-origin-a", &page).1, (1, 0));
    assert_eq!(run(&program, "locked-origin-b", &page).1, (0, 1));
    let first = program
        .modules
        .iter_mut()
        .find(|m| m.name == "First")
        .expect("first module");
    let ItemKind::Value { body, .. } = &mut first.items[0].kind else {
        panic!("First.id value")
    };
    let ExprKind::Lambda { body, .. } = &mut body.kind else {
        panic!("First.id lambda")
    };
    let always = Expr::with_ty(
        ExprKind::Lit(Lit::Bool(true)),
        span(),
        Some(bare("Prelude", "Bool")),
    );
    body.kind = ExprKind::If(Box::new(always), body.clone(), body.clone());
    assert_eq!(run(&program, "locked-origin-a", &page).1, (0, 1));
}
