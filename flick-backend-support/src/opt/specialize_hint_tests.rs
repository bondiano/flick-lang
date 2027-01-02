//! The `@inline` hint of a function on its numeric copies: a copy keeps the
//! hint of the function it copies, never that of another of the same name.

use std::collections::BTreeMap;

use flick_ir::{
    Dict, Exported, Exports, Expr, ExprKind, FileId, Initialization, InlineHint, Item, ItemKind,
    LangItem, Lit, Module, Namespace, NoAlloc, Param, Pat, Span, Stage,
};

use super::names_only;
use crate::Known;
use crate::names::source_name;

fn at() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

fn lang() -> Vec<LangItem> {
    let item = |lang: &str, module: &str, namespace, name: &str| LangItem {
        lang: lang.into(),
        module: module.into(),
        namespace,
        name: name.into(),
        package: None,
    };
    vec![
        item("numeric", "Numeric", Namespace::Type, "Numeric"),
        item("int", "Prelude", Namespace::Type, "Int"),
        item("add", "Numeric", Namespace::Value, "add"),
    ]
}

fn value(name: &str, dicts: &[&str], inline: Option<InlineHint>, body: Expr) -> Item {
    Item {
        kind: ItemKind::Value {
            name: name.into(),
            type_params: Vec::new(),
            dicts: dicts.iter().map(|&d| d.into()).collect(),
            dict_constraints: Vec::new(),
            ty: None,
            inline,
            optimize: None,
            body,
        },
        span: at(),
    }
}

fn app(func: Expr, arg: Expr) -> Expr {
    let kind = ExprKind::App {
        func: Box::new(func),
        arg: Box::new(arg),
        stage: Stage::Pure,
        arg_first: false,
    };
    Expr::new(kind, at())
}

fn global(module: &str, name: &str) -> Expr {
    let kind = ExprKind::Global {
        module: module.into(),
        name: name.into(),
        type_args: Vec::new(),
    };
    Expr::new(kind, at())
}

/// `fun x -> add x x` over the dictionary `d`, as `f`.
fn doubling(inline: Option<InlineHint>) -> Item {
    let x = || Expr::new(ExprKind::Local("x".into()), at());
    let add = ExprKind::Method {
        dict: Dict::Given("d".into()),
        name: "add".into(),
        type_args: Vec::new(),
    };
    let lambda = ExprKind::Lambda {
        params: vec![Param {
            pat: Pat::Bind("x".into()),
            stage: Stage::Pure,
            ty: None,
            binder_types: Vec::new(),
        }],
        body: Box::new(app(app(Expr::new(add, at()), x()), x())),
    };
    value("f", &["d"], inline, Expr::new(lambda, at()))
}

/// `f` of `module` called with the `Numeric Int` instance, as `name`.
fn caller(name: &str, module: &str) -> Item {
    let int = Dict::Instance {
        module: "Numeric".into(),
        name: "Numeric Int".into(),
        args: Vec::new(),
    };
    let head = Expr::new(
        ExprKind::Dicts(Box::new(global(module, "f")), vec![int]),
        at(),
    );
    value(
        name,
        &[],
        None,
        app(head, Expr::new(ExprKind::Lit(Lit::Int(3)), at())),
    )
}

fn module(name: &str, items: Vec<Item>) -> Module {
    Module {
        builtin: false,
        name: name.into(),
        items,
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
    }
}

/// The hint of the value the call in `caller` names.
fn hint_of_callee(module: &Module, caller: &str) -> Option<InlineHint> {
    let target = module.items.iter().find_map(|item| match &item.kind {
        ItemKind::Value { name, body, .. } if name == caller => match &body.spine().0.kind {
            ExprKind::Global { name, .. } => Some(name.clone()),
            other => panic!("{caller} calls {other:?}"),
        },
        _ => None,
    });
    let target = target.expect("the caller");
    assert_ne!(target, "f", "{caller} still calls the generic function");
    let found = module.items.iter().find_map(|item| match &item.kind {
        ItemKind::Value { name, inline, .. } if *name == target => Some(*inline),
        _ => None,
    });
    found.unwrap_or_else(|| panic!("no copy `{target}`"))
}

#[test]
fn a_copy_keeps_the_hint_of_the_function_it_copies() {
    let lang = lang();
    let known = Known::of(&lang);
    let lib = module("Lib", vec![doubling(Some(InlineHint::Never))]);
    let generics = |m: &str, n: &str| (m == "Lib").then(|| names_only(&lib, n, &|_| true))?;
    let mut own = module(
        "App",
        vec![
            doubling(None),
            caller("of_lib", "Lib"),
            caller("of_app", "App"),
        ],
    );
    super::specialize::specialize(&mut own, &generics, &known);
    assert_eq!(hint_of_callee(&own, "of_lib"), Some(InlineHint::Never));
    assert_eq!(hint_of_callee(&own, "of_app"), None);

    let mut hinted = module(
        "App",
        vec![doubling(Some(InlineHint::Always)), caller("of_app", "App")],
    );
    super::specialize::specialize(&mut hinted, &|_: &str, _: &str| None, &known);
    assert_eq!(hint_of_callee(&hinted, "of_app"), Some(InlineHint::Always));
}

/// A copy is at its call when it comes from another module, whose places mean
/// nothing in this one.
#[test]
fn a_copy_of_a_marked_function_is_marked() {
    let lang = lang();
    let known = Known::of(&lang);
    let place = |start| Span::new(FileId::new(0), start, start + 1);
    let marked = |name: &str, items| {
        let mut module = module(name, items);
        module.exports.no_alloc.push(NoAlloc {
            item: "f".into(),
            span: place(7),
        });
        module
    };
    let lib = marked("Lib", vec![doubling(None)]);
    let generics = |m: &str, n: &str| (m == "Lib").then(|| names_only(&lib, n, &|_| true))?;
    let items = vec![
        doubling(None),
        caller("of_lib", "Lib"),
        caller("of_app", "App"),
    ];
    let mut own = marked("App", items);
    super::specialize::specialize(&mut own, &generics, &known);
    let mut marks: Vec<_> = (own.exports.no_alloc.iter())
        .map(|mark| (source_name(&mark.item), &*mark.item, mark.span))
        .collect();
    marks.sort_unstable_by_key(|&(_, item, _)| item);
    let expected = [
        ("f", "Lib$f$Numeric_Int", at()),
        ("f", "f", place(7)),
        ("f", "f$Numeric_Int", place(7)),
    ];
    assert_eq!(marks, expected);
    assert_eq!(source_name("$lambda"), "$lambda");
}

#[test]
fn optimize_modes_control_numeric_copies_of_imported_functions() {
    use flick_ir::OptimizeMode;

    let lang = lang();
    let known = Known::of(&lang);
    for mode in [OptimizeMode::Speed, OptimizeMode::Size, OptimizeMode::None] {
        let mut f = doubling(None);
        let ItemKind::Value { optimize, .. } = &mut f.kind else {
            unreachable!()
        };
        *optimize = Some(mode);
        let lib = module("Lib", vec![f]);
        let generics = |m: &str, n: &str| (m == "Lib").then(|| names_only(&lib, n, &|_| true))?;
        let mut app = module("App", vec![caller("of_lib", "Lib")]);
        super::specialize::specialize(&mut app, &generics, &known);
        if mode == OptimizeMode::None {
            assert_eq!(app.items, [caller("of_lib", "Lib")]);
        } else {
            assert_eq!(app.items.len(), 2);
            assert_eq!(app.items[1].optimize_mode(), Some(mode));
        }
    }
}

#[test]
fn an_unavailable_body_is_no_unannotated_one() {
    let private = value("g", &[], Some(InlineHint::Always), global("Lib", "hidden"));
    let lib = module("Lib", vec![doubling(None), private]);
    let exported = |n: &str| n != "hidden";
    let unannotated = names_only(&lib, "f", &exported).expect("an available body");
    assert_eq!(unannotated.inline, None);
    // a body naming what its module keeps cannot be copied, hint or not
    assert!(names_only(&lib, "g", &exported).is_none());
    let available = names_only(&lib, "g", &|_| true).expect("the evaluator's view");
    assert_eq!(available.inline, Some(InlineHint::Always));
}

#[test]
fn a_body_naming_a_helper_its_module_exports_in_ir_can_be_copied() {
    // a `@pure_impl` helper: exported in the IR for the call sites dispatched
    // to it, but absent from the interface the caller's predicate reads
    let wrapper = value("wrap", &[], None, global("Lib", "map_pure"));
    let helper = value(
        "map_pure",
        &[],
        None,
        Expr::new(ExprKind::Lit(Lit::Unit), at()),
    );
    let mut lib = module("Lib", vec![wrapper, helper]);
    let interface_only = |n: &str| n == "wrap";
    assert!(names_only(&lib, "wrap", &interface_only).is_none());
    lib.exports.values.push(Exported {
        name: "map_pure".into(),
        sync: None,
        projection: None,
        ownership: None,
    });
    assert!(names_only(&lib, "wrap", &interface_only).is_some());
}
