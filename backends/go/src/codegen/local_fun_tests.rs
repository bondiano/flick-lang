//! Unit tests for direct Go local `Stmt::Fun` emission, mutual recursion, and
//! fiber omission.

use std::collections::{BTreeMap, HashSet};

use flick_backend_support::Known;
use flick_ir::{
    Arith, BinOp, Exports, Expr, ExprKind, FileId, Initialization, Item, ItemKind, Lang, LangItem,
    Lit, Module, Namespace, Num, Param, Pat, Span, Stage, Stmt, TypeInterner, TypeRef,
};

use super::order::collect_shapes;
use super::shape::Shape;
use super::{Bindings, Input, go_module, go_type};

fn parity_stmt(
    sp: Span,
    int_ty: &TypeRef,
    bool_ty: &TypeRef,
    name: &str,
    other: &str,
    base: bool,
) -> Stmt {
    let n_ref = Expr::with_ty(ExprKind::Local("n".into()), sp, Some(int_ty.clone()));
    let cond = Expr::with_ty(
        ExprKind::Binary(
            BinOp::Eq,
            Box::new(n_ref.clone()),
            Box::new(Expr::with_ty(
                ExprKind::Lit(Lit::Int(0)),
                sp,
                Some(int_ty.clone()),
            )),
        ),
        sp,
        Some(bool_ty.clone()),
    );
    let dec = Expr::with_ty(
        ExprKind::Binary(
            BinOp::Arith(Arith::Sub, Num::Int),
            Box::new(n_ref),
            Box::new(Expr::with_ty(
                ExprKind::Lit(Lit::Int(1)),
                sp,
                Some(int_ty.clone()),
            )),
        ),
        sp,
        Some(int_ty.clone()),
    );
    let call_other = Expr::with_ty(
        ExprKind::App {
            func: Box::new(Expr::new(ExprKind::Local(other.into()), sp)),
            arg: Box::new(dec),
            stage: Stage::Pure,
            arg_first: false,
        },
        sp,
        Some(bool_ty.clone()),
    );
    let body = Expr::with_ty(
        ExprKind::If(
            Box::new(cond),
            Box::new(Expr::with_ty(
                ExprKind::Lit(Lit::Bool(base)),
                sp,
                Some(bool_ty.clone()),
            )),
            Box::new(call_other),
        ),
        sp,
        Some(bool_ty.clone()),
    );
    Stmt::Fun {
        name: name.into(),
        rec: true,
        type_params: Vec::new(),
        dicts: Vec::new(),
        dict_constraints: Vec::new(),
        ty: None,
        value: Expr::new(
            ExprKind::Lambda {
                params: vec![Param {
                    pat: Pat::Bind("n".into()),
                    stage: Stage::Pure,
                    ty: Some(int_ty.clone()),
                    binder_types: Vec::new(),
                }],
                body: Box::new(body),
            },
            sp,
        ),
    }
}

fn compile_single_value_module(sp: Span, ty: TypeRef, body: Expr) -> String {
    let lang_items = [(Lang::Int, "Int"), (Lang::Bool, "Bool")]
        .into_iter()
        .map(|(role, name)| LangItem {
            lang: role.name().into(),
            module: "Prelude".into(),
            namespace: Namespace::Type,
            name: name.into(),
            package: None,
        })
        .collect::<Vec<_>>();
    let lang = Known::of(&lang_items);
    let module = Module {
        builtin: false,
        name: "App".into(),
        items: vec![Item {
            span: sp,
            kind: ItemKind::Value {
                name: "result".into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: Some(ty),
                inline: None,
                optimize: None,
                body,
            },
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
    let out = go_module(
        &Input {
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
        },
        "App",
    );
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    out.files.into_iter().next().expect("App Go file").1
}

#[test]
fn mutually_recursive_pure_local_funs_omit_fiber_and_call_directly() {
    let sp = Span::new(FileId::new(0), 0, 0);
    let mut types = TypeInterner::new();
    let int_ty = types.named("Prelude", "Int", Vec::new());
    let bool_ty = types.named("Prelude", "Bool", Vec::new());
    let res = Expr::with_ty(
        ExprKind::App {
            func: Box::new(Expr::new(ExprKind::Local("even".into()), sp)),
            arg: Box::new(Expr::with_ty(
                ExprKind::Lit(Lit::Int(6)),
                sp,
                Some(int_ty.clone()),
            )),
            stage: Stage::Pure,
            arg_first: false,
        },
        sp,
        Some(bool_ty.clone()),
    );
    let block = Expr::with_ty(
        ExprKind::Block(
            vec![
                parity_stmt(sp, &int_ty, &bool_ty, "even", "odd", true),
                parity_stmt(sp, &int_ty, &bool_ty, "odd", "even", false),
            ],
            Box::new(res),
        ),
        sp,
        Some(bool_ty.clone()),
    );
    let code = compile_single_value_module(sp, bool_ty, block);
    let decl_even = code
        .find("var l_even func(int32) bool")
        .unwrap_or_else(|| panic!("missing fiber-free typed var l_even:\n{code}"));
    let decl_odd = code
        .find("var l_odd func(int32) bool")
        .unwrap_or_else(|| panic!("missing fiber-free typed var l_odd:\n{code}"));
    let assign_even = code
        .find("l_even = func(l_n int32) bool")
        .unwrap_or_else(|| panic!("missing fiber-free l_even assignment:\n{code}"));
    assert!(
        decl_even < assign_even && decl_odd < assign_even,
        "both rec vars must be pre-declared before first body:\n{code}"
    );
    assert!(
        code.contains("l_odd(flickrt.SubInt(") && code.contains("l_even(flickrt.SubInt("),
        "mutual calls must be direct fiber-free typed calls:\n{code}"
    );
    assert!(
        !code.contains("flickrt.Fn") && !code.contains("flickrt.Apply"),
        "pure mutual recursion must not allocate Fn or Apply:\n{code}"
    );
}

#[test]
fn cyclic_top_level_aliases_stay_vars_without_looping() {
    let sp = Span::new(FileId::new(0), 0, 0);
    let global = |name: &str| {
        Expr::new(
            ExprKind::Global {
                module: "App".into(),
                name: name.into(),
                type_args: Vec::new(),
            },
            sp,
        )
    };
    let val_item = |name: &str, body: Expr| Item {
        span: sp,
        kind: ItemKind::Value {
            name: name.into(),
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: None,
            inline: None,
            optimize: None,
            body,
        },
    };
    let module = Module {
        builtin: false,
        name: "App".into(),
        items: vec![
            val_item("a", global("b")),
            val_item("b", global("a")),
            val_item("self_ref", global("self_ref")),
        ],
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
    let lang = Known::of(&[]);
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
    let decls = go_type::type_decls(&own, &[]);
    let reached: HashSet<(usize, usize)> = [(0, 0), (0, 1), (0, 2)].into_iter().collect();
    let shapes = collect_shapes(&input, &own, &decls, &reached);
    for name in ["a", "b", "self_ref"] {
        assert!(
            matches!(
                shapes.get(&("App".into(), name.into())),
                Some(Shape::Var(_))
            ),
            "cyclic alias `{name}` must remain Shape::Var, got {:?}",
            shapes.get(&("App".into(), name.into()))
        );
    }
}
