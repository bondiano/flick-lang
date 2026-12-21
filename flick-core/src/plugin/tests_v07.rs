//! Tests for `flick:plugin@0.7.0` AST arena constructs: rendering, validation,
//! parsing, and full typechecking through a miniature store/service plugin.

use flick_plugin::{Builder, Decl, Expr, Fundep, OpModifier, Operation, Pat, Place, Ty};

use super::super::render::render;
use super::{field, span, text};

fn decl_text(build: impl FnOnce(&mut Builder) -> u32) -> Result<String, String> {
    let mut b = Builder::new(span(0, 0));
    let root = build(&mut b);
    render(&b.finish(root), 100, Place::Declaration, &[]).map(|r| r.text)
}

#[test]
fn renders_effectful_arrows_open_rows_and_captures() {
    let rendered = text(|b| {
        let e = b.expr(Expr::Name("f".into()));
        let a = b.ty(Ty::Name("Int".into()));
        let out = b.ty(Ty::Name("String".into()));
        let svc = b.ty(Ty::Name("Store".into()));
        let tail = b.ty(Ty::Name("r".into()));
        let open_svc = b.open_row(vec![svc], tail);
        let err = b.ty(Ty::Name("NotFound".into()));
        let err_row = b.row(vec![err]);
        let pure_fn = b.arrow(a, out);
        let svc_only = b.effect_arrow(a, Some(svc), None, out);
        let err_only = b.effect_arrow(a, None, Some(err_row), out);
        let both = b.effect_arrow(a, Some(open_svc), Some(err_row), out);
        let tail_only = b.open_row(vec![], tail);
        let tail_fn = b.effect_arrow(a, Some(tail_only), None, out);
        let cap = b.ty(Ty::Name("c".into()));
        let cap_ty = b.captured(both, cap);
        let region = b.ty(Ty::Name("s".into()));
        let cap_row = b.row(vec![region]);
        let cap_braced = b.captured(pure_fn, cap_row);
        let tup = b.ty(Ty::Tuple(vec![
            svc_only, err_only, tail_fn, cap_ty, cap_braced,
        ]));
        b.expr(Expr::Annot { expr: e, ty: tup })
    })
    .expect("renders");
    assert_eq!(
        rendered,
        "(f : ((Int ->{Store} String), (Int ->{; NotFound} String), (Int ->{r} String), ((Int ->{Store | r; NotFound} String)^c), ((Int -> String)^{s})))"
    );
    // Standalone open row renders `{A | r}` and `{r}` without invalid `{| r}`.
    let rows = text(|b| {
        let e = b.expr(Expr::Name("x".into()));
        let a = b.ty(Ty::Name("A".into()));
        let r = b.ty(Ty::Name("r".into()));
        let open = b.open_row(vec![a], r);
        let just_tail = b.open_row(vec![], r);
        let ty = b.ty(Ty::Tuple(vec![open, just_tail]));
        b.expr(Expr::Annot { expr: e, ty })
    })
    .expect("renders rows");
    assert_eq!(rows, "(x : ({A | r}, {r}))");
}

#[test]
fn renders_provide_and_record_spread() {
    let provided = text(|b| {
        let l1 = b.expr(Expr::Name("l1".into()));
        let rec_v = b.expr(Expr::Number(1.0));
        let l2 = b.expr(Expr::Record(vec![field("v", rec_v)]));
        let one = b.expr(Expr::Number(1.0));
        let let_x = b.decl(Decl::Let {
            name: "x".into(),
            params: vec![],
            ty: None,
            body: one,
            rec: false,
        });
        let base = b.expr(Expr::Name("state".into()));
        let x = b.expr(Expr::Name("x".into()));
        let updated = b.record_spread(base, vec![field("count", x)]);
        let body = b.expr(Expr::Block {
            statements: vec![let_x],
            result: updated,
        });
        b.provide(vec![l1, l2], body)
    })
    .expect("renders provide");
    assert_eq!(
        provided,
        "(provide (l1), ({ v = 1 }) { \n  let x = 1\n  { ...state; count = x } })"
    );

    let copy = text(|b| {
        let base = b.expr(Expr::Name("base".into()));
        b.record_spread(base, vec![])
    })
    .expect("renders bare spread");
    assert_eq!(copy, "{ ...base }");

    let empty_layers = text(|b| {
        let body = b.expr(Expr::Unit);
        b.provide(vec![], body)
    });
    assert!(
        empty_layers
            .expect_err("empty layers")
            .contains("without layers")
    );
}

#[test]
fn renders_service_and_effect_declarations() {
    let decls = decl_text(|b| {
        let unit = b.ty(Ty::Name("Unit".into()));
        let int = b.ty(Ty::Name("Int".into()));
        let a = b.ty(Ty::Name("a".into()));
        let get_ty = b.arrow(unit, a);
        let put_ty = b.arrow(a, unit);
        let svc = b.service(
            "Store",
            vec!["a".into()],
            vec![
                Operation {
                    modifier: None,
                    name: "get".into(),
                    ty: get_ty,
                },
                Operation {
                    modifier: Some(OpModifier::Tail),
                    name: "put".into(),
                    ty: put_ty,
                },
            ],
        );
        let marker = b.service("Tag", vec![], vec![]);
        let any_b = b.ty(Ty::Name("b".into()));
        let abort_arrow = b.arrow(int, any_b);
        let abort_ty = b.ty(Ty::Forall {
            vars: vec!["b".into()],
            body: abort_arrow,
        });
        let ctrl_ty = b.arrow(unit, unit);
        let eff = b.effect(
            "Yield",
            vec![],
            vec![
                Operation {
                    modifier: Some(OpModifier::Abort),
                    name: "stop".into(),
                    ty: abort_ty,
                },
                Operation {
                    modifier: Some(OpModifier::Control),
                    name: "pause".into(),
                    ty: ctrl_ty,
                },
            ],
        );
        b.group(vec![svc, marker, eff])
    })
    .expect("renders service/effect declarations");

    assert_eq!(
        decls,
        concat!(
            "service Store a =\n",
            "  get : (Unit -> a)\n",
            "  tail put : (a -> Unit)\n",
            "service Tag\n",
            "effect Yield =\n",
            "  abort stop : (forall b. (Int -> b))\n",
            "  control pause : (Unit -> Unit)",
        )
    );
}

#[test]
fn renders_error_and_class_declarations() {
    let decls = decl_text(|b| {
        let int = b.ty(Ty::Name("Int".into()));
        let a = b.ty(Ty::Name("a".into()));
        let err_bare = b.error_decl("Empty", vec![], vec![], vec![]);
        let err_fields = b.error_decl(
            "NotFound",
            vec!["a".into()],
            vec![int, a],
            vec!["Eq".into(), "Show".into()],
        );
        let eq = b.ty(Ty::Name("Eq".into()));
        let eq_a = b.ty(Ty::Apply {
            function: eq,
            arguments: vec![a],
        });
        let b_ty = b.ty(Ty::Name("b".into()));
        let sig_ty = b.arrow(a, b_ty);
        let sig = b.decl(Decl::Signature {
            name: "convert".into(),
            ty: sig_ty,
        });
        let p = b.pat(Pat::Var("x".into()));
        let x = b.expr(Expr::Name("x".into()));
        let default_impl = b.decl(Decl::Let {
            name: "id_val".into(),
            params: vec![p],
            ty: None,
            body: x,
            rec: false,
        });
        let cls = b.class_decl(
            vec![eq_a],
            "Convert",
            vec!["a".into(), "b".into()],
            vec![Fundep {
                from: vec!["a".into()],
                to: vec!["b".into()],
            }],
            vec![sig, default_impl],
        );
        b.group(vec![err_bare, err_fields, cls])
    })
    .expect("renders error/class declarations");

    assert_eq!(
        decls,
        concat!(
            "type error Empty\n",
            "type error NotFound a = NotFound Int a deriving Eq, Show\n",
            "class (Eq a) => Convert a b | a -> b =\n",
            "  convert : (a -> b)\n",
            "  let id_val x = x",
        )
    );

    let bad_fundep = decl_text(|b| {
        b.class_decl(
            vec![],
            "Bad",
            vec!["a".into()],
            vec![Fundep {
                from: vec!["a".into()],
                to: vec![],
            }],
            vec![],
        )
    });
    assert!(
        bad_fundep
            .expect_err("empty fundep target")
            .contains("without target parameters")
    );
}

#[cfg(feature = "native-project")]
#[path = "tests_v07_e2e.rs"]
mod end_to_end;
