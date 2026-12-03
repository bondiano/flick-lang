//! The interface of a module that declares type-level functions.

use crate::diagnostics::codes;
use crate::iface::{self, Decl, Namespace};
use crate::ir::tests::{check_text, check_text_with};
use crate::types::{builtins, classes, gadt::refine::Refined};

/// A `type let` is published with the kind of its signature, and one left
/// to inference with its open kind closed: an interface holds no open kind.
#[test]
fn a_type_let_is_published_with_a_closed_kind() {
    let (_, interface) = check_text(
        "App.Truths",
        "module App.Truths exposing (Truth(..), Not)\n\
         kind Truth = Yes | No\n\
         type Not : Truth -> Truth\n\
         type let Not x =\n  match x with\n  | Yes -> No\n  | No -> Yes\n\
         type let Twice x = Not (Not x)\n",
    )
    .expect("checks");
    let json = iface::write(&interface).expect("publishable interface");
    let back = iface::read(json.as_bytes(), "App.Truths").expect("valid");
    let not = (back.exports.iter())
        .find(|e| e.entity.namespace == Namespace::Type && e.entity.name == "Not")
        .expect("exported");
    assert_eq!(not.decl, Decl::TypeLet);
    let kind = not.definition.as_ref().map(|d| d.kind.to_string());
    assert_eq!(kind.as_deref(), Some("Truth -> Truth"));
}

#[test]
fn a_checked_type_function_reduces_across_an_interface() {
    let (_, interface) = check_text(
        "App.Transform",
        r"module App.Transform exposing (Wrap, Tagged)
type Wrap : Type -> Type
type let Wrap = fun t -> Option (List t)

type Tagged : Type -> Type -> Type
type let Tagged tag = Row.MapTypes (fun t -> (tag, t))

example : Wrap Int
let example = Some [1]
",
    )
    .expect("wrapped value");
    let json = iface::write(&interface).expect("publishable closure");
    let back = iface::read(json.as_bytes(), "App.Transform").expect("checked interface");
    let mut modules = builtins().to_vec();
    modules.push(back);
    check_text_with(
        "App.Client",
        r#"module App.Client exposing (value, tagged, unpack)
import App.Transform as T

value : T.Wrap String
let value = Some ["hello"]

tagged : T.Tagged String {count : Int}
let tagged = {count = ("units", 2)}

unpack : Row.MapTypes (fun t -> (k, t)) {count : Int} -> k
let unpack data =
  let (key, _) = data.count
  key
"#,
        &modules,
    )
    .expect("client reduces the imported closure and its captured arguments");
}

#[test]
fn a_cyclic_type_function_is_rejected_before_it_can_expand() {
    let errors = check_text("App.Cycle",
        "module App.Cycle exposing (A)\ntype A : Type -> Type\ntype let A t = B t\ntype let B t = A (List t)\n",
    ).expect_err("cyclic type functions");
    assert!(
        errors
            .iter()
            .any(|d| d.message.contains("cyclic definition"))
    );
}

#[test]
fn closing_a_phantom_argument_still_checks_the_row_domain() {
    let source = r#"module App.Phantom exposing (example)

type Phantom a = Phantom

type Unique : Type -> Type
type let Unique = Row.RenameKeys (fun _ -> "x")

type alias Mark r = Phantom (Unique r)

consume : Mark r -> r -> Unit
let consume _ _ = ()

let example = consume Phantom { a = 1; b = "two" }
"#;
    let errors = check_text("App.Phantom", source).expect_err("the substitution collides");
    assert!(
        errors.iter().any(|d| d.code == codes::T096
            && d.message.contains("`a`")
            && d.message.contains("`b`")),
        "{errors:?}"
    );
}

#[test]
fn equality_of_unknown_label_lists_does_not_bind_the_records() {
    use crate::types::{Type, lang::Lang, unify::test_checker::with_checker};
    with_checker(|checker| {
        let a = checker.fresh();
        let b = checker.fresh();
        let labels = |r: Type| Type::app(Type::lang(Lang::RowLabels), r);
        assert!(
            checker
                .unify(&labels(a.clone()), &labels(b.clone()))
                .is_err()
        );
        assert_ne!(checker.zonk(&a), checker.zonk(&b));
        let lhs = labels(Type::Var("r".to_owned()));
        let rhs = labels(Type::Var("s".to_owned()));
        assert!(matches!(checker.refine(&[], &lhs, &rhs), Refined::Unknown));
        let mut subst = Vec::new();
        assert_eq!(
            classes::match_type(&lhs, &rhs, &mut subst),
            classes::Match::Unknown
        );
        assert!(subst.is_empty());
        assert!(checker.unify(&labels(a.clone()), &labels(a)).is_ok());
    });
}

#[test]
fn a_callback_result_cannot_capture_the_argument_of_a_type_function() {
    use crate::types::{
        Kind, Type,
        env::{Form, TypeDef},
        ty::Binder,
        unify::test_checker::with_checker,
    };
    with_checker(|checker| {
        let v = |name: &str| Type::Var(name.to_owned());
        checker.env.define_type(
            "Poly",
            TypeDef::of(
                Kind::arrow(Kind::Type, Kind::Type),
                Form::TypeLet {
                    params: vec!["a".to_owned()],
                    recursive: false,
                    body: Some(Type::Forall {
                        vars: vec![Binder {
                            name: "b".to_owned(),
                            kind: Kind::Type,
                        }],
                        constraints: vec![],
                        body: Box::new(Type::pure_fun(v("a"), v("b"))),
                    }),
                },
            ),
        );
        let reduced = checker
            .checked_index_head(&Type::app(Type::con("Probe", "Poly"), v("b")))
            .expect("type function applies");
        let Type::Forall { vars, body, .. } = reduced else {
            panic!("expected quantifier")
        };
        assert_ne!(vars[0].name, "b");
        assert_eq!(*body, Type::pure_fun(v("b"), v(&vars[0].name)));
    });
}
