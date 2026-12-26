//! The interface of a module that declares type-level functions.

use crate::diagnostics::codes;
use crate::iface::{self, Decl, Namespace};
use crate::ir::tests::{check_text, check_text_with, lower_text};
use crate::types::Ownership;
use crate::types::kinds::Kind;
use crate::types::{builtins, classes, gadt::refine::Refined, lang};
use flick_ir::{Expr, ExprKind, ItemKind};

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
fn indexed_fields_and_polymorphic_key_lists_reduce_through_row_functions() {
    check_text(
        "App.Shape",
        r#"module App.Shape exposing (labels, mapped)

kind Index k = Indexed k
type Mark (ix : Index Type) = Mark
type Keys (xs : List Symbol) = Keys
type IdList : forall k. List k -> List k
type let IdList xs = xs
type First : List Symbol -> Symbol
type let First xs =
  match xs with
  | Row.Nil -> ""
  | Row.Cons key _ -> key
type Decorate : Type -> Type
type let Decorate t = Mark (Indexed t)

labels : Keys (IdList (Row.Labels { id : Int })) -> Keys ["id"]
let labels x = x

mapped : Row.MapTypes Decorate { weight : Int } -> Mark (Indexed Int)
let mapped x = x.weight
"#,
    )
    .expect("row operations compose with polymorphic lists and indexed fields");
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
    use crate::types::{
        Type,
        lang::Lang,
        ty::{Builtin, Fun, Index},
        unify::test_checker::with_checker,
    };
    with_checker(|checker| {
        let a = checker.fresh();
        let b = checker.fresh();
        let labels = |r: Type| {
            Type::Index(Box::new(Index::Apply {
                fun: Fun::Builtin(Builtin::Row(Lang::RowLabels)),
                args: vec![r],
            }))
        };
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
        ty::{Binder, Body, Fun, Index, Pat, Term},
        unify::test_checker::with_checker,
    };
    use std::sync::Arc;
    with_checker(|checker| {
        let v = |name: &str| Type::Var(name.to_owned());
        // `type let Poly a = forall b. a -> b`
        let template = Type::Forall {
            vars: vec![Binder {
                name: "b".to_owned(),
                kind: Kind::Type,
                ownership: Ownership::Unrestricted,
            }],
            constraints: vec![],
            body: Box::new(Type::pure_fun(v("a"), v("b"))),
        };
        checker.env.define_type(
            "Poly",
            TypeDef::of(
                Kind::arrow(Kind::Type, Kind::Type),
                Form::TypeLet {
                    params: vec!["a".to_owned()],
                    recursive: false,
                    body: Some(Arc::new(Body {
                        params: vec![Pat::Var],
                        term: Term::Ty(template, vec![("a".to_owned(), 0)]),
                        at: None,
                        #[cfg(not(target_arch = "wasm32"))]
                        branches: Vec::new(),
                        calls: Vec::new(),
                    })),
                },
            ),
        );
        let call = Type::Index(Box::new(Index::Apply {
            fun: Fun::Let {
                module: "Probe".to_owned(),
                name: "Poly".to_owned(),
            },
            args: vec![v("b")],
        }));
        let reduced = checker
            .checked_index_head(&call)
            .expect("type function applies");
        let Type::Forall { vars, body, .. } = reduced else {
            panic!("expected quantifier")
        };
        assert_ne!(vars[0].name, "b");
        assert_eq!(*body, Type::pure_fun(v("b"), v(&vars[0].name)));
    });
}

/// The codes and messages a module gets, in order.
fn diagnostics(text: &str) -> Vec<String> {
    match check_text("App.Kinds", text) {
        Ok(_) => Vec::new(),
        Err(found) => found
            .iter()
            .map(|d| format!("{} {}", d.code, d.message))
            .collect(),
    }
}

/// The kind an interface gives a type-level name.
fn published_kind(text: &str, name: &str) -> String {
    let (_, interface) = check_text("App.Kinds", text).expect("checks");
    let export = (interface.exports.iter())
        .find(|e| e.entity.namespace == Namespace::Type && e.entity.name == name)
        .expect("exported");
    export
        .definition
        .as_ref()
        .expect("defined")
        .kind
        .to_string()
}

/// One `Down 60000` fits the budget and two do not, so `Twice 60000` fits only
/// by sharing: where it is written, and where it is known once `n` is inferred
/// and decided at the end of the module.
#[test]
fn a_goal_decided_late_costs_what_it_costs_where_it_is_written() {
    let source = r"module App.Shared exposing (..)

type Tag (n : Nat) = Tag

type Down : Nat -> Nat
type let rec Down n =
  match n with
  | 0 -> 0
  | Succ m -> Down m

type Twice : Nat -> Nat
type let Twice n = Down n + Down n

written : Tag (Twice 60000) -> Tag 0
let written t = t

twice : forall (n : Nat). Tag n -> Tag (Twice n)
let twice _ = Tag

big : Tag 60000
let big = Tag

inferred : Unit -> Tag 0
let inferred _ = twice big
";
    assert_eq!(diagnostics(source), Vec::<String>::new());
}

#[test]
fn a_kind_with_parameters_gives_each_member_a_kind_for_every_parameter() {
    let src = "module App.Kinds exposing (Tree(..), Rose(..))\n\
               kind Tree k = Leaf k | Fork (Tree k) (Tree k)\n\
               kind Rose k = Node k (List (Rose k))\n";
    assert_eq!(published_kind(src, "Leaf"), "k -> Tree k");
    assert_eq!(published_kind(src, "Fork"), "Tree k -> Tree k -> Tree k");
    assert_eq!(published_kind(src, "Node"), "k -> List (Rose k) -> Rose k");
}

#[test]
fn a_recursive_kind_occurs_only_in_strictly_positive_positions() {
    let found = diagnostics(
        "module App.Kinds exposing (Bad)\nkind Truth = Yes | No\nkind Bad = Roll (Bad -> Truth)\n",
    );
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(
        found[0].starts_with("FLICK-T098 `Bad` occurs left of an arrow"),
        "{found:?}"
    );
    let found = diagnostics(
        "module App.Kinds exposing (Bad)\nkind Truth = Yes | No\n\
         kind Contra k = Contra (k -> Truth)\nkind Bad = Roll (Contra Bad)\n",
    );
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(
        found[0].contains(
            "`Bad` is an argument of `Contra`, whose parameter `k` is not strictly positive"
        ),
        "{found:?}"
    );
    let found = diagnostics(
        "module App.Kinds exposing (A)\nkind Truth = Yes | No\n\
         kind A = MkA (B -> Truth)\nkind B = MkB A\n",
    );
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(
        found[0].contains("`B`, recursive with `A`, occurs left of an arrow"),
        "{found:?}"
    );
    // a kind that is not recursive may take functions
    assert!(diagnostics("module App.Kinds exposing (Pred)\nkind Truth = Yes | No\nkind Pred k = Pred (k -> Truth)\n").is_empty());
}

const ELEM_OR_SELF: &str = "type ElemOrSelf : Type -> Type\n\
                            type let ElemOrSelf t =\n  match t with\n  | List a -> a\n  | other -> other\n";

/// The type arguments every use of `pick` in `e` passes.
fn uses(e: &Expr, out: &mut Vec<String>) {
    if let ExprKind::Global {
        name, type_args, ..
    } = &e.kind
        && name == "pick"
    {
        out.extend(type_args.iter().map(ToString::to_string));
    }
    e.each_child(&mut |child| uses(child, out));
}

/// A function whose own type waits on a type-level call takes the call's
/// answer as a hidden type parameter, which each use passes reduced.
#[test]
fn a_call_that_waits_is_a_hidden_type_parameter_of_its_function() {
    let src = format!(
        "module App.Kinds exposing (picked)\n{ELEM_OR_SELF}\
         pick : ElemOrSelf t -> t -> ElemOrSelf t\n\
         let pick x _ = x\n\
         picked : Int\n\
         let picked = pick 5 [1, 2]\n"
    );
    let module = lower_text("App.Kinds", &src).expect("compiles");
    let pick = module.items.iter().find_map(|item| match &item.kind {
        ItemKind::Value {
            name, type_params, ..
        } if name == "pick" => Some(type_params.clone()),
        _ => None,
    });
    assert_eq!(
        pick.expect("lowered"),
        ["t", "App.Kinds.ElemOrSelf t"],
        "the call is a parameter after the written ones"
    );
    let mut passed = Vec::new();
    for item in &module.items {
        item.each_body(&mut |body| uses(body, &mut passed));
    }
    assert_eq!(
        passed,
        ["Prelude.List Prelude.Int", "Prelude.Int"],
        "the use passes the answer"
    );
}

/// Each type-level primitive of the core library is declared with a kind
/// of as many arrows as the evaluator gives it arguments: its lang item is
/// its identity, its declaration its kind.
#[test]
fn each_primitive_is_declared_with_its_arity() {
    fn arrows(kind: &Kind) -> usize {
        match kind {
            Kind::Arrow(_, result) | Kind::Fun(_, result) => 1 + arrows(result),
            _ => 0,
        }
    }
    for (op, arity) in lang::PRIMITIVES {
        let item = lang::table().find(op).expect("declared");
        let interface = (builtins::builtins().iter())
            .find(|i| i.module == item.module)
            .expect("a core module");
        let export = (interface.exports.iter())
            .find(|e| e.entity.namespace == Namespace::Type && e.entity.name == item.name)
            .expect("exported");
        let kind = &export.definition.as_ref().expect("defined").kind;
        assert_eq!(arrows(kind), arity, "{} : {kind}", item.label);
    }
}

/// An exposed `type let` names only what its module exposes, in its kind
/// and in what it reduces to, and reduces outside its module as inside; a
/// private helper it calls travels with it.
#[test]
fn an_exposed_type_let_needs_nothing_its_module_hides() {
    let refused = |src: &str, why: &str| {
        let found = diagnostics(src);
        let [t105] = found.as_slice() else {
            panic!("one refusal: {found:?}")
        };
        assert!(
            t105.starts_with("FLICK-T105") && t105.contains(why),
            "{t105}"
        );
    };
    refused(
        "module App.Kinds exposing (Keep)\nkind Hidden = Marker\n\
         type Keep : Hidden\ntype let Keep = Marker\n",
        "the private `Hidden`",
    );
    refused(
        "module App.Kinds exposing (Expose)\ntype Secret = Secret Int\n\
         type Expose : Type\ntype let Expose = Secret\n",
        "the private `Secret`",
    );
    refused(
        "module App.Kinds exposing (Truth(..), Secret, Flag)\nkind Truth = Yes | No\n\
         opaque type alias Secret = List Int\n\
         type IsList : Type -> Truth\n\
         type let IsList t =\n  match t with\n  | List _ -> Yes\n  | _ -> No\n\
         type Flag : Truth\ntype let Flag = IsList Secret\n",
        "sees through an opaque alias",
    );
    let helper = "module App.Kinds exposing (Truth(..), Flag)\nkind Truth = Yes | No\n\
                  type Helper : Truth -> Truth\ntype let Helper t = if t then No else Yes\n\
                  type Flag : Truth\ntype let Flag = Helper Yes\n";
    assert_eq!(diagnostics(helper), Vec::<String>::new());
}
