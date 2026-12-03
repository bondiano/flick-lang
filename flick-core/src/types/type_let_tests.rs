//! The interface of a module that declares type-level functions.

use crate::iface::{self, Decl, Namespace};
use crate::ir::tests::{check_text, lower_text};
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

/// A declared type takes no hidden parameter, so a field that waits on a
/// call over the type's parameters is refused.
#[test]
fn a_field_that_waits_on_a_call_is_refused() {
    let src = format!(
        "module App.Kinds exposing (Holder(..))\n{ELEM_OR_SELF}\
         type Holder t = Holder (ElemOrSelf t)\n"
    );
    let found = diagnostics(&src);
    let [refused] = found.as_slice() else {
        panic!("one refusal: {found:?}")
    };
    assert!(refused.starts_with("FLICK-P012"), "{refused}");
    assert!(refused.contains("`Holder`"), "{refused}");
}
