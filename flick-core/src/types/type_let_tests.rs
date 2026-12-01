//! The interface of a module that declares type-level functions.

use crate::iface::{self, Decl, Namespace};
use crate::ir::tests::check_text;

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
