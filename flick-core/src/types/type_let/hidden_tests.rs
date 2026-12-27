//! A declared type whose fields, or whose opaque body, wait on a type-level
//! call over its parameters takes the call's answer as a hidden type
//! parameter, which every use passes reduced.

use flick_ir::{ExprKind, ItemKind, Module};

use crate::iface;
use crate::ir::tests::{check_text, check_text_with, lower_text};
use crate::types;

const ELEM_OR_SELF: &str = "type ElemOrSelf : Type -> Type\n\
                            type let ElemOrSelf t =\n  match t with\n  | List a -> a\n  | other -> other\n";

/// The parameters of the type `name` and of each of its constructors.
fn params(module: &Module, name: &str) -> (Vec<String>, Vec<Vec<String>>) {
    let decl = (module.types.iter())
        .find(|d| d.name == name)
        .expect("declared");
    let constructors = (decl.constructors.iter())
        .map(|c| c.type_params.clone())
        .collect();
    (decl.params.clone(), constructors)
}

/// The type parameters of the value `name`.
fn value_params(module: &Module, name: &str) -> Vec<String> {
    (module.items.iter())
        .find_map(|item| match &item.kind {
            ItemKind::Value {
                name: n,
                type_params,
                ..
            } if n == name => Some(type_params.clone()),
            _ => None,
        })
        .expect("lowered")
}

/// The type arguments of every constructor `Holder` the module builds or
/// takes apart.
fn holder_args(module: &Module) -> Vec<Vec<String>> {
    fn walk(e: &flick_ir::Expr, out: &mut Vec<Vec<String>>) {
        if let ExprKind::Con(con) = &e.kind
            && con.name == "Holder"
        {
            out.push(con.type_args.iter().map(ToString::to_string).collect());
        }
        e.each_child(&mut |child| walk(child, out));
    }
    let mut out = Vec::new();
    for item in &module.items {
        item.each_body(&mut |body| walk(body, &mut out));
    }
    out
}

const HOLDER: &str = "type Holder t = Holder (ElemOrSelf t)\n";

#[test]
fn a_field_that_waits_is_a_hidden_parameter_of_its_type() {
    let src = format!(
        "module App.Kinds exposing (held, size, unhold)\n{ELEM_OR_SELF}{HOLDER}\
         held : Holder (List Int)\n\
         let held = Holder 5\n\
         unhold : Holder t -> ElemOrSelf t\n\
         let unhold h =\n  match h with\n  | Holder x -> x\n\
         size : Holder t -> Int\n\
         let size _ = 1\n"
    );
    let module = lower_text("App.Kinds", &src).expect("compiles");
    let hidden = ["t", "App.Kinds.ElemOrSelf t"];
    assert_eq!(
        params(&module, "Holder"),
        (
            hidden.map(String::from).to_vec(),
            vec![hidden.map(String::from).to_vec()]
        )
    );
    assert_eq!(value_params(&module, "unhold"), hidden);
    assert_eq!(
        value_params(&module, "size"),
        hidden,
        "a value over the type passes its answer on"
    );
    assert_eq!(
        holder_args(&module),
        [vec!["Prelude.List Prelude.Int", "Prelude.Int"]],
        "building `Holder (List Int)` passes the answer"
    );
}

#[test]
fn a_type_holding_another_and_an_opaque_body_wait_too() {
    let src = format!(
        "module App.Kinds exposing (Pair, Wrapped)\n{ELEM_OR_SELF}{HOLDER}\
         type Pair t = Pair (Holder t) t\n\
         opaque type alias Wrapped t = ElemOrSelf t\n"
    );
    let module = lower_text("App.Kinds", &src).expect("compiles");
    let hidden = vec!["t".to_owned(), "App.Kinds.ElemOrSelf t".to_owned()];
    assert_eq!(
        params(&module, "Pair"),
        (hidden.clone(), vec![hidden.clone()])
    );
    let wrapped = (module.types.iter())
        .find(|d| d.name == "Wrapped")
        .expect("declared");
    assert_eq!(wrapped.params, hidden);
    assert_eq!(
        wrapped.alias.as_ref().map(ToString::to_string).as_deref(),
        Some("App.Kinds.ElemOrSelf t")
    );
}

#[test]
fn an_importer_passes_the_answer_of_an_abstract_type() {
    let provider = format!(
        "module App.Kinds exposing (Holder, hold)\n{ELEM_OR_SELF}{HOLDER}\
         hold : ElemOrSelf t -> Holder t\n\
         let hold x = Holder x\n"
    );
    let (_, interface) = check_text("App.Kinds", &provider).expect("compiles");
    let json = iface::write(&interface).expect("publishable interface");
    assert!(json.contains("\"waits\""), "{json}");
    let interface = iface::read(json.as_bytes(), "App.Kinds").expect("valid");
    let mut modules = types::builtins().to_vec();
    modules.push(interface);
    let (client, _) = check_text_with(
        "App.Main",
        "module App.Main exposing (kept)\n\
         import App.Kinds exposing (Holder, hold)\n\
         kept : Holder (List Int)\n\
         let kept = hold 5\n",
        &modules,
    )
    .expect("compiles");
    let kept = (client.items.iter())
        .find_map(|item| match &item.kind {
            ItemKind::Value { name, ty, .. } if name == "kept" => {
                ty.as_ref().map(ToString::to_string)
            }
            _ => None,
        })
        .expect("lowered");
    assert_eq!(
        kept,
        "App.Kinds.Holder (Prelude.List Prelude.Int) Prelude.Int"
    );
}

#[test]
fn a_call_over_a_gadt_index_stays_refused() {
    let src = format!(
        "module App.Kinds exposing (G(..))\n{ELEM_OR_SELF}\
         type G t =\n  | G (ElemOrSelf a) : G (List a)\n"
    );
    let found = match check_text("App.Kinds", &src) {
        Ok(_) => Vec::new(),
        Err(found) => found
            .iter()
            .map(|d| format!("{} {}", d.code, d.message))
            .collect(),
    };
    let [refused] = found.as_slice() else {
        panic!("one refusal: {found:?}")
    };
    assert!(refused.starts_with("FLICK-P012"), "{refused}");
    assert!(refused.contains("`G`"), "{refused}");
}

/// `s - 1` stands where `Q` takes a number, which no layout depends on: the
/// value has no parameter for it, so a module that calls it passes none.
#[test]
fn a_computed_index_is_no_hidden_parameter() {
    let (module, _) = check_text(
        "App.Units",
        "module App.Units exposing (Q, Named, less, renamed, either)\n\
         import Symbol\n\
         kind Truth = Yes | No\n\
         unboxed type Q (s : Int) = Q Float\n\
         unboxed type Named (name : Symbol) = Named Float\n\
         less : Q s -> Q (s - 1)\n\
         let less (Q n) = Q n\n\
         renamed : Named a -> Named (Symbol.Append a \"!\")\n\
         let renamed (Named n) = Named n\n\
         either : Q s -> Q (if s > 0 then s else 0)\n\
         let either (Q n) = Q n\n",
    )
    .expect("compiles");
    for name in ["less", "renamed", "either"] {
        assert_eq!(value_params(&module, name), Vec::<String>::new(), "{name}");
    }
}
