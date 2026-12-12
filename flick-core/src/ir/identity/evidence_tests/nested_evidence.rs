//! Tests verifying that changing nested evidence updates parent `EvidenceHash` and `InstanceHash`.

use std::collections::BTreeMap;
use std::slice;

use flick_ir::{Dict, Expr, InstanceInfo, ItemKind, Module};

use crate::iface::{Decl, Namespace};
use crate::ir::tests::check_text;
use crate::types::Type;

use super::explicit_dicts::find_value_item;
use super::{assert_evidence_round_trip, assert_instance_round_trip, def_id, std_provenance};
use crate::ir::identity::{
    DynamicDictRef, EvidenceRef, EvidenceScope, ExplicitDictionaryInput, InstanceItemInput,
    canonical_dict_evidence, canonical_explicit_dictionary, canonical_instance_item,
};

const NESTED_SOURCE_V1: &str = "\
module NestedEv exposing (..)

type Wrap a = Wrap a

class Same a =
  same : a -> a -> Bool

class Same a => Keyed a =
  key_id : a -> Int

instance Same Int =
  let same x y = x == y

instance Same a => Same (Wrap a) =
  let same l r =
    match (l, r) with
    | (Wrap a, Wrap b) -> same a b

same_int_v1 : Same.Dict Int
let same_int_v1 = Same.dictionary { same = (==) }

same_int_v2 : Same.Dict Int
let same_int_v2 = Same.dictionary { same = fun _ _ -> true }

keyed_v1 : Keyed.Dict Int
let keyed_v1 = Keyed.dictionary { Same = same_int_v1; key_id = (+ 1) }
";

fn find_instance_item<'a>(
    module: &'a Module,
    wanted: &str,
) -> (&'a InstanceInfo, &'a [(String, Expr)]) {
    module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Instance { info, methods } if info.name == wanted => {
                Some((info.as_ref(), methods.as_slice()))
            }
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing instance `{wanted}`"))
}

#[test]
fn changing_nested_evidence_updates_parent_evidence_and_instance_hashes() {
    let (module_v1, iface_v1) = check_text("NestedEv", NESTED_SOURCE_V1).expect("checked v1");
    let source_v2 = NESTED_SOURCE_V1.replace("let same x y = x == y", "let same _ _ = true");
    let (module_v2, _) = check_text("NestedEv", &source_v2).expect("checked v2");

    let provenance = std_provenance(&[("NestedEv", "workspace:nested")]);
    let scope = EvidenceScope::new();
    let int_ty = Type::con("Prelude", "Int");
    let wrap_int = Type::app(Type::con("NestedEv", "Wrap"), int_ty.clone());

    let parent_ev_default = canonical_dict_evidence(
        &Dict::Instance {
            module: "NestedEv".into(),
            name: "Same (Wrap a)".into(),
            args: vec![Dict::Instance {
                module: "NestedEv".into(),
                name: "Same Int".into(),
                args: vec![],
            }],
        },
        &scope,
        &provenance,
    )
    .expect("parent_ev_default");
    let parent_ev_custom = canonical_dict_evidence(
        &Dict::Instance {
            module: "NestedEv".into(),
            name: "Same (Wrap a)".into(),
            args: vec![Dict::Value {
                module: "NestedEv".into(),
                name: "same_int_v2".into(),
            }],
        },
        &scope,
        &provenance,
    )
    .expect("parent_ev_custom");
    assert_evidence_round_trip(&parent_ev_default);
    assert_ne!(parent_ev_default.hash(), parent_ev_custom.hash());

    let (int_info_v1, int_methods_v1) = find_instance_item(&module_v1, "Same Int");
    let (int_info_v2, int_methods_v2) = find_instance_item(&module_v2, "Same Int");
    let (wrap_info_v1, wrap_methods_v1) = find_instance_item(&module_v1, "Same (Wrap a)");
    let wrap_vars_v1: Vec<String> = iface_v1
        .instances
        .iter()
        .find(|i| i.name == "Same (Wrap a)")
        .expect("iface wrap instance")
        .vars
        .iter()
        .map(|b| b.name.clone())
        .collect();
    let empty_supers = BTreeMap::new();

    let inner = |info: &InstanceInfo, methods: &[(String, Expr)]| {
        canonical_instance_item(
            &InstanceItemInput {
                info,
                methods,
                type_params: &[],
                head_type_args: slice::from_ref(&int_ty),
                applied_args: vec![],
                resolved_supers: &empty_supers,
            },
            &provenance,
        )
        .expect("inner instance")
    };
    let inner_v1 = inner(int_info_v1, int_methods_v1);
    let inner_v2 = inner(int_info_v2, int_methods_v2);
    assert_instance_round_trip(&inner_v1);
    assert_ne!(inner_v1.hash(), inner_v2.hash());

    let parent_with = |arg: EvidenceRef| {
        canonical_instance_item(
            &InstanceItemInput {
                info: wrap_info_v1,
                methods: wrap_methods_v1,
                type_params: &wrap_vars_v1,
                head_type_args: slice::from_ref(&wrap_int),
                applied_args: vec![arg],
                resolved_supers: &empty_supers,
            },
            &provenance,
        )
        .expect("parent instance")
    };
    let parent_v1 = parent_with(EvidenceRef::Implementation(inner_v1.hash()));
    let parent_v2 = parent_with(EvidenceRef::Implementation(inner_v2.hash()));
    let parent_dyn = parent_with(EvidenceRef::Dynamic(DynamicDictRef::Given(0)));
    assert_instance_round_trip(&parent_v1);
    assert_instance_round_trip(&parent_dyn);
    assert_ne!(parent_v1.hash(), parent_v2.hash());
    assert_ne!(parent_v1.hash(), parent_dyn.hash());
    assert!(!parent_v1.has_dynamic_dependencies());
    assert!(parent_dyn.has_dynamic_dependencies());

    let mut shifted_info = int_info_v1.clone();
    shifted_info.span = (999, 1234);
    assert_eq!(
        inner_v1.bytes(),
        inner(&shifted_info, int_methods_v1).bytes()
    );
}

#[test]
fn explicit_dictionary_superclass_change_updates_parent_instance_hash() {
    let (module_v1, _) = check_text("NestedEv", NESTED_SOURCE_V1).expect("checked v1");
    let provenance = std_provenance(&[("NestedEv", "workspace:nested")]);
    let int_ty = Type::con("Prelude", "Int");
    let empty_supers = BTreeMap::new();

    let same_class = def_id(
        "workspace:nested",
        "NestedEv",
        Namespace::Type,
        "Same",
        Decl::Class,
    );
    let keyed_class = def_id(
        "workspace:nested",
        "NestedEv",
        Namespace::Type,
        "Keyed",
        Decl::Class,
    );
    let keyed_def = def_id(
        "workspace:nested",
        "NestedEv",
        Namespace::Value,
        "keyed_v1",
        Decl::Let,
    );
    let (tp_s1, d_s1, body_s1) = find_value_item(&module_v1, "same_int_v1");
    let (tp_s2, d_s2, body_s2) = find_value_item(&module_v1, "same_int_v2");
    let (tp_k, d_k, body_k) = find_value_item(&module_v1, "keyed_v1");

    let super_fp = |tp: &[String], d: &[String], body: &Expr| {
        canonical_explicit_dictionary(
            &ExplicitDictionaryInput {
                def_id: None,
                class: Some(same_class.clone()),
                type_args: slice::from_ref(&int_ty),
                type_params: tp,
                dicts: d,
                body,
                resolved_supers: &empty_supers,
            },
            &provenance,
        )
        .expect("super dict")
    };
    let super_v1 = super_fp(tp_s1, d_s1, body_s1);
    let super_v2 = super_fp(tp_s2, d_s2, body_s2);

    let keyed_with = |sup: &super::InstanceHash| {
        let supers = BTreeMap::from([("Same".to_owned(), EvidenceRef::Implementation(*sup))]);
        canonical_explicit_dictionary(
            &ExplicitDictionaryInput {
                def_id: Some(keyed_def.clone()),
                class: Some(keyed_class.clone()),
                type_args: slice::from_ref(&int_ty),
                type_params: tp_k,
                dicts: d_k,
                body: body_k,
                resolved_supers: &supers,
            },
            &provenance,
        )
        .expect("keyed dict")
    };

    let keyed_1 = keyed_with(&super_v1.hash());
    let keyed_2 = keyed_with(&super_v2.hash());
    assert_instance_round_trip(&keyed_1);
    assert_ne!(keyed_1.hash(), keyed_2.hash());
    assert_eq!(
        keyed_1.super_evidence("Same"),
        Some(&EvidenceRef::Implementation(super_v1.hash()))
    );
    assert_eq!(
        keyed_2.super_evidence("Same"),
        Some(&EvidenceRef::Implementation(super_v2.hash()))
    );
}
