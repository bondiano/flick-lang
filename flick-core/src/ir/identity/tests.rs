use std::collections::BTreeMap;

use super::canonical_body;
use crate::ir::tests::lower_text;

#[test]
fn shadowed_and_pattern_binders_hash_by_position() {
    fn bodies(source: &str) -> Vec<super::CanonicalBody> {
        let module = lower_text("Scope", source).expect("checked definitions");
        let origins = BTreeMap::from([
            ("Prelude".to_owned(), "std".to_owned()),
            ("Scope".to_owned(), "workspace:scope".to_owned()),
        ]);
        module
            .items
            .iter()
            .filter_map(|item| canonical_body(item, &origins))
            .collect()
    }
    let source = "module Scope exposing (first, second)\n\
        first : Int -> (Int, Int) -> Int\n\
        let first x = fun (x, y) -> x\n\
        second : Int -> (Int, Int) -> Int\n\
        let second outer = fun (inner, spare) -> inner\n";
    let same = bodies(source);
    assert_eq!(same.len(), 2);
    assert_eq!(same[0].bytes(), same[1].bytes());
    assert_eq!(same[0].hash(), same[1].hash());
    let captured = bodies(&source.replace(" -> inner", " -> outer"));
    assert_ne!(same[0].hash(), captured[1].hash());
}

fn identities(
    source: &str,
) -> (
    BTreeMap<String, super::BodyHash>,
    BTreeMap<String, super::CodeRef>,
) {
    use flick_ir::ItemKind;
    let module = lower_text("Calls", source).expect("checked program");
    let origins = BTreeMap::from([
        ("Prelude".to_owned(), "std".to_owned()),
        ("Calls".to_owned(), "workspace:calls".to_owned()),
    ]);
    let local = module
        .items
        .iter()
        .filter_map(|item| {
            let ItemKind::Value { name, .. } = &item.kind else {
                return None;
            };
            Some((name.clone(), canonical_body(item, &origins)?.hash()))
        })
        .collect();
    let closed = super::closed_code(&[module], &origins)
        .into_iter()
        .map(|(id, r)| (id.name, r))
        .collect();
    (local, closed)
}

#[test]
fn callee_edit_changes_transitive_code_but_keeps_local_caller_body() {
    let source = "module Calls exposing (outer, other, middle)\n\
        leaf : Int -> Int\nlet leaf _ = 1\n\
        middle : Int -> Int\nlet middle n = leaf n\n\
        outer : Int -> Int\nlet outer n = middle n\n\
        other : Int -> Int\nlet other n = n\n";
    let (a, closed_a) = identities(source);
    let (b, closed_b) = identities(&source.replace(" = 1", " = 2"));
    assert_ne!(a["leaf"], b["leaf"]);
    for name in ["middle", "outer", "other"] {
        assert_eq!(a[name], b[name], "{name}");
    }
    for name in ["leaf", "middle", "outer"] {
        assert_ne!(closed_a[name], closed_b[name], "{name}");
    }
    assert_eq!(closed_a["other"], closed_b["other"]);
}

#[test]
fn reordering_mutual_recursion_preserves_group_bytes_and_member_slots() {
    const EVEN: &str = "  even : Bool -> Bool\n  let even b = if b then true else odd true\n";
    const ODD: &str = "  odd : Bool -> Bool\n  let odd b = if b then false else even true\n";
    let source =
        |a: &str, b: &str| format!("module Calls exposing (even, odd)\nrec {{\n{a}{b}}}\n");
    let run = |source: &str| {
        let module = lower_text("Calls", source).expect("recursive group");
        let origins = BTreeMap::from([
            ("Prelude".into(), "std".into()),
            ("Calls".into(), "workspace:calls".into()),
        ]);
        let mut groups = vec![];
        let refs = super::visit_code_groups(&[module], &origins, |hash, bytes| {
            groups.push((hash, bytes.to_vec()));
        });
        let names = refs
            .into_iter()
            .map(|(id, r)| (id.name, r))
            .collect::<BTreeMap<_, _>>();
        (groups, names)
    };
    let original = run(&source(EVEN, ODD));
    assert_eq!(original, run(&source(ODD, EVEN)));
    let (groups, refs) = original;
    assert_eq!(groups.len(), 1);
    assert_eq!((refs["even"].member, refs["odd"].member), (0, 1));
    assert_eq!(refs["even"].group, groups[0].0);
    assert_eq!(refs["odd"].group, groups[0].0);
    let revised = source(EVEN, &ODD.replace("then false", "then true"));
    let (new_groups, new_refs) = run(&revised);
    assert_ne!(groups[0], new_groups[0]);
    assert_eq!(new_refs["even"].group, new_groups[0].0);
    assert_eq!(new_refs["odd"].group, new_groups[0].0);
    let (local, _) = identities(&source(EVEN, ODD));
    let (new_local, _) = identities(&revised);
    assert_eq!(local["even"], new_local["even"]);
    assert_ne!(local["odd"], new_local["odd"]);
}

#[test]
fn effect_rows_change_the_interface_and_preserve_executable_body_identity() {
    use crate::iface::fingerprint;
    use crate::ir::tests::check_text;
    use flick_ir::ItemKind;
    let origins = BTreeMap::from([
        ("Prelude".into(), "std".into()),
        ("Rows".into(), "workspace:rows".into()),
    ]);
    let project = |error| {
        let source = format!(
            "module Rows exposing (Miss, Gone, read)\n\
            type error Miss = Miss\n\
            type error Gone = Gone\n\
            read : Int ->{{; {error}}} Int\nlet read x = x\n"
        );
        let (module, iface) = check_text("Rows", &source).expect("valid effect signature");
        let item = module
            .items
            .iter()
            .find(|i| matches!(&i.kind, ItemKind::Value { name, .. } if name == "read"))
            .expect("exported read");
        let local = canonical_body(item, &origins).expect("canonical read function");
        (
            fingerprint(&iface).expect("valid exported interface"),
            local,
        )
    };
    let (a, before) = project("Miss");
    let (b, after) = project("Gone");
    assert_ne!(a, b);
    assert_eq!(before.bytes(), after.bytes());
    assert_eq!(before.hash(), after.hash());
}
