//! Member edit propagation, external callee edits, self-recursion, local `Stmt::Fun rec`,
//! external pin resolution, and fail-closed withholding tests.

use std::collections::BTreeMap;

use flick_ir::{Dict, Expr, ExprKind, FileId, Item, ItemKind, Lit, Span};

use super::{
    assert_all_groups_round_trip, close_single_module, synthetic_body_digest, synthetic_code_hash,
};
use crate::ir::identity::{
    CborValue, CodeGraphNode, CodeMemberId, CodeRef, CodeTarget, DecodeLimits,
    close_modules_with_external, condense_code_graph, decode_canonical, provenance_from_origins,
};
use crate::ir::tests::lower_text;

#[test]
fn member_edit_updates_entire_mutual_group_and_callers_while_keeping_untouched_body_hashes() {
    let base_src = "\
module Mutual exposing (entry, aside, even, odd)

rec {
  even : Int -> Bool
  let even n = if n == 0 then true else odd (n - 1)

  odd : Int -> Bool
  let odd n = if n == 0 then false else even (n - 1)
}

entry : Int -> Bool
let entry n = even (n + 1)

aside : Int -> Int
let aside n = n * 3
";
    let edited_src = base_src.replace("then false else even", "then true else even");

    let before = close_single_module("Mutual", "workspace:mutual", base_src);
    let after = close_single_module("Mutual", "workspace:mutual", &edited_src);
    assert_all_groups_round_trip(&before);
    assert_all_groups_round_trip(&after);

    let even = CodeMemberId::value("workspace:mutual", "Mutual", "even");
    let odd = CodeMemberId::value("workspace:mutual", "Mutual", "odd");
    let entry = CodeMemberId::value("workspace:mutual", "Mutual", "entry");
    let aside = CodeMemberId::value("workspace:mutual", "Mutual", "aside");

    // Local BodyHash: only `odd` changed; `even`, `entry`, and `aside` retain identical BodyHash.
    assert_ne!(before.body_hash(&odd), after.body_hash(&odd));
    assert_eq!(before.body_hash(&even), after.body_hash(&even));
    assert_eq!(before.body_hash(&entry), after.body_hash(&entry));
    assert_eq!(before.body_hash(&aside), after.body_hash(&aside));

    // Closed CodeRef: every member of `{even, odd}` and its caller `entry` point to new groups.
    let even_before = before.get(&even).expect("even before");
    let odd_before = before.get(&odd).expect("odd before");
    let even_after = after.get(&even).expect("even after");
    let odd_after = after.get(&odd).expect("odd after");
    assert_eq!(even_before.group, odd_before.group);
    assert_eq!(even_after.group, odd_after.group);
    assert_ne!(even_before.group, even_after.group);
    assert_eq!((even_before.member, odd_before.member), (0, 1));
    assert_eq!((even_after.member, odd_after.member), (0, 1));

    let entry_before = before.get(&entry).expect("entry before");
    let entry_after = after.get(&entry).expect("entry after");
    assert_ne!(entry_before.group, entry_after.group);
    assert_eq!(
        after
            .group(entry_after.group)
            .expect("entry group")
            .members()[0]
            .targets,
        vec![CodeTarget::External(even_after)]
    );

    // Unrelated sibling `aside` keeps the exact same closed CodeRef.
    assert_eq!(before.get(&aside), after.get(&aside));
}

#[test]
fn external_callee_edit_preserves_caller_body_hash_and_updates_caller_code_hash() {
    let base_src = "\
module ExtCall exposing (leaf, mid, top, other)

leaf : Int -> Int
let leaf x = x + 1

mid : Int -> Int
let mid x = leaf (x * 2)

top : Int -> Int
let top x = mid (x + 3)

other : Int -> Int
let other x = x - 1
";
    let edited_src = base_src.replace("let leaf x = x + 1", "let leaf x = x + 2");
    let before = close_single_module("ExtCall", "workspace:ext", base_src);
    let after = close_single_module("ExtCall", "workspace:ext", &edited_src);
    assert_all_groups_round_trip(&before);
    assert_all_groups_round_trip(&after);

    let leaf = CodeMemberId::value("workspace:ext", "ExtCall", "leaf");
    let mid = CodeMemberId::value("workspace:ext", "ExtCall", "mid");
    let top = CodeMemberId::value("workspace:ext", "ExtCall", "top");
    let other = CodeMemberId::value("workspace:ext", "ExtCall", "other");

    assert_ne!(before.body_hash(&leaf), after.body_hash(&leaf));
    assert_eq!(before.body_hash(&mid), after.body_hash(&mid));
    assert_eq!(before.body_hash(&top), after.body_hash(&top));
    assert_eq!(before.body_hash(&other), after.body_hash(&other));

    assert_ne!(before.get(&leaf), after.get(&leaf));
    assert_ne!(before.get(&mid), after.get(&mid));
    assert_ne!(before.get(&top), after.get(&top));
    assert_eq!(before.get(&other), after.get(&other));
}

#[test]
fn self_recursive_function_produces_single_member_scc_with_internal_slot_zero() {
    let src = "\
module SelfRec exposing (fact, caller)

fact : Int -> Int
let rec fact n = if n <= 1 then 1 else n * fact (n - 1)

caller : Int -> Int
let caller n = fact (n + 1)
";
    let closed = close_single_module("SelfRec", "workspace:selfrec", src);
    assert_all_groups_round_trip(&closed);

    let fact_id = CodeMemberId::value("workspace:selfrec", "SelfRec", "fact");
    let caller_id = CodeMemberId::value("workspace:selfrec", "SelfRec", "caller");
    let fact_ref = closed.get(&fact_id).expect("closed fact");
    assert_eq!(fact_ref.member, 0);

    let fact_group = closed.group(fact_ref.group).expect("fact group");
    assert_eq!(fact_group.members().len(), 1);
    assert_eq!(fact_group.members()[0].id, fact_id);
    assert_eq!(
        fact_group.members()[0].targets,
        vec![CodeTarget::Internal { member: 0 }]
    );

    // Verify exact raw wire shape `["flick:code-group:v1", 1, [[id, body_32b, [[0, 0]]]]]`.
    let decoded = decode_canonical(fact_group.bytes(), DecodeLimits::DEFAULT).expect("D04 CBOR");
    let frame = decoded.as_array().expect("frame");
    let members = frame[2].as_array().expect("members");
    let targets = members[0].as_array().expect("member")[2]
        .as_array()
        .expect("targets");
    assert_eq!(
        targets,
        &[CborValue::Array(vec![
            CborValue::Unsigned(0),
            CborValue::Unsigned(0),
        ])]
    );

    // Caller pins `[1, fact_group, 0]` as an external reference.
    let caller_ref = closed.get(&caller_id).expect("closed caller");
    assert_ne!(caller_ref.group, fact_ref.group);
    let caller_group = closed.group(caller_ref.group).expect("caller group");
    assert_eq!(
        caller_group.members()[0].targets,
        vec![CodeTarget::External(fact_ref)]
    );
}

#[test]
fn local_stmt_fun_rec_is_alpha_invariant_and_contributes_runtime_edges() {
    let src_a = "\
module LocalRec exposing (sum_to, ping, pong)

sum_to : Int -> Int
let sum_to n =
  go : Int -> Int
  let rec go k = if k <= 0 then 0 else k + go (k - 1)
  go n

rec {
  ping : Int -> Int
  let ping n =
    step : Int -> Int
    let rec step k = if k <= 0 then 0 else pong (k - 1)
    step n

  pong : Int -> Int
  let pong n = if n <= 0 then 1 else ping (n - 1)
}
";
    let src_renamed = src_a
        .replace("go : Int -> Int", "walk : Int -> Int")
        .replace(
            "let rec go k = if k <= 0 then 0 else k + go (k - 1)",
            "let rec walk m = if m <= 0 then 0 else m + walk (m - 1)",
        )
        .replace("go n", "walk n")
        .replace("step : Int -> Int", "inner : Int -> Int")
        .replace(
            "let rec step k = if k <= 0 then 0 else pong (k - 1)",
            "let rec inner m = if m <= 0 then 0 else pong (m - 1)",
        )
        .replace("step n", "inner n");
    let src_edited = src_a.replace("k + go (k - 1)", "k + 1 + go (k - 1)");

    let a = close_single_module("LocalRec", "workspace:localrec", src_a);
    let renamed = close_single_module("LocalRec", "workspace:localrec", &src_renamed);
    let edited = close_single_module("LocalRec", "workspace:localrec", &src_edited);
    assert_all_groups_round_trip(&a);
    assert_all_groups_round_trip(&renamed);
    assert_all_groups_round_trip(&edited);

    let sum_to = CodeMemberId::value("workspace:localrec", "LocalRec", "sum_to");
    let caller_id = CodeMemberId::value("workspace:localrec", "LocalRec", "ping");
    let reply_id = CodeMemberId::value("workspace:localrec", "LocalRec", "pong");

    // Local `let rec` alpha-renaming preserves BodyHash, CodeHash, and SCC bytes.
    assert_eq!(a.body_hash(&sum_to), renamed.body_hash(&sum_to));
    assert_eq!(a.get(&sum_to), renamed.get(&sum_to));
    assert_eq!(a.get(&caller_id), renamed.get(&caller_id));
    assert_eq!(a.get(&reply_id), renamed.get(&reply_id));

    // Purely local recursion inside `sum_to` has no top-level self-edge.
    let sum_ref = a.get(&sum_to).expect("sum_to");
    assert!(
        a.group(sum_ref.group).expect("sum group").members()[0]
            .targets
            .is_empty()
    );

    // Editing the local `Stmt::Fun rec` body updates both BodyHash and CodeHash of `sum_to`
    // without touching `{ping, pong}`.
    assert_ne!(a.body_hash(&sum_to), edited.body_hash(&sum_to));
    assert_ne!(a.get(&sum_to), edited.get(&sum_to));
    assert_eq!(a.get(&caller_id), edited.get(&caller_id));

    // The global call to `pong` inside `ping`'s local `Stmt::Fun rec` forms one 2-member SCC!
    let caller_ref = a.get(&caller_id).expect("ping");
    let reply_ref = a.get(&reply_id).expect("pong");
    assert_eq!(caller_ref.group, reply_ref.group);
    assert_eq!((caller_ref.member, reply_ref.member), (0, 1));
    let mutual = a.group(caller_ref.group).expect("ping/pong group");
    assert_eq!(
        mutual.members()[0].targets,
        vec![CodeTarget::Internal { member: 1 }]
    );
    assert_eq!(
        mutual.members()[1].targets,
        vec![CodeTarget::Internal { member: 0 }]
    );
}

#[test]
fn external_pins_resolve_out_of_graph_callees_and_never_mask_withheld_local_defs() {
    let ext_id = CodeMemberId::value("pkg:dep@1.0.0", "Dep.Math", "scale");
    let caller_id = CodeMemberId::value("workspace:app", "App", "run");
    let independent_id = CodeMemberId::value("workspace:app", "App", "alone");

    let pin_v1 = CodeRef {
        group: synthetic_code_hash(0x11),
        member: 0,
    };
    let pin_v2 = CodeRef {
        group: synthetic_code_hash(0x22),
        member: 0,
    };

    let nodes = vec![
        CodeGraphNode {
            id: caller_id.clone(),
            digest: synthetic_body_digest(1),
            references: vec![ext_id.clone()],
        },
        CodeGraphNode {
            id: independent_id.clone(),
            digest: synthetic_body_digest(2),
            references: vec![],
        },
    ];

    // Without external pin: `caller_id` is withheld while retaining its local BodyHash;
    // independent `alone` still closes cleanly.
    let unpinned = condense_code_graph(&nodes, &BTreeMap::new());
    assert!(unpinned.get(&caller_id).is_none());
    assert!(unpinned.withheld().contains(&caller_id));
    assert!(unpinned.body_hash(&caller_id).is_some());
    assert!(unpinned.get(&independent_id).is_some());

    // With external pin v1 vs v2: caller keeps BodyHash and updates CodeHash.
    let closed_v1 = condense_code_graph(&nodes, &BTreeMap::from([(ext_id.clone(), pin_v1)]));
    let closed_v2 = condense_code_graph(&nodes, &BTreeMap::from([(ext_id.clone(), pin_v2)]));
    assert_eq!(
        closed_v1.body_hash(&caller_id),
        closed_v2.body_hash(&caller_id)
    );
    assert_ne!(closed_v1.get(&caller_id), closed_v2.get(&caller_id));
    assert_eq!(
        closed_v1.get(&independent_id),
        closed_v2.get(&independent_id)
    );

    // A local definition whose body fails canonicalization (Dict::Error) or is duplicated
    // MUST NOT fall back to a stale `external` pin!
    let mut module = lower_text(
        "App",
        "module App exposing (bad, caller, ok)\n\
         bad : Int -> Int\nlet bad x = x\n\
         caller : Int -> Int\nlet caller x = bad x\n\
         ok : Int\nlet ok = 42\n",
    )
    .expect("App");
    for item in &mut module.items {
        if let ItemKind::Value { name, body, .. } = &mut item.kind
            && name == "bad"
        {
            *body = Expr::new(
                ExprKind::Method {
                    dict: Dict::Error,
                    name: "broken".into(),
                    type_args: vec![],
                },
                Span::new(FileId::new(0), 0, 0),
            );
        }
    }
    let bad_id = CodeMemberId::value("workspace:app", "App", "bad");
    let app_caller = CodeMemberId::value("workspace:app", "App", "caller");
    let app_ok = CodeMemberId::value("workspace:app", "App", "ok");
    let origins = BTreeMap::from([
        ("Prelude".to_owned(), "std".to_owned()),
        ("App".to_owned(), "workspace:app".to_owned()),
    ]);
    let provenance = provenance_from_origins(&origins).expect("provenance");
    let stale_external = BTreeMap::from([(bad_id.clone(), pin_v1)]);
    let closed = close_modules_with_external(&[module.clone()], &provenance, &stale_external);
    assert!(closed.get(&bad_id).is_none());
    assert!(closed.get(&app_caller).is_none());
    assert!(closed.withheld().contains(&bad_id));
    assert!(closed.withheld().contains(&app_caller));
    assert!(closed.get(&app_ok).is_some());

    // Duplicate local definition is also withheld along with dependents.
    let mut dup_module = module;
    dup_module.items.push(Item {
        kind: ItemKind::Value {
            name: "ok".into(),
            type_params: vec![],
            dicts: vec![],
            dict_constraints: vec![],
            ty: None,
            inline: None,
            optimize: None,
            body: Expr::new(ExprKind::Lit(Lit::Int(99)), Span::new(FileId::new(0), 0, 0)),
        },
        span: Span::new(FileId::new(0), 0, 0),
    });
    let dup_closed = close_modules_with_external(
        &[dup_module],
        &provenance,
        &BTreeMap::from([(app_ok.clone(), pin_v1)]),
    );
    assert!(dup_closed.get(&app_ok).is_none());
    assert!(dup_closed.withheld().contains(&app_ok));
}
