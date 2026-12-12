//! Order invariance, traversal shuffling, iterative stack safety, codec validation,
//! and v1 member-rename behavior tests.

use std::collections::{BTreeMap, HashMap};

use super::{assert_all_groups_round_trip, close_single_module, synthetic_body_digest};
use crate::ir::identity::closed::condense_sccs_with_start_order_for_test;
use crate::ir::identity::{
    CborError, CborValue, CodeGraphNode, CodeGroup, CodeHash, CodeMemberId, CodeTarget,
    DecodeLimits, FrameError, close_modules, condense_code_graph, encode_frame,
    provenance_from_origins, visit_code_groups,
};
use crate::ir::tests::lower_text;

#[test]
fn three_cycle_all_six_declaration_permutations_produce_identical_bytes_and_slots() {
    const ALPHA: &str =
        "  alpha : Int -> Int\n  let alpha n = if n <= 0 then 0 else beta (n - 1)\n";
    const BETA: &str = "  beta : Int -> Int\n  let beta n = if n <= 0 then 1 else gamma (n - 1)\n";
    const GAMMA: &str =
        "  gamma : Int -> Int\n  let gamma n = if n <= 0 then 2 else alpha (n - 1)\n";

    let permutations = [
        [ALPHA, BETA, GAMMA],
        [ALPHA, GAMMA, BETA],
        [BETA, ALPHA, GAMMA],
        [BETA, GAMMA, ALPHA],
        [GAMMA, ALPHA, BETA],
        [GAMMA, BETA, ALPHA],
    ];
    let baseline = {
        let src = format!(
            "module Cycle3 exposing (alpha, beta, gamma)\nrec {{\n{}{}{}}}\n",
            permutations[0][0], permutations[0][1], permutations[0][2]
        );
        close_single_module("Cycle3", "workspace:cycle3", &src)
    };
    assert_all_groups_round_trip(&baseline);
    assert_eq!(baseline.groups().len(), 1);

    let alpha_id = CodeMemberId::value("workspace:cycle3", "Cycle3", "alpha");
    let beta_id = CodeMemberId::value("workspace:cycle3", "Cycle3", "beta");
    let gamma_id = CodeMemberId::value("workspace:cycle3", "Cycle3", "gamma");
    let group = &baseline.groups()[0];
    assert_eq!(
        (
            baseline.get(&alpha_id).expect("alpha").member,
            baseline.get(&beta_id).expect("beta").member,
            baseline.get(&gamma_id).expect("gamma").member,
        ),
        (0, 1, 2)
    );
    assert_eq!(
        group.members()[0].targets,
        vec![CodeTarget::Internal { member: 1 }]
    );
    assert_eq!(
        group.members()[1].targets,
        vec![CodeTarget::Internal { member: 2 }]
    );
    assert_eq!(
        group.members()[2].targets,
        vec![CodeTarget::Internal { member: 0 }]
    );

    for perm in &permutations[1..] {
        let src = format!(
            "module Cycle3 exposing (alpha, beta, gamma)\nrec {{\n{}{}{}}}\n",
            perm[0], perm[1], perm[2]
        );
        let closed = close_single_module("Cycle3", "workspace:cycle3", &src);
        assert_eq!(closed.groups(), baseline.groups());
        assert_eq!(closed.refs(), baseline.refs());
    }
}

#[test]
fn graph_node_order_reference_order_map_order_and_kosaraju_traversal_are_invariant() {
    let node_a = CodeMemberId::value("workspace:g", "G", "a");
    let node_b = CodeMemberId::value("workspace:g", "G", "b");
    let node_c = CodeMemberId::value("workspace:g", "G", "c");
    let node_d = CodeMemberId::value("workspace:g", "G", "d");
    let node_e = CodeMemberId::value("workspace:g", "G", "e");
    let node_f = CodeMemberId::value("workspace:g", "G", "f");

    // Graph:
    // - SCC {a, b}: a <-> b, b -> c
    // - SCC {c, d, e}: c -> d -> e -> c, e -> f
    // - SCC {f}: f -> f (self-recursive leaf)
    let canonical_nodes = vec![
        CodeGraphNode {
            id: node_a.clone(),
            digest: synthetic_body_digest(1),
            references: vec![node_b.clone()],
        },
        CodeGraphNode {
            id: node_b,
            digest: synthetic_body_digest(2),
            references: vec![node_a, node_c.clone()],
        },
        CodeGraphNode {
            id: node_c.clone(),
            digest: synthetic_body_digest(3),
            references: vec![node_d.clone()],
        },
        CodeGraphNode {
            id: node_d,
            digest: synthetic_body_digest(4),
            references: vec![node_e.clone()],
        },
        CodeGraphNode {
            id: node_e,
            digest: synthetic_body_digest(5),
            references: vec![node_c, node_f.clone()],
        },
        CodeGraphNode {
            id: node_f.clone(),
            digest: synthetic_body_digest(6),
            references: vec![node_f],
        },
    ];
    let baseline = condense_code_graph(&canonical_nodes, &BTreeMap::new());
    assert_all_groups_round_trip(&baseline);
    assert_eq!(baseline.groups().len(), 3);
    // Callees strictly precede callers: {f}, then {c, d, e}, then {a, b}.
    assert_eq!(baseline.groups()[0].members().len(), 1);
    assert_eq!(baseline.groups()[1].members().len(), 3);
    assert_eq!(baseline.groups()[2].members().len(), 2);

    // Shuffle node insertion order (including via randomized HashMap iteration) and duplicate/reverse refs.
    let node_orders = [
        [5, 4, 3, 2, 1, 0],
        [2, 0, 5, 3, 1, 4],
        [4, 1, 5, 0, 3, 2],
        [3, 5, 1, 4, 0, 2],
    ];
    for order in node_orders {
        let mut shuffled = Vec::with_capacity(canonical_nodes.len());
        for idx in order {
            let mut node = canonical_nodes[idx].clone();
            node.references.reverse();
            // Duplicate edges must collapse deterministically.
            if let Some(first) = node.references.first().cloned() {
                node.references.push(first);
            }
            shuffled.push(node);
        }
        let via_slice = condense_code_graph(&shuffled, &BTreeMap::new());
        assert_eq!(via_slice, baseline);

        let hashed: HashMap<CodeMemberId, CodeGraphNode> =
            shuffled.into_iter().map(|n| (n.id.clone(), n)).collect();
        let from_hashmap: Vec<CodeGraphNode> = hashed.into_values().collect();
        let via_map = condense_code_graph(&from_hashmap, &BTreeMap::new());
        assert_eq!(via_map, baseline);
    }

    // Directly permute Kosaraju pass-1 start order and adjacency lists.
    let base_edges = vec![
        vec![1],    // 0 (a) -> 1 (b)
        vec![0, 2], // 1 (b) -> 0 (a), 2 (c)
        vec![3],    // 2 (c) -> 3 (d)
        vec![4],    // 3 (d) -> 4 (e)
        vec![2, 5], // 4 (e) -> 2 (c), 5 (f)
        vec![5],    // 5 (f) -> 5 (f)
    ];
    let expected_sccs = vec![vec![5], vec![2, 3, 4], vec![0, 1]];
    let start_orders = [
        [0, 1, 2, 3, 4, 5],
        [5, 4, 3, 2, 1, 0],
        [3, 1, 5, 0, 4, 2],
        [2, 5, 0, 4, 1, 3],
    ];
    for start in start_orders {
        let mut rev_edges = base_edges.clone();
        for adj in &mut rev_edges {
            adj.reverse();
        }
        assert_eq!(
            condense_sccs_with_start_order_for_test(&base_edges, &start),
            expected_sccs
        );
        assert_eq!(
            condense_sccs_with_start_order_for_test(&rev_edges, &start),
            expected_sccs
        );
    }
}

#[test]
fn module_slice_reordering_preserves_visit_stream_and_code_refs() {
    let mod_a = lower_text(
        "ModA",
        "module ModA exposing (a)\na : Int -> Int\nlet a x = x + 1\n",
    )
    .expect("ModA");
    let mod_b = lower_text(
        "ModB",
        "module ModB exposing (b)\nb : Int -> Int\nlet b x = x * 2\n",
    )
    .expect("ModB");
    let origins = BTreeMap::from([
        ("Prelude".to_owned(), "std".to_owned()),
        ("ModA".to_owned(), "workspace:mods".to_owned()),
        ("ModB".to_owned(), "workspace:mods".to_owned()),
    ]);
    let provenance = provenance_from_origins(&origins).expect("provenance");

    let mut stream_ab = Vec::new();
    let refs_ab = visit_code_groups(&[mod_a.clone(), mod_b.clone()], &origins, |h, b| {
        stream_ab.push((h, b.to_vec()));
    });
    let mut stream_ba = Vec::new();
    let refs_ba = visit_code_groups(&[mod_b.clone(), mod_a.clone()], &origins, |h, b| {
        stream_ba.push((h, b.to_vec()));
    });
    assert_eq!(stream_ab, stream_ba);
    assert_eq!(refs_ab, refs_ba);
    assert_eq!(
        close_modules(&[mod_a.clone(), mod_b.clone()], &provenance),
        close_modules(&[mod_b, mod_a], &provenance)
    );
}

#[test]
fn iterative_kosaraju_handles_deep_chain_and_deep_cycle_without_stack_overflow() {
    const DEPTH: usize = 5_000;
    let ids: Vec<CodeMemberId> = (0..DEPTH)
        .map(|i| CodeMemberId::value("workspace:deep", "Deep", format!("f_{i:05}")))
        .collect();

    // 5,000-node acyclic call chain: f_00000 -> f_00001 -> ... -> f_04999.
    let chain_nodes: Vec<CodeGraphNode> = (0..DEPTH)
        .map(|i| CodeGraphNode {
            id: ids[i].clone(),
            digest: synthetic_body_digest(u8::try_from(i % 251).expect("mod 251 fits u8")),
            references: if i + 1 < DEPTH {
                vec![ids[i + 1].clone()]
            } else {
                Vec::new()
            },
        })
        .collect();
    let closed_chain = condense_code_graph(&chain_nodes, &BTreeMap::new());
    assert_eq!(closed_chain.groups().len(), DEPTH);
    assert_eq!(closed_chain.groups()[0].members()[0].id, ids[DEPTH - 1]);
    assert_eq!(closed_chain.groups()[DEPTH - 1].members()[0].id, ids[0]);

    // 5,000-node single cycle: f_00000 -> f_00001 -> ... -> f_04999 -> f_00000.
    let cycle_nodes: Vec<CodeGraphNode> = (0..DEPTH)
        .map(|i| CodeGraphNode {
            id: ids[i].clone(),
            digest: synthetic_body_digest(u8::try_from(i % 251).expect("mod 251 fits u8")),
            references: vec![ids[(i + 1) % DEPTH].clone()],
        })
        .collect();
    let closed_cycle = condense_code_graph(&cycle_nodes, &BTreeMap::new());
    assert_eq!(closed_cycle.groups().len(), 1);
    assert_eq!(closed_cycle.groups()[0].members().len(), DEPTH);
    let root_ref = closed_cycle.get(&ids[0]).expect("cycle root");
    assert_eq!(root_ref.member, 0);
    let last_ref = closed_cycle.get(&ids[DEPTH - 1]).expect("cycle tail");
    assert_eq!(last_ref.group, root_ref.group);
    assert_eq!(last_ref.member, u32::try_from(DEPTH - 1).expect("fits u32"));
}

#[test]
fn v1_member_rename_changes_def_id_slot_order_and_group_code_hash() {
    let original_src = "\
module Rename exposing (even, odd)
rec {
  even : Bool -> Bool
  let even b = if b then true else odd true
  odd : Bool -> Bool
  let odd b = if b then false else even true
}
";
    // Renaming `odd` -> `aaa_odd` changes its logical ID and flips UTF-8 member order.
    let renamed_src = "\
module Rename exposing (even, aaa_odd)
rec {
  even : Bool -> Bool
  let even b = if b then true else aaa_odd true
  aaa_odd : Bool -> Bool
  let aaa_odd b = if b then false else even true
}
";
    let before = close_single_module("Rename", "workspace:rename", original_src);
    let after = close_single_module("Rename", "workspace:rename", renamed_src);
    assert_all_groups_round_trip(&before);
    assert_all_groups_round_trip(&after);

    let even_id = CodeMemberId::value("workspace:rename", "Rename", "even");
    let odd_id = CodeMemberId::value("workspace:rename", "Rename", "odd");
    let aaa_odd_id = CodeMemberId::value("workspace:rename", "Rename", "aaa_odd");

    assert_eq!(before.get(&even_id).expect("even before").member, 0);
    assert_eq!(before.get(&odd_id).expect("odd before").member, 1);

    // After rename, `aaa_odd` sorts before `even`, so slots flip and group CodeHash changes.
    assert_eq!(after.get(&aaa_odd_id).expect("aaa_odd after").member, 0);
    assert_eq!(after.get(&even_id).expect("even after").member, 1);
    assert_ne!(
        before.get(&even_id).expect("before").group,
        after.get(&even_id).expect("after").group
    );
    // `odd`'s local body (which calls `even`) is identical to `aaa_odd`'s local body!
    assert_eq!(before.body_hash(&odd_id), after.body_hash(&aaa_odd_id));
}

#[test]
fn code_group_decoder_rejects_malformed_unsorted_and_out_of_bounds_frames() {
    let empty = encode_frame(
        CodeHash::DOMAIN,
        CodeHash::SCHEMA,
        &CborValue::Array(vec![]),
    )
    .expect("encode empty");
    assert!(matches!(
        CodeGroup::decode(&empty, DecodeLimits::DEFAULT),
        Err(FrameError::Cbor(CborError::InvalidSemanticValue(_)))
    ));

    let member = |name: &str, targets: Vec<CborValue>| {
        CborValue::Array(vec![
            CborValue::Array(vec!["workspace:bad".into(), "Bad".into(), name.into()]),
            CborValue::Bytes(vec![7_u8; 32]),
            CborValue::Array(targets),
        ])
    };

    // Unsorted members (`z` before `a`).
    let unsorted = encode_frame(
        CodeHash::DOMAIN,
        CodeHash::SCHEMA,
        &CborValue::Array(vec![member("z", vec![]), member("a", vec![])]),
    )
    .expect("encode unsorted");
    assert!(matches!(
        CodeGroup::decode(&unsorted, DecodeLimits::DEFAULT),
        Err(FrameError::Cbor(CborError::InvalidSemanticValue(_)))
    ));

    // Out-of-bounds internal SCC slot `[0, 1]` in a 1-member group.
    let oob = encode_frame(
        CodeHash::DOMAIN,
        CodeHash::SCHEMA,
        &CborValue::Array(vec![member(
            "only",
            vec![CborValue::Array(vec![
                CborValue::Unsigned(0),
                CborValue::Unsigned(1),
            ])],
        )]),
    )
    .expect("encode oob");
    assert!(matches!(
        CodeGroup::decode(&oob, DecodeLimits::DEFAULT),
        Err(FrameError::Cbor(CborError::InvalidSemanticValue(_)))
    ));

    // Wrong domain string.
    let wrong_domain = encode_frame(
        "flick:body:v1",
        CodeHash::SCHEMA,
        &CborValue::Array(vec![member("only", vec![])]),
    )
    .expect("encode wrong domain");
    assert!(matches!(
        CodeGroup::decode(&wrong_domain, DecodeLimits::DEFAULT),
        Err(FrameError::UnknownDomain { .. })
    ));
}
