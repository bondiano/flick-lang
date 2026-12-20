//! Higher-order `HashMap` bulk, mapping, filtering, and query templates.

use super::expr_builder::{ExprBuilder, arm};
use super::std_hash_map::{
    hamt_collect, make_map, map_prim_pat, map_witness_pat, prim_witness_con,
};
use super::std_schema_rt::rt;
use super::{Expr, Pat};

pub(super) fn template(b: &ExprBuilder, from: &str, bind: &str, stages: usize) -> Option<Expr> {
    if let Some(expr) = bulk_template(b, from, bind, stages) {
        return Some(expr);
    }
    if from != "flick:HashMap" {
        return None;
    }
    if let Some(expr) = map_filter_template(b, bind, stages) {
        return Some(expr);
    }
    if let Some(expr) = filter_entries_template(b, bind, stages) {
        return Some(expr);
    }
    query_template(b, bind, stages)
}

fn hashed_entry_pat(b: &ExprBuilder) -> Pat {
    b.tup_pat(&["eh", "ek", "ev"])
}

fn pair_pat(b: &ExprBuilder) -> Pat {
    b.tup_pat(&["ek", "ev"])
}

fn transform_entries(b: &ExprBuilder, body: Expr) -> Expr {
    b.match_(
        b.loc("m"),
        vec![arm(
            map_witness_pat(b, "w", "_", "_"),
            b.app3(
                rt(b, "Hamt.Build"),
                b.bool_(false),
                b.loc("w"),
                b.gen_strict(b.each(
                    "ent",
                    hamt_collect(b, 3, b.loc("m")),
                    b.match_(b.loc("ent"), vec![arm(hashed_entry_pat(b), body)]),
                )),
            ),
        )],
    )
}

fn fold_pairs(b: &ExprBuilder, module: &str, fold: &str, init: Expr, pairs: Expr) -> Expr {
    b.app3(
        b.global(module, fold),
        b.lam(
            &["acc", "pair"],
            b.match_(
                b.loc("pair"),
                vec![arm(
                    b.tup_pat(&["pk", "pv"]),
                    b.app3(
                        b.global("HashMap", "insert"),
                        b.loc("pk"),
                        b.loc("pv"),
                        b.loc("acc"),
                    ),
                )],
            ),
        ),
        init,
        pairs,
    )
}

fn bulk_template(b: &ExprBuilder, from: &str, bind: &str, stages: usize) -> Option<Expr> {
    match (from, bind, stages) {
        ("flick:rt", "hashMapUnion", 2) => Some(b.lam(
            &["a", "b"],
            b.match_(
                b.loc("a"),
                vec![
                    arm(
                        map_prim_pat(),
                        b.app2(rt(b, "Hamt.PrimUnion"), b.loc("a"), b.loc("b")),
                    ),
                    arm(
                        Pat::Wild,
                        fold_pairs(
                            b,
                            "List.Core",
                            "fold_left_pure",
                            b.loc("a"),
                            b.app(b.global("HashMap", "to_list"), b.loc("b")),
                        ),
                    ),
                ],
            ),
        )),
        ("flick:rt", "hashMapRehash", 2) => Some(b.lam(
            &["w", "m"],
            b.app2(
                b.global("HashMap", "from_list"),
                b.loc("w"),
                b.app(b.global("HashMap", "to_list"), b.loc("m")),
            ),
        )),
        ("flick:HashMap", "flickFromList", 2) => Some(b.lam(
            &["w", "pairs"],
            b.match_(
                b.loc("w"),
                vec![
                    arm(
                        Pat::Con(prim_witness_con(), vec![Pat::Wild, Pat::Wild]),
                        b.app2(
                            rt(b, "Hamt.PrimInsertMany"),
                            b.loc("pairs"),
                            make_map(b, b.loc("w"), b.unit(), b.int(0)),
                        ),
                    ),
                    arm(
                        Pat::Wild,
                        fold_pairs(
                            b,
                            "List.Core",
                            "fold_left_pure",
                            make_map(b, b.loc("w"), b.unit(), b.int(0)),
                            b.loc("pairs"),
                        ),
                    ),
                ],
            ),
        )),
        ("flick:rt", "hashMapFromSeq", 2) => Some(b.lam(
            &["w", "pairs"],
            fold_pairs(
                b,
                "Seq",
                "fold_pure",
                make_map(b, b.loc("w"), b.unit(), b.int(0)),
                b.loc("pairs"),
            ),
        )),
        ("flick:HashMap", "flickSetMany", 2) => Some(b.lam(
            &["pairs", "m"],
            b.match_(
                b.loc("m"),
                vec![
                    arm(
                        map_prim_pat(),
                        b.app2(rt(b, "Hamt.PrimInsertMany"), b.loc("pairs"), b.loc("m")),
                    ),
                    arm(
                        Pat::Wild,
                        fold_pairs(b, "List.Core", "fold_left_pure", b.loc("m"), b.loc("pairs")),
                    ),
                ],
            ),
        )),
        ("flick:HashMap", "flickRemoveMany", 2) => Some(bulk_remove_many(b)),
        ("flick:HashMap", "flickModify", 3) => Some(bulk_modify(b)),
        _ => None,
    }
}

fn bulk_remove_many(b: &ExprBuilder) -> Expr {
    b.lam(
        &["ks", "m"],
        b.match_(
            b.loc("m"),
            vec![
                arm(
                    map_prim_pat(),
                    b.app2(rt(b, "Hamt.PrimRemoveMany"), b.loc("ks"), b.loc("m")),
                ),
                arm(
                    Pat::Wild,
                    b.app3(
                        b.global("List.Core", "fold_left_pure"),
                        b.lam(
                            &["acc", "k"],
                            b.app2(b.global("HashMap", "remove"), b.loc("k"), b.loc("acc")),
                        ),
                        b.loc("m"),
                        b.loc("ks"),
                    ),
                ),
            ],
        ),
    )
}

fn bulk_modify(b: &ExprBuilder) -> Expr {
    b.lam(
        &["k", "f", "m"],
        b.app3(
            b.global("HashMap", "modify_at"),
            b.loc("k"),
            b.lam(
                &["opt"],
                b.match_(
                    b.loc("opt"),
                    vec![
                        arm(b.some_pat("v"), b.some(b.app(b.loc("f"), b.loc("v")))),
                        arm(Pat::Wild, b.none()),
                    ],
                ),
            ),
            b.loc("m"),
        ),
    )
}

fn map_filter_template(b: &ExprBuilder, bind: &str, stages: usize) -> Option<Expr> {
    match (bind, stages) {
        ("flickMap", 2) => Some(b.lam(
            &["f", "m"],
            transform_entries(
                b,
                b.yield_(b.tuple(vec![
                    b.loc("eh"),
                    b.loc("ek"),
                    b.app2(b.loc("f"), b.loc("ev"), b.loc("ek")),
                ])),
            ),
        )),
        ("flickFlatMap", 2) => Some(b.lam(
            &["f", "m"],
            b.match_(
                b.loc("m"),
                vec![arm(
                    map_witness_pat(b, "w", "_", "_"),
                    b.app3(
                        b.global("List.Core", "fold_left_pure"),
                        b.lam(
                            &["acc", "ent"],
                            b.match_(
                                b.loc("ent"),
                                vec![arm(
                                    pair_pat(b),
                                    b.app2(
                                        b.global("HashMap", "union"),
                                        b.loc("acc"),
                                        b.app2(b.loc("f"), b.loc("ev"), b.loc("ek")),
                                    ),
                                )],
                            ),
                        ),
                        make_map(b, b.loc("w"), b.unit(), b.int(0)),
                        hamt_collect(b, 0, b.loc("m")),
                    ),
                )],
            ),
        )),
        ("flickReduce", 3) => Some(b.lam(
            &["z", "f", "m"],
            b.app3(
                b.global("List.Core", "fold_left_pure"),
                b.lam(
                    &["acc", "ent"],
                    b.match_(
                        b.loc("ent"),
                        vec![arm(
                            pair_pat(b),
                            b.app3(b.loc("f"), b.loc("acc"), b.loc("ev"), b.loc("ek")),
                        )],
                    ),
                ),
                b.loc("z"),
                hamt_collect(b, 0, b.loc("m")),
            ),
        )),
        _ => None,
    }
}

fn filter_entries_template(b: &ExprBuilder, bind: &str, stages: usize) -> Option<Expr> {
    match (bind, stages) {
        ("flickFilter", 2) => Some(b.lam(
            &["f", "m"],
            transform_entries(
                b,
                b.if_(
                    b.app2(b.loc("f"), b.loc("ev"), b.loc("ek")),
                    b.yield_(b.tuple(vec![b.loc("eh"), b.loc("ek"), b.loc("ev")])),
                    b.unit(),
                ),
            ),
        )),
        ("flickCompact", 1) => Some(b.lam(
            &["m"],
            transform_entries(
                b,
                b.match_(
                    b.loc("ev"),
                    vec![
                        arm(
                            b.some_pat("y"),
                            b.yield_(b.tuple(vec![b.loc("eh"), b.loc("ek"), b.loc("y")])),
                        ),
                        arm(Pat::Wild, b.unit()),
                    ],
                ),
            ),
        )),
        ("flickFilterMap", 2) => Some(b.lam(
            &["f", "m"],
            transform_entries(
                b,
                b.match_(
                    b.app2(b.loc("f"), b.loc("ev"), b.loc("ek")),
                    vec![
                        arm(
                            b.ok_pat("y"),
                            b.yield_(b.tuple(vec![b.loc("eh"), b.loc("ek"), b.loc("y")])),
                        ),
                        arm(Pat::Wild, b.unit()),
                    ],
                ),
            ),
        )),
        _ => None,
    }
}

fn query_template(b: &ExprBuilder, bind: &str, stages: usize) -> Option<Expr> {
    match (bind, stages) {
        ("flickFindFirst", 2) => Some(b.lam(
            &["f", "m"],
            b.app2(
                b.global("List.Core", "find"),
                b.lam(
                    &["pair"],
                    b.match_(
                        b.loc("pair"),
                        vec![arm(
                            b.tup_pat(&["pk", "pv"]),
                            b.app2(b.loc("f"), b.loc("pv"), b.loc("pk")),
                        )],
                    ),
                ),
                b.app(b.global("HashMap", "to_list"), b.loc("m")),
            ),
        )),
        ("flickSome" | "flickHasBy", 2) => Some(b.lam(
            &["f", "m"],
            b.match_(
                b.app2(b.global("HashMap", "find_first"), b.loc("f"), b.loc("m")),
                vec![
                    arm(b.some_pat("_p"), b.bool_(true)),
                    arm(Pat::Wild, b.bool_(false)),
                ],
            ),
        )),
        ("flickEvery", 2) => Some(b.lam(
            &["f", "m"],
            b.app2(
                b.global("List.Core", "all"),
                b.lam(
                    &["pair"],
                    b.match_(
                        b.loc("pair"),
                        vec![arm(
                            b.tup_pat(&["pk", "pv"]),
                            b.app2(b.loc("f"), b.loc("pv"), b.loc("pk")),
                        )],
                    ),
                ),
                b.app(b.global("HashMap", "to_list"), b.loc("m")),
            ),
        )),
        _ => None,
    }
}
