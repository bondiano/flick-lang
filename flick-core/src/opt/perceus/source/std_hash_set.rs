//! Audited `HashSet` pure IR adapters backed directly by persistent 32-way HAMT.

use super::expr_builder::{ExprBuilder, arm};
use super::std_hash_map::{
    bucket_has, bucket_insert, bucket_remove, prim_witness_con, unwrap_witness, witness_from_dict,
};
use super::std_schema_rt::rt;
use super::{Expr, ExprKind, Pat};

fn set_con() -> flick_ir::Constructor {
    ExprBuilder::con("HashSet", "HashSet", "$Set", 3)
}

fn make_set(b: &ExprBuilder, w: Expr, root: Expr, size: Expr) -> Expr {
    b.app3(b.at(ExprKind::Con(set_con())), w, root, size)
}

fn set_prim_pat() -> Pat {
    Pat::Con(
        set_con(),
        vec![
            Pat::Con(prim_witness_con(), vec![Pat::Wild, Pat::Wild]),
            Pat::Wild,
            Pat::Wild,
        ],
    )
}

fn set_witness_pat(b: &ExprBuilder, w: &str, root: &str, size: &str) -> Pat {
    Pat::Con(
        set_con(),
        vec![
            if w == "_" {
                Pat::Wild
            } else {
                Pat::Bind(b.name(w))
            },
            if root == "_" {
                Pat::Wild
            } else {
                Pat::Bind(b.name(root))
            },
            if size == "_" {
                Pat::Wild
            } else {
                Pat::Bind(b.name(size))
            },
        ],
    )
}

pub(super) fn empty_from_dict(b: &ExprBuilder) -> Expr {
    b.lam(
        &["hdict"],
        make_set(b, witness_from_dict(b, "hdict"), b.unit(), b.int(0)),
    )
}

pub(super) fn plain_template(
    b: &ExprBuilder,
    from: &str,
    bind: &str,
    stages: usize,
) -> Option<Expr> {
    match from {
        "flick:rt" => hash_set_rt(b, bind, stages),
        "flick:HashSet" => hash_set_ops(b, bind, stages),
        _ => None,
    }
}

fn fold_set_from(b: &ExprBuilder, module: &str, fold: &str) -> Expr {
    b.lam(
        &["w", "xs"],
        b.app3(
            b.global(module, fold),
            b.lam(
                &["acc", "x"],
                b.app2(b.global("HashSet", "insert"), b.loc("x"), b.loc("acc")),
            ),
            b.app(b.global("HashSet", "with"), b.loc("w")),
            b.loc("xs"),
        ),
    )
}

fn filter_set(b: &ExprBuilder, src_local: &str, pred: Expr) -> Expr {
    b.match_(
        b.loc(src_local),
        vec![arm(
            set_witness_pat(b, "w", "_", "_"),
            b.app2(
                rt(b, "Hamt.BuildSet"),
                b.loc("w"),
                b.gen_strict(b.each(
                    "ent",
                    b.app(rt(b, "Hamt.ToHashedEntries"), b.loc(src_local)),
                    b.match_(
                        b.loc("ent"),
                        vec![arm(
                            b.tup_pat(&["eh", "ek", "ev"]),
                            b.if_(
                                pred,
                                b.yield_(b.tuple(vec![b.loc("eh"), b.loc("ek"), b.loc("ev")])),
                                b.unit(),
                            ),
                        )],
                    ),
                )),
            ),
        )],
    )
}

fn hash_set_rt(b: &ExprBuilder, bind: &str, stages: usize) -> Option<Expr> {
    match (bind, stages) {
        ("hashSetWith", 1) => Some(b.lam(&["w"], make_set(b, b.loc("w"), b.unit(), b.int(0)))),
        ("hashSetFromList", 2) => Some(set_from_list(b)),
        ("hashSetFromSeq", 2) => Some(fold_set_from(b, "Seq", "fold")),
        ("hashSetInsert", 2) => Some(set_insert(b)),
        ("hashSetRemove", 2) => Some(set_remove(b)),
        ("hashSetMember", 2) => Some(set_member(b)),
        ("hashSetToSeq", 1) => Some(b.lam(
            &["s"],
            b.gen_lazy(b.each(
                "k",
                b.app(rt(b, "Hamt.Keys"), b.loc("s")),
                b.yield_(b.loc("k")),
            )),
        )),
        ("hashSetUnion", 2) => Some(set_union(b)),
        ("hashSetRehash", 2) => Some(b.lam(
            &["w", "s"],
            b.app2(
                b.global("HashSet", "from_list"),
                b.loc("w"),
                b.app(b.global("HashSet", "to_list"), b.loc("s")),
            ),
        )),
        _ => None,
    }
}

fn set_from_list(b: &ExprBuilder) -> Expr {
    b.lam(
        &["w", "xs"],
        b.match_(
            b.loc("w"),
            vec![
                arm(
                    Pat::Con(prim_witness_con(), vec![Pat::Wild, Pat::Wild]),
                    b.app2(
                        rt(b, "Hamt.PrimSetInsertMany"),
                        b.loc("xs"),
                        make_set(b, b.loc("w"), b.unit(), b.int(0)),
                    ),
                ),
                arm(
                    Pat::Wild,
                    b.app3(
                        b.global("List.Core", "fold_left"),
                        b.lam(
                            &["acc", "x"],
                            b.app2(b.global("HashSet", "insert"), b.loc("x"), b.loc("acc")),
                        ),
                        make_set(b, b.loc("w"), b.unit(), b.int(0)),
                        b.loc("xs"),
                    ),
                ),
            ],
        ),
    )
}

fn set_insert(b: &ExprBuilder) -> Expr {
    b.lam(
        &["x", "s"],
        b.match_(
            b.loc("s"),
            vec![
                arm(
                    set_prim_pat(),
                    b.app2(rt(b, "Hamt.PrimSetInsert"), b.loc("x"), b.loc("s")),
                ),
                arm(
                    set_witness_pat(b, "w", "root", "size"),
                    unwrap_witness(
                        b,
                        b.loc("w"),
                        "eq",
                        "hf",
                        bucket_insert(
                            b,
                            &set_con(),
                            true,
                            b.loc("s"),
                            &b.loc("w"),
                            &b.loc("root"),
                            b.loc("size"),
                            b.loc("eq"),
                            b.app(b.loc("hf"), b.loc("x")),
                            b.loc("x"),
                            b.unit(),
                        ),
                    ),
                ),
            ],
        ),
    )
}

fn set_remove(b: &ExprBuilder) -> Expr {
    b.lam(
        &["x", "s"],
        b.match_(
            b.loc("s"),
            vec![
                arm(
                    set_prim_pat(),
                    b.app2(rt(b, "Hamt.PrimSetRemove"), b.loc("x"), b.loc("s")),
                ),
                arm(
                    set_witness_pat(b, "w", "root", "size"),
                    unwrap_witness(
                        b,
                        b.loc("w"),
                        "eq",
                        "hf",
                        bucket_remove(
                            b,
                            set_con(),
                            b.loc("s"),
                            b.loc("w"),
                            &b.loc("root"),
                            b.loc("size"),
                            b.loc("eq"),
                            b.app(b.loc("hf"), b.loc("x")),
                            b.loc("x"),
                        ),
                    ),
                ),
            ],
        ),
    )
}

fn set_member(b: &ExprBuilder) -> Expr {
    b.lam(
        &["x", "s"],
        b.match_(
            b.loc("s"),
            vec![
                arm(
                    set_prim_pat(),
                    b.app2(rt(b, "Hamt.PrimHas"), b.loc("x"), b.loc("s")),
                ),
                arm(
                    set_witness_pat(b, "w", "root", "_"),
                    unwrap_witness(
                        b,
                        b.loc("w"),
                        "eq",
                        "hf",
                        bucket_has(
                            b,
                            b.loc("root"),
                            b.loc("eq"),
                            b.app(b.loc("hf"), b.loc("x")),
                            b.loc("x"),
                        ),
                    ),
                ),
            ],
        ),
    )
}

fn set_union(b: &ExprBuilder) -> Expr {
    b.lam(
        &["a", "b"],
        b.match_(
            b.loc("a"),
            vec![
                arm(
                    set_prim_pat(),
                    b.app2(rt(b, "Hamt.PrimSetUnion"), b.loc("a"), b.loc("b")),
                ),
                arm(
                    Pat::Wild,
                    b.app3(
                        b.global("List.Core", "fold_left"),
                        b.lam(
                            &["acc", "x"],
                            b.app2(b.global("HashSet", "insert"), b.loc("x"), b.loc("acc")),
                        ),
                        b.loc("a"),
                        b.app(b.global("HashSet", "to_list"), b.loc("b")),
                    ),
                ),
            ],
        ),
    )
}

fn hash_set_ops(b: &ExprBuilder, bind: &str, stages: usize) -> Option<Expr> {
    match (bind, stages) {
        ("flickIntersection", 2) => Some(b.lam(
            &["that", "self"],
            filter_set(
                b,
                "self",
                b.app2(b.global("HashSet", "member"), b.loc("ek"), b.loc("that")),
            ),
        )),
        ("flickDifference", 2) => Some(b.lam(
            &["that", "self"],
            filter_set(
                b,
                "self",
                b.not(b.app2(b.global("HashSet", "member"), b.loc("ek"), b.loc("that"))),
            ),
        )),
        ("flickIsSubset", 2) => Some(b.lam(
            &["that", "self"],
            b.app2(
                b.global("List.Core", "all"),
                b.lam(
                    &["k"],
                    b.app2(b.global("HashSet", "member"), b.loc("k"), b.loc("that")),
                ),
                b.app(b.global("HashSet", "to_list"), b.loc("self")),
            ),
        )),
        ("flickMap", 3) => Some(b.lam(
            &["w", "f", "s"],
            b.app2(
                b.global("HashSet", "from_list"),
                b.loc("w"),
                b.app2(
                    b.global("Instances", "map_list"),
                    b.loc("f"),
                    b.app(b.global("HashSet", "to_list"), b.loc("s")),
                ),
            ),
        )),
        ("flickFilter", 2) => Some(b.lam(
            &["p", "s"],
            filter_set(b, "s", b.app(b.loc("p"), b.loc("ek"))),
        )),
        ("flickSome", 2) => Some(b.lam(
            &["p", "s"],
            b.match_(
                b.app2(
                    b.global("List.Core", "find"),
                    b.loc("p"),
                    b.app(b.global("HashSet", "to_list"), b.loc("s")),
                ),
                vec![
                    arm(b.some_pat("_x"), b.bool_(true)),
                    arm(Pat::Wild, b.bool_(false)),
                ],
            ),
        )),
        ("flickEvery", 2) => Some(b.lam(
            &["p", "s"],
            b.app2(
                b.global("List.Core", "all"),
                b.loc("p"),
                b.app(b.global("HashSet", "to_list"), b.loc("s")),
            ),
        )),
        ("flickReduce", 3) => Some(b.lam(
            &["z", "f", "s"],
            b.app3(
                b.global("List.Core", "fold_left"),
                b.loc("f"),
                b.loc("z"),
                b.app(b.global("HashSet", "to_list"), b.loc("s")),
            ),
        )),
        _ => None,
    }
}
