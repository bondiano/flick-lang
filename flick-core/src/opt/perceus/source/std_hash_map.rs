//! Audited `EqHash` and `HashMap` pure IR adapters backed by persistent 32-way HAMT.

use flick_ir::memory::HamtIntrinsic;
use flick_ir::{BinOp, Dict, Foreign, ForeignMode};

use super::expr_builder::{ExprBuilder, arm};
use super::lazy_scope::has_standard_shape;
pub(super) use super::std_hash_map_bucket::{bucket_get, bucket_has, bucket_insert, bucket_remove};
use super::std_schema_rt::rt;
use super::{Code, Env, Expr, ExprKind, Intrinsic, Local, Lower, LowerError, Pat, Span};

impl Lower<'_> {
    pub(super) fn std_hash_map_foreign(
        &mut self,
        value: &Foreign,
        span: Span,
        block: &mut Code,
    ) -> Option<Result<Local, LowerError>> {
        if value.mode != ForeignMode::Pure || !has_standard_shape(value) {
            return None;
        }
        let (from, bind) = value.binding.module_export()?;
        let is_hash_export = matches!(from, "flick:HashMap" | "flick:HashSet")
            || (from == "flick:rt"
                && (bind.starts_with("hashMap")
                    || bind.starts_with("hashSet")
                    || bind.starts_with("eqHash")));
        if !is_hash_export {
            return None;
        }
        let stages = value.stages.len();
        let b = ExprBuilder::new(span, "$hm");

        // Dictionary-taking constructors (`dicts == 1`).
        if value.dicts == 1 && stages == 0 {
            let expr = match (from, bind) {
                ("flick:rt", "eqHashCanonical") => {
                    Some(b.lam(&["hdict"], witness_from_dict(&b, "hdict")))
                }
                ("flick:rt", "hashMapEmpty") => Some(b.lam(
                    &["hdict"],
                    make_map(&b, witness_from_dict(&b, "hdict"), b.unit(), b.int(0)),
                )),
                ("flick:rt", "hashSetEmpty") => Some(super::std_hash_set::empty_from_dict(&b)),
                _ => None,
            }?;
            return Some(self.expr(&expr, &Env::new(), block));
        }
        if value.dicts != 0 {
            return None;
        }
        if let Some(op) = direct_hamt_intrinsic(from, bind, stages) {
            return Some(self.intrinsic(Intrinsic::Hamt(op), false, vec![], block, span));
        }
        let expr = if from == "flick:HashSet" || (from == "flick:rt" && bind.starts_with("hashSet"))
        {
            hash_set_or_shared(&b, from, bind, stages)
        } else {
            hash_map_template(&b, from, bind, stages)
        }?;
        Some(self.expr(&expr, &Env::new(), block))
    }
}

fn direct_hamt_intrinsic(from: &str, bind: &str, stages: usize) -> Option<HamtIntrinsic> {
    if stages == 1 && from == "flick:rt" && matches!(bind, "hashMapSize" | "hashSetSize") {
        Some(HamtIntrinsic::Size)
    } else {
        None
    }
}

pub(super) fn hamt_collect(b: &ExprBuilder, mode: i32, coll: Expr) -> Expr {
    b.app2(rt(b, "Hamt.Collect"), b.int(mode), coll)
}

pub(super) fn witness_con() -> flick_ir::Constructor {
    ExprBuilder::con("EqHash", "EqHash", "$Witness", 2)
}

pub(super) fn prim_witness_con() -> flick_ir::Constructor {
    ExprBuilder::con("EqHash", "EqHash", "$PrimWitness", 2)
}

pub(super) fn map_con() -> flick_ir::Constructor {
    ExprBuilder::con("HashMap", "HashMap", "$Map", 3)
}

pub(super) fn witness_from_dict(b: &ExprBuilder, dict_local: &str) -> Expr {
    let eq_fn = b.at(ExprKind::Method {
        dict: Dict::Super {
            dict: Box::new(Dict::Field(b.name(dict_local))),
            class: "Eq".into(),
        },
        name: "eq".into(),
        type_args: Vec::new(),
    });
    let hash_fn = b.at(ExprKind::Method {
        dict: Dict::Field(b.name(dict_local)),
        name: "hash".into(),
        type_args: Vec::new(),
    });
    b.block(
        vec![b.let_("eq", eq_fn), b.let_("hf", hash_fn)],
        b.if_(
            b.app(rt(b, "Hamt.IsPrimDict"), b.loc(dict_local)),
            b.app2(
                b.at(ExprKind::Con(prim_witness_con())),
                b.loc("eq"),
                b.loc("hf"),
            ),
            b.app2(b.at(ExprKind::Con(witness_con())), b.loc("eq"), b.loc("hf")),
        ),
    )
}

pub(super) fn make_map(b: &ExprBuilder, w: Expr, root: Expr, size: Expr) -> Expr {
    b.app3(b.at(ExprKind::Con(map_con())), w, root, size)
}

pub(super) fn map_prim_pat() -> Pat {
    Pat::Con(
        map_con(),
        vec![
            Pat::Con(prim_witness_con(), vec![Pat::Wild, Pat::Wild]),
            Pat::Wild,
            Pat::Wild,
        ],
    )
}

pub(super) fn map_witness_pat(b: &ExprBuilder, w: &str, root: &str, size: &str) -> Pat {
    Pat::Con(
        map_con(),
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

pub(super) fn unwrap_witness(b: &ExprBuilder, w: Expr, eq: &str, hf: &str, body: Expr) -> Expr {
    let bind = |n: &str| {
        if n == "_" {
            Pat::Wild
        } else {
            Pat::Bind(b.name(n))
        }
    };
    b.match_(
        w,
        vec![
            arm(
                Pat::Con(witness_con(), vec![bind(eq), bind(hf)]),
                body.clone(),
            ),
            arm(Pat::Con(prim_witness_con(), vec![bind(eq), bind(hf)]), body),
        ],
    )
}

fn hash_set_or_shared(b: &ExprBuilder, from: &str, bind: &str, stages: usize) -> Option<Expr> {
    if let Some(expr) = shared_collection_template(b, from, bind, stages) {
        return Some(expr);
    }
    super::std_hash_set::plain_template(b, from, bind, stages)
}

fn hash_map_template(b: &ExprBuilder, from: &str, bind: &str, stages: usize) -> Option<Expr> {
    if let Some(expr) = shared_collection_template(b, from, bind, stages) {
        return Some(expr);
    }
    if let Some(expr) = hash_map_plain(b, from, bind, stages) {
        return Some(expr);
    }
    if let Some(expr) = hash_map_lookup(b, from, bind, stages) {
        return Some(expr);
    }
    super::std_hash_map_ops::template(b, from, bind, stages)
}

fn shared_collection_template(
    b: &ExprBuilder,
    from: &str,
    bind: &str,
    stages: usize,
) -> Option<Expr> {
    match (from, bind, stages) {
        ("flick:HashMap" | "flick:HashSet", "flickIsEmpty", 1) => Some(b.lam(
            &["m"],
            b.bin(BinOp::Eq, b.app(rt(b, "Hamt.Size"), b.loc("m")), b.int(0)),
        )),
        ("flick:rt", "hashMapToList", 1) => Some(b.lam(&["m"], hamt_collect(b, 0, b.loc("m")))),
        ("flick:HashMap", "flickKeys", 1) | ("flick:rt", "hashSetToList", 1) => {
            Some(b.lam(&["m"], hamt_collect(b, 1, b.loc("m"))))
        }
        ("flick:HashMap", "flickValues", 1) => Some(b.lam(&["m"], hamt_collect(b, 2, b.loc("m")))),
        _ => None,
    }
}

fn map_insert_template(b: &ExprBuilder) -> Expr {
    b.lam(
        &["k", "v", "m"],
        b.match_(
            b.loc("m"),
            vec![
                arm(
                    map_prim_pat(),
                    b.app3(rt(b, "Hamt.PrimInsert"), b.loc("k"), b.loc("v"), b.loc("m")),
                ),
                arm(
                    map_witness_pat(b, "w", "root", "size"),
                    unwrap_witness(
                        b,
                        b.loc("w"),
                        "eq",
                        "hf",
                        bucket_insert(
                            b,
                            &map_con(),
                            false,
                            b.loc("m"),
                            &b.loc("w"),
                            &b.loc("root"),
                            b.loc("size"),
                            b.loc("eq"),
                            b.app(b.loc("hf"), b.loc("k")),
                            b.loc("k"),
                            b.loc("v"),
                        ),
                    ),
                ),
            ],
        ),
    )
}

fn map_remove_template(b: &ExprBuilder) -> Expr {
    b.lam(
        &["k", "m"],
        b.match_(
            b.loc("m"),
            vec![
                arm(
                    map_prim_pat(),
                    b.app2(rt(b, "Hamt.PrimRemove"), b.loc("k"), b.loc("m")),
                ),
                arm(
                    map_witness_pat(b, "w", "root", "size"),
                    unwrap_witness(
                        b,
                        b.loc("w"),
                        "eq",
                        "hf",
                        bucket_remove(
                            b,
                            map_con(),
                            b.loc("m"),
                            b.loc("w"),
                            &b.loc("root"),
                            b.loc("size"),
                            b.loc("eq"),
                            b.app(b.loc("hf"), b.loc("k")),
                            b.loc("k"),
                        ),
                    ),
                ),
            ],
        ),
    )
}

fn hash_map_plain(b: &ExprBuilder, from: &str, bind: &str, stages: usize) -> Option<Expr> {
    match (from, bind, stages) {
        ("flick:rt", "eqHashWith", 3) => Some(b.lam(
            &["eq", "hf", "body"],
            b.app(
                b.loc("body"),
                b.app2(b.at(ExprKind::Con(witness_con())), b.loc("eq"), b.loc("hf")),
            ),
        )),
        ("flick:rt", "hashMapWith", 1) => {
            Some(b.lam(&["w"], make_map(b, b.loc("w"), b.unit(), b.int(0))))
        }
        ("flick:rt", "hashMapInsert", 3) => Some(map_insert_template(b)),
        ("flick:rt", "hashMapRemove", 2) => Some(map_remove_template(b)),
        ("flick:rt", "hashMapToSeq", 1) => Some(b.lam(
            &["m"],
            b.gen_lazy(b.each(
                "pair",
                hamt_collect(b, 0, b.loc("m")),
                b.yield_(b.loc("pair")),
            )),
        )),
        ("flick:HashMap", "flickModifyHash", 4) => Some(modify_hash(b, true)),
        ("flick:HashMap", "flickModifyAt", 3) => Some(modify_hash(b, false)),
        _ => None,
    }
}

fn modify_prim_arm(b: &ExprBuilder) -> Expr {
    b.match_(
        b.app(
            b.loc("f"),
            b.app2(rt(b, "Hamt.PrimGet"), b.loc("k"), b.loc("m")),
        ),
        vec![
            arm(
                b.some_pat("nv"),
                b.app3(
                    rt(b, "Hamt.PrimInsert"),
                    b.loc("k"),
                    b.loc("nv"),
                    b.loc("m"),
                ),
            ),
            arm(
                Pat::Wild,
                b.app2(rt(b, "Hamt.PrimRemove"), b.loc("k"), b.loc("m")),
            ),
        ],
    )
}

fn modify_hash(b: &ExprBuilder, explicit_hash: bool) -> Expr {
    let params: &[&str] = if explicit_hash {
        &["k", "h", "f", "m"]
    } else {
        &["k", "f", "m"]
    };
    let hf_bind = if explicit_hash { "_" } else { "hf" };
    let h_expr = if explicit_hash {
        b.loc("h")
    } else {
        b.app(b.loc("hf"), b.loc("k"))
    };
    let general_arm = unwrap_witness(
        b,
        b.loc("w"),
        "eq",
        hf_bind,
        b.block(
            vec![
                b.let_("kh", h_expr),
                b.let_(
                    "cur",
                    bucket_get(b, b.loc("root"), b.loc("eq"), b.loc("kh"), b.loc("k")),
                ),
            ],
            b.match_(
                b.app(b.loc("f"), b.loc("cur")),
                vec![
                    arm(
                        b.some_pat("nv"),
                        bucket_insert(
                            b,
                            &map_con(),
                            false,
                            b.loc("m"),
                            &b.loc("w"),
                            &b.loc("root"),
                            b.loc("size"),
                            b.loc("eq"),
                            b.loc("kh"),
                            b.loc("k"),
                            b.loc("nv"),
                        ),
                    ),
                    arm(
                        Pat::Wild,
                        bucket_remove(
                            b,
                            map_con(),
                            b.loc("m"),
                            b.loc("w"),
                            &b.loc("root"),
                            b.loc("size"),
                            b.loc("eq"),
                            b.loc("kh"),
                            b.loc("k"),
                        ),
                    ),
                ],
            ),
        ),
    );
    let mut arms = Vec::new();
    if !explicit_hash {
        arms.push(arm(map_prim_pat(), modify_prim_arm(b)));
    }
    arms.push(arm(map_witness_pat(b, "w", "root", "size"), general_arm));
    b.lam(params, b.match_(b.loc("m"), arms))
}

fn lookup_template(b: &ExprBuilder, explicit_hash: bool, is_get: bool) -> Expr {
    let params: &[&str] = if explicit_hash {
        &["k", "h", "m"]
    } else {
        &["k", "m"]
    };
    let hf_bind = if explicit_hash { "_" } else { "hf" };
    let kh = if explicit_hash {
        b.loc("h")
    } else {
        b.app(b.loc("hf"), b.loc("k"))
    };
    let bucket_call = if is_get {
        bucket_get(b, b.loc("root"), b.loc("eq"), kh, b.loc("k"))
    } else {
        bucket_has(b, b.loc("root"), b.loc("eq"), kh, b.loc("k"))
    };
    let mut arms = Vec::new();
    if !explicit_hash {
        let prim_name = if is_get {
            "Hamt.PrimGet"
        } else {
            "Hamt.PrimHas"
        };
        arms.push(arm(
            map_prim_pat(),
            b.app2(rt(b, prim_name), b.loc("k"), b.loc("m")),
        ));
    }
    arms.push(arm(
        map_witness_pat(b, "w", "root", "_"),
        unwrap_witness(b, b.loc("w"), "eq", hf_bind, bucket_call),
    ));
    b.lam(params, b.match_(b.loc("m"), arms))
}

fn hash_map_lookup(b: &ExprBuilder, from: &str, bind: &str, stages: usize) -> Option<Expr> {
    match (from, bind, stages) {
        ("flick:rt", "hashMapGet", 2) => Some(lookup_template(b, false, true)),
        ("flick:HashMap", "flickGetHash", 3) => Some(lookup_template(b, true, true)),
        ("flick:HashMap", "flickHas", 2) => Some(lookup_template(b, false, false)),
        ("flick:HashMap", "flickHasHash", 3) => Some(lookup_template(b, true, false)),
        _ => None,
    }
}
