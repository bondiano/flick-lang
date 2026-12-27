//! Synthetic `$transient.*` global lowering for VM transient collection sessions (`#2563`).
//!
//! Lowers `$transient.{hashmap,hashset,trie,hashring}_{begin,insert,remove,modify,add,freeze,abort}`
//! to `HamtIntrinsic` session primitives, handling both canonical primitive keys
//! (direct fast path) and custom `EqHash` witnesses (callback-based bucket scan
//! with edit-token in-place tree updates).

use flick_ir::BinOp;
use flick_ir::memory::HamtIntrinsic;

use super::expr_builder::{ExprBuilder, arm};
use super::std_hash_map::unwrap_witness;
use super::std_schema_rt::rt;
use super::{Code, Env, Expr, Global, Intrinsic, Lower, LowerError, Name, Pat, Span, Stmt};
use crate::source::FileId;

impl Lower<'_> {
    pub(super) fn synth_transient_global(
        &mut self,
        name: &Name,
        span: Option<Span>,
    ) -> Result<(), LowerError> {
        let span = span.unwrap_or_else(|| Span::new(FileId::new(0), 0, 0));
        let code = self.reserve(span)?;
        self.initializers.insert(name.clone(), code);
        self.program.globals.push(Global {
            name: name.clone(),
            initializer: code,
        });
        let mut block = Code::new(vec![]);
        let value = if let Some(op) = direct_session_intrinsic(&name.name) {
            self.intrinsic(Intrinsic::Hamt(op), false, vec![], &mut block, span)?
        } else {
            let b = ExprBuilder::new(span, "$tr");
            let expr =
                transient_helper_expr(&b, &name.name).ok_or_else(|| LowerError::UnknownGlobal {
                    name: name.clone(),
                    span: Some(span),
                })?;
            self.expr(&expr, &Env::new(), &mut block)?
        };
        self.finish(code, &block.finish(value))
    }
}

fn direct_session_intrinsic(name: &str) -> Option<HamtIntrinsic> {
    use HamtIntrinsic as H;
    Some(match name {
        "hashmap_begin" | "hashset_begin" => H::SessionBegin,
        "hashmap_freeze" | "hashset_freeze" => H::SessionFreeze,
        "hashmap_abort" | "hashset_abort" => H::SessionAbort,
        "trie_begin" => H::TrieSessionBegin,
        "trie_insert" => H::TrieSessionInsert,
        "trie_remove" => H::TrieSessionRemove,
        "trie_freeze" => H::TrieSessionFreeze,
        "trie_abort" => H::TrieSessionAbort,
        "hashring_begin" => H::HashRingSessionBegin,
        "hashring_freeze" => H::HashRingSessionFreeze,
        "hashring_abort" => H::HashRingSessionAbort,
        _ => return None,
    })
}

fn transient_helper_expr(b: &ExprBuilder, name: &str) -> Option<Expr> {
    match name {
        "hashmap_insert" => Some(hashmap_insert_expr(b)),
        "hashmap_remove" | "hashset_remove" => Some(hamt_remove_expr(b)),
        "hashmap_modify" => Some(hashmap_modify_expr(b)),
        "hashset_insert" => Some(hashset_insert_expr(b)),
        "trie_modify" => Some(trie_modify_expr(b)),
        "hashring_add" => Some(hashring_add_expr(b)),
        "hashring_remove" => Some(hashring_remove_expr(b)),
        _ => None,
    }
}

fn hashmap_insert_expr(b: &ExprBuilder) -> Expr {
    let custom = unwrap_witness(
        b,
        b.app(rt(b, "Hamt.SessionWitness"), b.loc("sess")),
        "eq",
        "hf",
        session_bucket_insert_replace(
            b,
            b.loc("sess"),
            b.loc("eq"),
            b.app(b.loc("hf"), b.loc("k")),
            b.loc("k"),
            b.loc("v"),
        ),
    );
    b.lam(
        &["k", "v", "sess"],
        b.if_(
            b.app(rt(b, "Hamt.SessionIsPrim"), b.loc("sess")),
            b.app3(
                rt(b, "Hamt.SessionPrimInsert"),
                b.loc("k"),
                b.loc("v"),
                b.loc("sess"),
            ),
            custom,
        ),
    )
}

fn hashset_insert_expr(b: &ExprBuilder) -> Expr {
    let custom = unwrap_witness(
        b,
        b.app(rt(b, "Hamt.SessionWitness"), b.loc("sess")),
        "eq",
        "hf",
        session_bucket_insert_keep(
            b,
            b.loc("sess"),
            b.loc("eq"),
            b.app(b.loc("hf"), b.loc("k")),
            b.loc("k"),
        ),
    );
    b.lam(
        &["k", "sess"],
        b.if_(
            b.app(rt(b, "Hamt.SessionIsPrim"), b.loc("sess")),
            b.app3(
                rt(b, "Hamt.SessionPrimInsert"),
                b.loc("k"),
                b.unit(),
                b.loc("sess"),
            ),
            custom,
        ),
    )
}

fn hamt_remove_expr(b: &ExprBuilder) -> Expr {
    let custom = unwrap_witness(
        b,
        b.app(rt(b, "Hamt.SessionWitness"), b.loc("sess")),
        "eq",
        "hf",
        session_bucket_remove(
            b,
            b.loc("sess"),
            b.loc("eq"),
            b.app(b.loc("hf"), b.loc("k")),
            b.loc("k"),
        ),
    );
    b.lam(
        &["k", "sess"],
        b.if_(
            b.app(rt(b, "Hamt.SessionIsPrim"), b.loc("sess")),
            b.app2(rt(b, "Hamt.SessionPrimRemove"), b.loc("k"), b.loc("sess")),
            custom,
        ),
    )
}

fn hashmap_modify_expr(b: &ExprBuilder) -> Expr {
    let prim_arm = b.match_(
        b.app2(rt(b, "Hamt.SessionPrimGet"), b.loc("k"), b.loc("sess")),
        vec![
            arm(
                b.some_pat("cur"),
                b.app3(
                    rt(b, "Hamt.SessionPrimInsert"),
                    b.loc("k"),
                    b.app(b.loc("f"), b.loc("cur")),
                    b.loc("sess"),
                ),
            ),
            arm(Pat::Wild, b.unit()),
        ],
    );
    let pair_pat = b.tup_pat(&["ek", "ev"]);
    let scan_and_replace = b.block(
        vec![
            b.var_decl("found", b.bool_(false)),
            b.let_(
                "nbkt",
                b.gen_strict(b.each(
                    "ent",
                    b.loc("bkt"),
                    b.match_(
                        b.loc("ent"),
                        vec![arm(
                            pair_pat,
                            b.if_(
                                b.bin(
                                    BinOp::And,
                                    b.not(b.var("found")),
                                    b.app2(b.loc("eq"), b.loc("ek"), b.loc("k")),
                                ),
                                b.block(
                                    vec![b.assign("found", b.bool_(true))],
                                    b.yield_(
                                        b.tuple(vec![b.loc("ek"), b.app(b.loc("f"), b.loc("ev"))]),
                                    ),
                                ),
                                b.yield_(b.tuple(vec![b.loc("ek"), b.loc("ev")])),
                            ),
                        )],
                    ),
                )),
            ),
        ],
        b.if_(
            b.var("found"),
            b.app4(
                rt(b, "Hamt.SessionSetBucket"),
                b.loc("mkh"),
                b.loc("nbkt"),
                b.int(0),
                b.loc("sess"),
            ),
            b.unit(),
        ),
    );
    let custom = unwrap_witness(
        b,
        b.app(rt(b, "Hamt.SessionWitness"), b.loc("sess")),
        "eq",
        "hf",
        b.block(
            vec![b.let_("mkh", b.app(b.loc("hf"), b.loc("k")))],
            b.match_(
                b.app2(
                    rt(b, "Hamt.SessionLookupBucket"),
                    b.loc("mkh"),
                    b.loc("sess"),
                ),
                vec![
                    arm(b.some_pat("bkt"), scan_and_replace),
                    arm(Pat::Wild, b.unit()),
                ],
            ),
        ),
    );
    b.lam(
        &["k", "f", "sess"],
        b.if_(
            b.app(rt(b, "Hamt.SessionIsPrim"), b.loc("sess")),
            prim_arm,
            custom,
        ),
    )
}

fn session_bucket_insert_replace(
    b: &ExprBuilder,
    sess: Expr,
    eq_fn: Expr,
    kh: Expr,
    k: Expr,
    v: Expr,
) -> Expr {
    let pair_pat = b.tup_pat(&["ek", "ev"]);
    let updated = b.gen_strict(b.block(
        vec![Stmt::Expr(b.each(
            "ent",
            b.loc("bkt"),
            b.match_(
                b.loc("ent"),
                vec![arm(
                    pair_pat,
                    b.if_(
                        b.bin(
                            BinOp::And,
                            b.not(b.var("found")),
                            b.app2(eq_fn, b.loc("ek"), k.clone()),
                        ),
                        b.block(
                            vec![b.assign("found", b.bool_(true))],
                            b.yield_(b.tuple(vec![k.clone(), v.clone()])),
                        ),
                        b.yield_(b.tuple(vec![b.loc("ek"), b.loc("ev")])),
                    ),
                )],
            ),
        ))],
        b.if_(
            b.var("found"),
            b.unit(),
            b.yield_(b.tuple(vec![k.clone(), v.clone()])),
        ),
    ));
    let on_bucket = b.block(
        vec![b.var_decl("found", b.bool_(false)), b.let_("nbkt", updated)],
        b.app4(
            rt(b, "Hamt.SessionSetBucket"),
            b.loc("bkh"),
            b.loc("nbkt"),
            b.if_(b.var("found"), b.int(0), b.int(1)),
            sess.clone(),
        ),
    );
    let fresh = b.app4(
        rt(b, "Hamt.SessionInsertFresh"),
        b.loc("bkh"),
        k,
        v,
        sess.clone(),
    );
    b.block(
        vec![b.let_("bkh", kh)],
        b.match_(
            b.app2(rt(b, "Hamt.SessionLookupBucket"), b.loc("bkh"), sess),
            vec![arm(b.some_pat("bkt"), on_bucket), arm(Pat::Wild, fresh)],
        ),
    )
}

fn session_bucket_insert_keep(b: &ExprBuilder, sess: Expr, eq_fn: Expr, kh: Expr, k: Expr) -> Expr {
    let pair_pat = b.tup_pat(&["ek", "ev"]);
    let on_bucket = b.block(
        vec![
            b.var_decl("present", b.bool_(false)),
            Stmt::Expr(b.for_ctrl(
                "$trsetchk",
                "ent",
                b.loc("bkt"),
                b.match_(
                    b.loc("ent"),
                    vec![arm(
                        pair_pat,
                        b.if_(
                            b.app2(eq_fn, b.loc("ek"), k.clone()),
                            b.block(
                                vec![b.assign("present", b.bool_(true))],
                                b.break_("$trsetchk", b.unit()),
                            ),
                            b.unit(),
                        ),
                    )],
                ),
            )),
        ],
        b.if_(
            b.var("present"),
            b.unit(),
            b.app4(
                rt(b, "Hamt.SessionSetBucket"),
                b.loc("bkh"),
                b.bin(
                    BinOp::ListConcat,
                    b.loc("bkt"),
                    b.list(vec![b.tuple(vec![k.clone(), b.unit()])]),
                ),
                b.int(1),
                sess.clone(),
            ),
        ),
    );
    let fresh = b.app4(
        rt(b, "Hamt.SessionInsertFresh"),
        b.loc("bkh"),
        k,
        b.unit(),
        sess.clone(),
    );
    b.block(
        vec![b.let_("bkh", kh)],
        b.match_(
            b.app2(rt(b, "Hamt.SessionLookupBucket"), b.loc("bkh"), sess),
            vec![arm(b.some_pat("bkt"), on_bucket), arm(Pat::Wild, fresh)],
        ),
    )
}

fn session_bucket_remove(b: &ExprBuilder, sess: Expr, eq_fn: Expr, kh: Expr, k: Expr) -> Expr {
    let pair_pat = b.tup_pat(&["ek", "ev"]);
    let rest = b.gen_strict(b.each(
        "ent",
        b.loc("bkt"),
        b.match_(
            b.loc("ent"),
            vec![arm(
                pair_pat,
                b.if_(
                    b.bin(
                        BinOp::And,
                        b.not(b.var("rem")),
                        b.app2(eq_fn, b.loc("ek"), k),
                    ),
                    b.assign_e("rem", b.bool_(true)),
                    b.yield_(b.tuple(vec![b.loc("ek"), b.loc("ev")])),
                ),
            )],
        ),
    ));
    let on_bucket = b.block(
        vec![b.var_decl("rem", b.bool_(false)), b.let_("rest", rest)],
        b.if_(
            b.var("rem"),
            b.app4(
                rt(b, "Hamt.SessionSetBucket"),
                b.loc("rkh"),
                b.loc("rest"),
                b.int(-1),
                sess.clone(),
            ),
            b.unit(),
        ),
    );
    b.block(
        vec![b.let_("rkh", kh)],
        b.match_(
            b.app2(rt(b, "Hamt.SessionLookupBucket"), b.loc("rkh"), sess),
            vec![arm(b.some_pat("bkt"), on_bucket), arm(Pat::Wild, b.unit())],
        ),
    )
}

fn trie_modify_expr(b: &ExprBuilder) -> Expr {
    b.lam(
        &["k", "f", "sess"],
        b.match_(
            b.app2(rt(b, "Hamt.TrieSessionGet"), b.loc("k"), b.loc("sess")),
            vec![
                arm(
                    b.some_pat("cur"),
                    b.app3(
                        rt(b, "Hamt.TrieSessionInsert"),
                        b.loc("k"),
                        b.app(b.loc("f"), b.loc("cur")),
                        b.loc("sess"),
                    ),
                ),
                arm(Pat::Wild, b.unit()),
            ],
        ),
    )
}

fn hashring_add_expr(b: &ExprBuilder) -> Expr {
    b.lam(
        &["opts", "node", "sess"],
        b.block(
            vec![
                b.let_("kf", b.app(rt(b, "Hamt.HashRingSessionKey"), b.loc("sess"))),
                b.let_("nm", b.app(b.loc("kf"), b.loc("node"))),
            ],
            b.app4(
                rt(b, "Hamt.HashRingSessionAdd"),
                b.loc("opts"),
                b.loc("node"),
                b.loc("nm"),
                b.loc("sess"),
            ),
        ),
    )
}

fn hashring_remove_expr(b: &ExprBuilder) -> Expr {
    b.lam(
        &["node", "sess"],
        b.block(
            vec![
                b.let_("kf", b.app(rt(b, "Hamt.HashRingSessionKey"), b.loc("sess"))),
                b.let_("nm", b.app(b.loc("kf"), b.loc("node"))),
            ],
            b.app2(
                rt(b, "Hamt.HashRingSessionRemove"),
                b.loc("nm"),
                b.loc("sess"),
            ),
        ),
    )
}
