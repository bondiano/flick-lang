//! Unit tests for target-neutral transient-session IR materialization (`#2563`).

use std::collections::BTreeMap;

use crate::Known;
use crate::ir::{
    Exports, Expr, ExprKind, FileId, Initialization, Item, ItemKind, Lit, Module, Param, Pat, Span,
    Stage, Stmt,
};

use super::session::{SessionMarker, SessionOp, TRANSIENT_MODULE};
use super::{CollectionKind, TransientCaps, materialize_expr, materialize_module};

fn s() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

fn lit_int(n: i32) -> Expr {
    Expr::new(ExprKind::Lit(Lit::Int(n)), s())
}

fn local(name: &str) -> Expr {
    Expr::new(ExprKind::Local(name.to_owned()), s())
}

fn var(name: &str) -> Expr {
    Expr::new(ExprKind::Var(name.to_owned()), s())
}

fn glob(module: &str, name: &str) -> Expr {
    Expr::new(
        ExprKind::Global {
            module: module.to_owned(),
            name: name.to_owned(),
            type_args: Vec::new(),
        },
        s(),
    )
}

fn app(func: Expr, arg: Expr) -> Expr {
    Expr::new(
        ExprKind::App {
            func: Box::new(func),
            arg: Box::new(arg),
            stage: Stage::Pure,
            arg_first: false,
        },
        s(),
    )
}

fn pipe(arg: Expr, func: Expr) -> Expr {
    Expr::new(
        ExprKind::App {
            func: Box::new(func),
            arg: Box::new(arg),
            stage: Stage::Pure,
            arg_first: true,
        },
        s(),
    )
}

fn param(name: &str) -> Param {
    Param {
        pat: Pat::Bind(name.to_owned()),
        stage: Stage::Pure,
        ty: None,
        binder_types: Vec::new(),
    }
}

fn collect_markers(e: &Expr, out: &mut Vec<SessionMarker>) {
    if let ExprKind::Global { module, name, .. } = &e.kind
        && let Some(m) = SessionMarker::parse(module, name)
    {
        out.push(m);
    }
    e.each_child(&mut |c| collect_markers(c, out));
}

#[test]
fn marker_roundtrip_all_collections() {
    for coll in [
        CollectionKind::HashMap,
        CollectionKind::HashSet,
        CollectionKind::Trie,
        CollectionKind::HashRing,
    ] {
        for op in [
            SessionOp::BeginSession,
            SessionOp::FreezeSession,
            SessionOp::AbortSession,
        ] {
            let m = SessionMarker {
                collection: coll,
                op,
            };
            assert_eq!(SessionMarker::parse(TRANSIENT_MODULE, m.symbol()), Some(m));
        }
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "verifies fold, pipeline, tail-loop, and let-mut materialization across all 4 collections"
)]
fn materializes_fold_left_pipeline_let_mut_and_tail_loop() {
    let lang = Known::of(&[]);
    let mut fresh = 0usize;

    let fold_left = app(
        app(
            app(
                glob("List", "fold_left"),
                Expr::new(
                    ExprKind::Lambda {
                        params: vec![param("acc"), param("x")],
                        body: Box::new(app(
                            app(app(glob("HashMap", "insert"), local("x")), lit_int(1)),
                            local("acc"),
                        )),
                    },
                    s(),
                ),
            ),
            glob("HashMap", "empty"),
        ),
        local("xs"),
    );
    let (rewritten, stats) = materialize_expr(
        &fold_left,
        "App.Main",
        Some("build"),
        &[],
        &lang,
        TransientCaps::ALL_VM,
        &mut fresh,
    )
    .expect("fold_left must materialize");
    assert_eq!(stats.fold_left_sessions, 1);
    let mut markers = Vec::new();
    collect_markers(&rewritten, &mut markers);
    assert_eq!(
        markers,
        vec![
            SessionMarker::begin(CollectionKind::HashMap),
            SessionMarker {
                collection: CollectionKind::HashMap,
                op: SessionOp::InsertMut,
            },
            SessionMarker::freeze(CollectionKind::HashMap),
        ]
    );

    // Piped HashSet chain.
    let hs_pipe = pipe(
        pipe(
            glob("HashSet", "empty"),
            app(glob("HashSet", "insert"), lit_int(10)),
        ),
        app(glob("HashSet", "remove"), lit_int(10)),
    );
    let (hs_rw, hs_stats) = materialize_expr(
        &hs_pipe,
        "App.Main",
        None,
        &[],
        &lang,
        TransientCaps::ALL_NATIVE,
        &mut fresh,
    )
    .expect("hashset pipeline must materialize");
    assert_eq!(hs_stats.pipeline_sessions, 1);
    let mut hs_markers = Vec::new();
    collect_markers(&hs_rw, &mut hs_markers);
    assert_eq!(
        hs_markers,
        vec![
            SessionMarker::begin(CollectionKind::HashSet),
            SessionMarker {
                collection: CollectionKind::HashSet,
                op: SessionOp::InsertMut,
            },
            SessionMarker {
                collection: CollectionKind::HashSet,
                op: SessionOp::RemoveMut,
            },
            SessionMarker::freeze(CollectionKind::HashSet),
        ]
    );

    // Self-tail loop on Trie.
    let tail_fn = Expr::new(
        ExprKind::Lambda {
            params: vec![param("n"), param("acc")],
            body: Box::new(Expr::new(
                ExprKind::If(
                    Box::new(Expr::new(ExprKind::Lit(Lit::Bool(false)), s())),
                    Box::new(local("acc")),
                    Box::new(app(
                        app(glob("App.Main", "fill_trie"), local("n")),
                        app(
                            app(app(glob("Trie", "insert"), local("n")), lit_int(7)),
                            local("acc"),
                        ),
                    )),
                ),
                s(),
            )),
        },
        s(),
    );
    let mut module = Module {
        name: "App.Main".to_owned(),
        items: vec![Item {
            kind: ItemKind::Value {
                name: "fill_trie".to_owned(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: None,
                inline: None,
                optimize: None,
                body: tail_fn,
            },
            span: s(),
        }],
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
        builtin: false,
    };
    let res = materialize_module(&mut module, &[], &lang, TransientCaps::ALL_VM, &mut fresh);
    assert!(res.changed);
    assert_eq!(res.stats.tail_loop_sessions, 1);
    let ItemKind::Value { body, .. } = &module.items[0].kind else {
        unreachable!();
    };
    let mut t_markers = Vec::new();
    collect_markers(body, &mut t_markers);
    assert!(t_markers.contains(&SessionMarker::begin(CollectionKind::Trie)));
    assert!(t_markers.contains(&SessionMarker::freeze(CollectionKind::Trie)));

    // Fused let-mut loop on HashRing.
    let hr_block = Expr::new(
        ExprKind::Block(
            vec![
                Stmt::Var {
                    name: "ring".to_owned(),
                    ty: None,
                    value: glob("HashRing", "empty"),
                },
                Stmt::Assign(
                    "ring".to_owned(),
                    app(
                        app(app(glob("HashRing", "add"), lit_int(1)), lit_int(2)),
                        var("ring"),
                    ),
                ),
                Stmt::Assign(
                    "ring".to_owned(),
                    app(app(glob("HashRing", "remove"), lit_int(2)), var("ring")),
                ),
            ],
            Box::new(var("ring")),
        ),
        s(),
    );
    let (ring_rw, ring_stats) = materialize_expr(
        &hr_block,
        "App.Main",
        None,
        &[],
        &lang,
        TransientCaps::ALL_VM,
        &mut fresh,
    )
    .expect("hashring let-mut must materialize");
    assert_eq!(ring_stats.let_mut_sessions, 1);
    let mut ring_markers = Vec::new();
    collect_markers(&ring_rw, &mut ring_markers);
    assert_eq!(
        ring_markers,
        vec![
            SessionMarker::begin(CollectionKind::HashRing),
            SessionMarker {
                collection: CollectionKind::HashRing,
                op: SessionOp::AddMut,
            },
            SessionMarker {
                collection: CollectionKind::HashRing,
                op: SessionOp::RemoveMut,
            },
            SessionMarker::freeze(CollectionKind::HashRing),
        ]
    );
}

#[test]
fn declines_nested_record_alias_and_escaping_closure() {
    let lang = Known::of(&[]);
    let mut fresh = 0usize;

    // Intermediate version stored inside a nested record -> MUST NOT materialize!
    let nested_rec = Expr::new(
        ExprKind::Block(
            vec![
                Stmt::Let {
                    pat: Pat::Bind("m1".to_owned()),
                    binder_types: Vec::new(),
                    value: app(
                        app(app(glob("HashMap", "insert"), lit_int(1)), lit_int(10)),
                        local("m0"),
                    ),
                },
                Stmt::Let {
                    pat: Pat::Bind("snap".to_owned()),
                    binder_types: Vec::new(),
                    value: Expr::new(
                        ExprKind::Record(vec![(
                            "inner".to_owned(),
                            Expr::new(ExprKind::Record(vec![("m".to_owned(), local("m1"))]), s()),
                        )]),
                        s(),
                    ),
                },
                Stmt::Let {
                    pat: Pat::Bind("m2".to_owned()),
                    binder_types: Vec::new(),
                    value: app(
                        app(app(glob("HashMap", "insert"), lit_int(2)), lit_int(20)),
                        local("m1"),
                    ),
                },
            ],
            Box::new(Expr::new(
                ExprKind::Tuple(vec![local("snap"), local("m2")]),
                s(),
            )),
        ),
        s(),
    );
    assert!(
        materialize_expr(
            &nested_rec,
            "App.Main",
            None,
            &[],
            &lang,
            TransientCaps::ALL_VM,
            &mut fresh,
        )
        .is_none(),
        "nested record alias of intermediate map must decline transient materialization"
    );
}
