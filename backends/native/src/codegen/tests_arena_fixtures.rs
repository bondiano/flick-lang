//! Flick IR fixtures for `#2564` bounded auto-arena native acceptance tests
//! and A/B benchmarks (recursive JSON-like parse AST, loop-local request batch,
//! small slice promotion, mixed RC-child finalization, and spike recovery).

use std::slice;

use flick_ir::{
    Adapter, Arith, Arm, BinOp, Binding, Constructor, ConstructorDecl, Expr, ExprKind, Foreign,
    ForeignMode, HostExport, IrType, Item, ItemKind, Lit, Num, Pat, Program, Rep, Stmt, TypeDecl,
    TypeRef,
};

use super::tests_fixtures::{
    app, bin, bool_ty, expr, fun_ty, global, int_lit, int_ty, local, make_module, make_program,
    param, s, str_ty, value_item,
};

fn jval_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Parse".into(),
        name: "JVal".into(),
        args: Vec::new(),
    })
}

fn str_lit(v: &str) -> Expr {
    expr(ExprKind::Lit(Lit::String(v.into())), str_ty())
}

fn concat(l: Expr, r: Expr) -> Expr {
    bin(BinOp::Concat, l, r, str_ty())
}

fn add_i(l: Expr, r: Expr) -> Expr {
    bin(BinOp::Arith(Arith::Add, Num::Int), l, r, int_ty())
}

fn var_i(name: &str) -> Expr {
    expr(ExprKind::Var(name.into()), int_ty())
}

fn loc_s(name: &str) -> Expr {
    local(name, str_ty())
}

fn loc_j(name: &str) -> Expr {
    local(name, jval_ty())
}

fn score_call(score_ty: &TypeRef, arg: Expr) -> Expr {
    app(
        global("Parse", "score_tree", score_ty.clone()),
        arg,
        int_ty(),
    )
}

fn let_s(name: &str, ty: TypeRef, value: Expr) -> Stmt {
    Stmt::let_typed(Pat::Bind(name.into()), vec![(name.into(), ty)], value)
}

fn counted_loop_fn(
    name: &str,
    params: Vec<flick_ir::Param>,
    ty: TypeRef,
    limit_param: &str,
    body_stmts: Vec<Stmt>,
) -> Item {
    let (i, b) = (int_ty(), bool_ty());
    let iter_body = expr(
        ExprKind::Block(
            body_stmts,
            Box::new(expr(ExprKind::Lit(Lit::Unit), i.clone())),
        ),
        i.clone(),
    );
    let body = expr(
        ExprKind::Block(
            vec![
                Stmt::var("i".into(), Some(i.clone()), int_lit(0)),
                Stmt::var("acc".into(), Some(i.clone()), int_lit(0)),
                Stmt::Expr(expr(
                    ExprKind::Loop {
                        condition: Box::new(bin(
                            BinOp::Lt,
                            var_i("i"),
                            local(limit_param, i.clone()),
                            b,
                        )),
                        body: Box::new(iter_body),
                    },
                    i.clone(),
                )),
            ],
            Box::new(var_i("acc")),
        ),
        i,
    );
    value_item(
        name,
        ty.clone(),
        expr(
            ExprKind::Lambda {
                params,
                body: Box::new(body),
            },
            ty,
        ),
    )
}

fn foreign_item(name: &str, fmod: &str, fname: &str, arity: usize, ty: TypeRef) -> Item {
    Item {
        kind: ItemKind::Foreign(Foreign {
            name: name.into(),
            source_name: None,
            mode: ForeignMode::Pure,
            binding: Binding::Module {
                from: fmod.into(),
                name: fname.into(),
            },
            stages: vec![false; arity],
            dicts: 0,
            arity,
            adapter: Adapter::default(),
            catch: None,
            type_params: Vec::new(),
            ty: Some(ty),
        }),
        span: s(),
    }
}

fn jleaf_ctor() -> Constructor {
    Constructor {
        module: "Parse".into(),
        ty: "JVal".into(),
        name: "JLeaf".into(),
        arity: 2,
        rep: Rep::Tagged,
        dicts: 0,
        fields: vec![int_ty(), str_ty()],
        type_args: Vec::new(),
    }
}

fn jpair_ctor() -> Constructor {
    Constructor {
        module: "Parse".into(),
        ty: "JVal".into(),
        name: "JPair".into(),
        arity: 3,
        rep: Rep::Tagged,
        dicts: 0,
        fields: vec![str_ty(), jval_ty(), jval_ty()],
        type_args: Vec::new(),
    }
}

fn mk_jleaf(n: Expr, txt: Expr) -> Expr {
    let j = jval_ty();
    let head = expr(
        ExprKind::Con(jleaf_ctor()),
        fun_ty(&[int_ty(), str_ty()], j.clone()),
    );
    app(app(head, n, fun_ty(&[str_ty()], j.clone())), txt, j)
}

fn mk_jpair(key: Expr, left: Expr, right: Expr) -> Expr {
    let j = jval_ty();
    let head = expr(
        ExprKind::Con(jpair_ctor()),
        fun_ty(&[str_ty(), j.clone(), j.clone()], j.clone()),
    );
    app(
        app(
            app(head, key, fun_ty(&[j.clone(), j.clone()], j.clone())),
            left,
            fun_ty(slice::from_ref(&j), j.clone()),
        ),
        right,
        j,
    )
}

fn str_len(arg: Expr) -> Expr {
    let i = int_ty();
    app(
        global("String", "length", fun_ty(&[str_ty()], i.clone())),
        arg,
        i,
    )
}

fn str_slice(src: Expr, start: Expr, end: Expr) -> Expr {
    let i = int_ty();
    let st = str_ty();
    let fn_ty = fun_ty(&[i.clone(), i.clone(), st.clone()], st.clone());
    app(
        app(
            app(
                global("String", "slice", fn_ty),
                start,
                fun_ty(&[i, st.clone()], st.clone()),
            ),
            end,
            fun_ty(slice::from_ref(&st), st.clone()),
        ),
        src,
        st,
    )
}

fn int_to_str(arg: Expr) -> Expr {
    let st = str_ty();
    app(
        global("Int", "to_string", fun_ty(&[int_ty()], st.clone())),
        arg,
        st,
    )
}

fn ctor_decl(name: &str, fields: Vec<TypeRef>) -> ConstructorDecl {
    ConstructorDecl {
        name: name.into(),
        rep: Rep::Tagged,
        type_params: Vec::new(),
        existentials: Vec::new(),
        constraints: Vec::new(),
        fields,
        record: None,
        record_written_order: None,
        result_args: None,
    }
}

fn jval_decl() -> TypeDecl {
    TypeDecl {
        name: "JVal".into(),
        params: Vec::new(),
        error: false,
        constructors: vec![
            ctor_decl("JLeaf", vec![int_ty(), str_ty()]),
            ctor_decl("JPair", vec![str_ty(), jval_ty(), jval_ty()]),
        ],
        alias: None,
        foreign_forms: Vec::new(),
    }
}

fn std_modules() -> Vec<flick_ir::Module> {
    let i = int_ty();
    let st = str_ty();
    vec![
        make_module(
            "String",
            vec![
                foreign_item(
                    "length",
                    "flick:String",
                    "length",
                    1,
                    fun_ty(slice::from_ref(&st), i.clone()),
                ),
                foreign_item(
                    "slice",
                    "flick:String",
                    "flickSlice",
                    3,
                    fun_ty(&[i.clone(), i.clone(), st.clone()], st.clone()),
                ),
            ],
            Vec::new(),
            Vec::new(),
        ),
        make_module(
            "Int",
            vec![foreign_item(
                "to_string",
                "Int",
                "to_string",
                1,
                fun_ty(slice::from_ref(&i), st),
            )],
            Vec::new(),
            Vec::new(),
        ),
    ]
}

fn build_score_tree(score_ty: &TypeRef) -> Item {
    let (i, st, j) = (int_ty(), str_ty(), jval_ty());
    let call_score = |e| {
        app(
            global("Parse", "score_tree", score_ty.clone()),
            e,
            i.clone(),
        )
    };
    value_item(
        "score_tree",
        score_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("v", j.clone())],
                body: Box::new(expr(
                    ExprKind::Match(
                        Box::new(local("v", j.clone())),
                        vec![
                            Arm {
                                pat: Pat::Con(
                                    jleaf_ctor(),
                                    vec![Pat::Bind("n".into()), Pat::Bind("t".into())],
                                ),
                                binder_types: vec![
                                    ("n".into(), i.clone()),
                                    ("t".into(), st.clone()),
                                ],
                                guard: None,
                                body: add_i(local("n", i.clone()), str_len(local("t", st.clone()))),
                            },
                            Arm {
                                pat: Pat::Con(
                                    jpair_ctor(),
                                    vec![
                                        Pat::Bind("k".into()),
                                        Pat::Bind("l".into()),
                                        Pat::Bind("r".into()),
                                    ],
                                ),
                                binder_types: vec![
                                    ("k".into(), st.clone()),
                                    ("l".into(), j.clone()),
                                    ("r".into(), j.clone()),
                                ],
                                guard: None,
                                body: add_i(
                                    add_i(
                                        str_len(local("k", st)),
                                        call_score(local("l", j.clone())),
                                    ),
                                    call_score(local("r", j)),
                                ),
                            },
                        ],
                    ),
                    i,
                )),
            },
            score_ty.clone(),
        ),
    )
}

fn build_parse_batch(score_ty: &TypeRef) -> Item {
    let (i, st, j) = (int_ty(), str_ty(), jval_ty());
    let stmts = vec![
        let_s("id_s", st.clone(), int_to_str(var_i("i"))),
        let_s(
            "raw",
            st.clone(),
            concat(
                concat(str_lit("{\"req\":"), loc_s("id_s")),
                str_lit(",\"op\":\"parse\"}"),
            ),
        ),
        let_s(
            "tok",
            st.clone(),
            str_slice(loc_s("raw"), int_lit(2), int_lit(5)),
        ),
        let_s("l1", j.clone(), mk_jleaf(var_i("i"), loc_s("raw"))),
        let_s("l2", j.clone(), mk_jleaf(int_lit(7), loc_s("tok"))),
        let_s(
            "ast",
            j,
            mk_jpair(str_lit("root"), loc_j("l1"), loc_j("l2")),
        ),
        let_s("sc", i.clone(), score_call(score_ty, loc_j("ast"))),
        Stmt::Assign("acc".into(), add_i(var_i("acc"), local("sc", i.clone()))),
        Stmt::Assign("i".into(), add_i(var_i("i"), int_lit(1))),
    ];
    let ty = fun_ty(slice::from_ref(&i), i.clone());
    counted_loop_fn("parse_batch", vec![param("n", i)], ty, "n", stmts)
}

fn build_parse_with_spike(score_ty: &TypeRef, big_seed: &str) -> Item {
    let (i, b, st, j) = (int_ty(), bool_ty(), str_ty(), jval_ty());
    let mut spike_stmts = vec![let_s(
        "b0",
        st.clone(),
        concat(str_lit(big_seed), str_lit(big_seed)),
    )];
    for step in 1..=11 {
        let prev = format!("b{}", step - 1);
        spike_stmts.push(let_s(
            &format!("b{step}"),
            st.clone(),
            concat(loc_s(&prev), loc_s(&prev)),
        ));
    }
    let spike_br = expr(
        ExprKind::Block(spike_stmts, Box::new(str_len(loc_s("b11")))),
        i.clone(),
    );
    let small_br = expr(
        ExprKind::Block(
            vec![
                let_s("sm", st, concat(str_lit("req:"), int_to_str(var_i("i")))),
                let_s("nd", j, mk_jleaf(int_lit(1), loc_s("sm"))),
            ],
            Box::new(score_call(score_ty, loc_j("nd"))),
        ),
        i.clone(),
    );
    let cond = bin(BinOp::Eq, var_i("i"), local("spike_at", i.clone()), b);
    let stmts = vec![
        let_s(
            "delta",
            i.clone(),
            expr(
                ExprKind::If(Box::new(cond), Box::new(spike_br), Box::new(small_br)),
                i.clone(),
            ),
        ),
        Stmt::Assign("acc".into(), add_i(var_i("acc"), local("delta", i.clone()))),
        Stmt::Assign("i".into(), add_i(var_i("i"), int_lit(1))),
    ];
    let ty = fun_ty(&[i.clone(), i.clone()], i.clone());
    counted_loop_fn(
        "parse_with_spike",
        vec![param("n", i.clone()), param("spike_at", i)],
        ty,
        "n",
        stmts,
    )
}

fn build_extract_token(score_ty: &TypeRef, big_seed: &str) -> Item {
    let (i, st, j) = (int_ty(), str_ty(), jval_ty());
    let ty = fun_ty(slice::from_ref(&i), st.clone());
    let body = expr(
        ExprKind::Block(
            vec![
                let_s(
                    "s0",
                    st.clone(),
                    concat(str_lit(big_seed), str_lit(big_seed)),
                ),
                let_s("s1", st.clone(), concat(loc_s("s0"), loc_s("s0"))),
                let_s("s2", st.clone(), concat(loc_s("s1"), loc_s("s1"))),
                let_s("n1", j, mk_jleaf(local("seed", i.clone()), loc_s("s2"))),
                let_s("_chk", i.clone(), score_call(score_ty, loc_j("n1"))),
            ],
            Box::new(str_slice(loc_s("s2"), int_lit(0), int_lit(6))),
        ),
        st,
    );
    value_item(
        "parse_extract_token",
        ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("seed", i)],
                body: Box::new(body),
            },
            ty,
        ),
    )
}

fn build_mixed_child(score_ty: &TypeRef) -> Item {
    let (i, st, j) = (int_ty(), str_ty(), jval_ty());
    let ty = fun_ty(slice::from_ref(&st), i.clone());
    let body = expr(
        ExprKind::Block(
            vec![
                let_s("tmp", st.clone(), concat(str_lit("hdr:"), str_lit("ok"))),
                let_s("l1", j.clone(), mk_jleaf(int_lit(10), loc_s("tmp"))),
                let_s("l2", j.clone(), mk_jleaf(int_lit(20), loc_s("caller_tag"))),
                let_s(
                    "root",
                    j,
                    mk_jpair(loc_s("caller_tag"), loc_j("l1"), loc_j("l2")),
                ),
            ],
            Box::new(score_call(score_ty, loc_j("root"))),
        ),
        i,
    );
    value_item(
        "parse_mixed_child",
        ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("caller_tag", st)],
                body: Box::new(body),
            },
            ty,
        ),
    )
}

/// Builds the full request/JSON-like parser benchmark & acceptance suite.
pub(super) fn build_request_parser_program() -> Program {
    let score_ty = fun_ty(slice::from_ref(&jval_ty()), int_ty());
    let big_seed = "TOKEN_0123456789abcdef0123456789abcdef0123456789abcdef0123456789";

    let host = [
        "parse_batch",
        "parse_extract_token",
        "parse_mixed_child",
        "parse_with_spike",
    ]
    .into_iter()
    .map(|name| HostExport {
        name: name.into(),
        export_name: name.into(),
        span: s(),
    })
    .collect();

    let mut mods = std_modules();
    mods.push(make_module(
        "Parse",
        vec![
            build_score_tree(&score_ty),
            build_parse_batch(&score_ty),
            build_extract_token(&score_ty, big_seed),
            build_mixed_child(&score_ty),
            build_parse_with_spike(&score_ty, big_seed),
        ],
        vec![jval_decl()],
        host,
    ));
    make_program(mods)
}

/// Builds a pure scalar program to verify zero arena codegen/link overhead.
pub(super) fn build_pure_scalar_program() -> Program {
    let i = int_ty();
    let ty = fun_ty(&[i.clone(), i.clone()], i.clone());
    let add = value_item(
        "scalar_add",
        ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("a", i.clone()), param("b", i.clone())],
                body: Box::new(add_i(local("a", i.clone()), local("b", i.clone()))),
            },
            ty,
        ),
    );
    make_program(vec![make_module(
        "ScalarOnly",
        vec![add],
        Vec::new(),
        vec![HostExport {
            name: "scalar_add".into(),
            export_name: "scalar_add".into(),
            span: s(),
        }],
    )])
}
