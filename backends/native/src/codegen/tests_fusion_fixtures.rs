//! Shared IR fixture builders for LLVM native pipeline fusion tests (`#2561`).

use std::slice;

use flick_ir::{
    Adapter, Arith, BinOp, Binding, Expr, ExprKind, Foreign, ForeignMode, HostExport, IrType, Item,
    ItemKind, LangItem, Lit, Namespace, Num, Pat, Stage, Stmt, TypeRef,
};

use super::tests_fixtures::{
    app, bin, bool_ty, expr, fun_ty, global, int_lit, int_ty, local, make_module, make_program,
    param, s, str_ty, value_item,
};

fn named(m: &str, n: &str, args: Vec<TypeRef>) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: m.into(),
        name: n.into(),
        args,
    })
}

fn foreign_item(
    name: &str,
    mode: ForeignMode,
    fmod: &str,
    fname: &str,
    arity: usize,
    ty: TypeRef,
) -> Item {
    Item {
        kind: ItemKind::Foreign(Foreign {
            name: name.into(),
            source_name: None,
            mode,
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

fn sync_app(f: Expr, a: Expr, ty: TypeRef) -> Expr {
    expr(
        ExprKind::App {
            func: Box::new(f),
            arg: Box::new(a),
            stage: Stage::Sync,
            arg_first: false,
        },
        ty,
    )
}

fn call2(m: &str, n: &str, a: Expr, b: Expr, at: &TypeRef, bt: &TypeRef, rt: TypeRef) -> Expr {
    let fty = fun_ty(&[at.clone(), bt.clone()], rt.clone());
    let mty = fun_ty(slice::from_ref(bt), rt.clone());
    app(app(global(m, n, fty), a, mty), b, rt)
}

fn call3(
    module: &str,
    name: &str,
    arg0: Expr,
    arg1: Expr,
    arg2: Expr,
    tys: [&TypeRef; 3],
    rt: TypeRef,
) -> Expr {
    let fty = fun_ty(
        &[tys[0].clone(), tys[1].clone(), tys[2].clone()],
        rt.clone(),
    );
    let m1 = fun_ty(&[tys[1].clone(), tys[2].clone()], rt.clone());
    let m2 = fun_ty(slice::from_ref(tys[2]), rt.clone());
    app(
        app(app(global(module, name, fty), arg0, m1), arg1, m2),
        arg2,
        rt,
    )
}

pub(super) fn bytes_module(bt: &TypeRef, li: &TypeRef) -> flick_ir::Module {
    let i = int_ty();
    let st = str_ty();
    make_module(
        "Bytes",
        vec![
            foreign_item(
                "encode_utf8",
                ForeignMode::Pure,
                "flick:rt",
                "bytesEncodeUtf8",
                1,
                fun_ty(slice::from_ref(&st), bt.clone()),
            ),
            foreign_item(
                "length",
                ForeignMode::Pure,
                "flick:rt",
                "bytesLength",
                1,
                fun_ty(slice::from_ref(bt), i.clone()),
            ),
            foreign_item(
                "get_proven",
                ForeignMode::Pure,
                "flick:rt",
                "bytesAt",
                2,
                fun_ty(&[i, bt.clone()], int_ty()),
            ),
            foreign_item(
                "to_list",
                ForeignMode::Pure,
                "flick:rt",
                "bytesToList",
                1,
                fun_ty(slice::from_ref(bt), li.clone()),
            ),
        ],
        Vec::new(),
        Vec::new(),
    )
}

#[expect(
    clippy::too_many_lines,
    reason = "builds native IR fixture covering Bytes, OwnedArray, Seq, and List early-exit pipelines"
)]
pub(super) fn build_fusion_program() -> flick_ir::Program {
    let i = int_ty();
    let b = bool_ty();
    let u = named("Prelude", "Unit", Vec::new());
    let st = str_ty();
    let li = named("Prelude", "List", vec![i.clone()]);
    let bt = named("Bytes", "Bytes", Vec::new());
    let sq = named("Seq", "Seq", vec![i.clone()]);
    let sl = named(
        "OwnedArray.Core",
        "Slice",
        vec![named("$fuse-region", "s", Vec::new()), i.clone()],
    );
    let oa = named("OwnedArray.Core", "OwnedArray", vec![i.clone()]);
    let unary_int = fun_ty(slice::from_ref(&i), i.clone());
    let pred_int = fun_ty(slice::from_ref(&i), b.clone());
    let bin_int = fun_ty(&[i.clone(), i.clone()], i.clone());
    let s2b = fun_ty(slice::from_ref(&st), bt.clone());
    let b2l = fun_ty(slice::from_ref(&bt), li.clone());
    let oa_pair = TypeRef::new(IrType::Tuple(vec![sl.clone(), oa.clone()]));

    let bytes_mod = bytes_module(&bt, &li);
    let oa_mod = make_module(
        "OwnedArray.Core",
        vec![
            foreign_item(
                "raw_make",
                ForeignMode::Sync,
                "flick:rt",
                "ownedArrayMake",
                2,
                fun_ty(&[i.clone(), i.clone()], oa.clone()),
            ),
            foreign_item(
                "raw_as_slice",
                ForeignMode::Sync,
                "flick:rt",
                "ownedArrayAsSlice",
                1,
                fun_ty(slice::from_ref(&oa), oa_pair),
            ),
            foreign_item(
                "raw_slice_length",
                ForeignMode::Sync,
                "flick:rt",
                "ownedArraySliceLength",
                1,
                fun_ty(slice::from_ref(&sl), i.clone()),
            ),
            foreign_item(
                "raw_slice_get",
                ForeignMode::Sync,
                "flick:rt",
                "ownedArraySliceGet",
                2,
                fun_ty(&[sl, i.clone()], i.clone()),
            ),
            foreign_item(
                "raw_into_list",
                ForeignMode::Sync,
                "flick:rt",
                "ownedArrayIntoList",
                1,
                fun_ty(slice::from_ref(&oa), li.clone()),
            ),
        ],
        Vec::new(),
        Vec::new(),
    );

    let add_cb = expr(
        ExprKind::Lambda {
            params: vec![param("a", i.clone()), param("x", i.clone())],
            body: Box::new(bin(
                BinOp::Arith(Arith::Add, Num::Int),
                local("a", i.clone()),
                local("x", i.clone()),
                i.clone(),
            )),
        },
        bin_int.clone(),
    );
    let mul2_cb = expr(
        ExprKind::Lambda {
            params: vec![param("x", i.clone())],
            body: Box::new(bin(
                BinOp::Arith(Arith::Mul, Num::Int),
                local("x", i.clone()),
                int_lit(2),
                i.clone(),
            )),
        },
        unary_int.clone(),
    );
    let even_cb = expr(
        ExprKind::Lambda {
            params: vec![param("x", i.clone())],
            body: Box::new(bin(
                BinOp::Eq,
                bin(
                    BinOp::Arith(Arith::Rem, Num::Int),
                    local("x", i.clone()),
                    int_lit(2),
                    i.clone(),
                ),
                int_lit(0),
                b.clone(),
            )),
        },
        pred_int.clone(),
    );
    let lt20 = expr(
        ExprKind::Lambda {
            params: vec![param("x", i.clone())],
            body: Box::new(bin(
                BinOp::Lt,
                local("x", i.clone()),
                int_lit(20),
                b.clone(),
            )),
        },
        pred_int.clone(),
    );

    let bytes_fold = call3(
        "List.Core",
        "fold_left",
        add_cb.clone(),
        int_lit(0),
        call2(
            "List.Core",
            "filter",
            even_cb,
            call2(
                "List",
                "map",
                mul2_cb.clone(),
                app(
                    global("Bytes", "to_list", b2l),
                    local("bs", bt.clone()),
                    li.clone(),
                ),
                &unary_int,
                &li,
                li.clone(),
            ),
            &pred_int,
            &li,
            li.clone(),
        ),
        [&bin_int, &i, &li],
        i.clone(),
    );
    let bytes_fn = expr(
        ExprKind::Lambda {
            params: vec![param("reps", i.clone())],
            body: Box::new(expr(
                ExprKind::Block(
                    vec![
                        Stmt::Let {
                            pat: Pat::Bind("bs".into()),
                            value: app(
                                global("Bytes", "encode_utf8", s2b),
                                expr(ExprKind::Lit(Lit::String("abcd".into())), st),
                                bt.clone(),
                            ),
                            binder_types: vec![("bs".into(), bt)],
                        },
                        Stmt::Var {
                            name: "r".into(),
                            ty: Some(i.clone()),
                            value: int_lit(0),
                        },
                        Stmt::Var {
                            name: "acc".into(),
                            ty: Some(i.clone()),
                            value: int_lit(0),
                        },
                        Stmt::Expr(expr(
                            ExprKind::Loop {
                                condition: Box::new(bin(
                                    BinOp::Lt,
                                    expr(ExprKind::Var("r".into()), i.clone()),
                                    local("reps", i.clone()),
                                    b.clone(),
                                )),
                                body: Box::new(expr(
                                    ExprKind::Block(
                                        vec![
                                            Stmt::Assign(
                                                "acc".into(),
                                                bin(
                                                    BinOp::Arith(Arith::Add, Num::Int),
                                                    expr(ExprKind::Var("acc".into()), i.clone()),
                                                    bytes_fold,
                                                    i.clone(),
                                                ),
                                            ),
                                            Stmt::Assign(
                                                "r".into(),
                                                bin(
                                                    BinOp::Arith(Arith::Add, Num::Int),
                                                    expr(ExprKind::Var("r".into()), i.clone()),
                                                    int_lit(1),
                                                    i.clone(),
                                                ),
                                            ),
                                        ],
                                        Box::new(expr(ExprKind::Lit(Lit::Unit), u.clone())),
                                    ),
                                    u.clone(),
                                )),
                            },
                            u,
                        )),
                    ],
                    Box::new(expr(ExprKind::Var("acc".into()), i.clone())),
                ),
                i.clone(),
            )),
        },
        unary_int.clone(),
    );

    let seq_body = call3(
        "Seq",
        "fold_pure",
        add_cb.clone(),
        int_lit(0),
        call2(
            "Seq",
            "take_while",
            lt20,
            call2(
                "Seq",
                "map",
                mul2_cb,
                call2(
                    "Seq",
                    "range",
                    int_lit(0),
                    local("n", i.clone()),
                    &i,
                    &i,
                    sq.clone(),
                ),
                &unary_int,
                &sq,
                sq.clone(),
            ),
            &pred_int,
            &sq,
            sq.clone(),
        ),
        [&bin_int, &i, &sq],
        i.clone(),
    );
    let seq_fn = expr(
        ExprKind::Lambda {
            params: vec![param("n", i.clone())],
            body: Box::new(seq_body),
        },
        unary_int.clone(),
    );

    let oa_make = sync_app(
        app(
            global(
                "OwnedArray.Core",
                "raw_make",
                fun_ty(&[i.clone(), i.clone()], oa.clone()),
            ),
            local("n", i.clone()),
            fun_ty(slice::from_ref(&i), oa.clone()),
        ),
        int_lit(7),
        oa.clone(),
    );
    let oa_body = call3(
        "List.Core",
        "fold_left",
        add_cb.clone(),
        int_lit(0),
        call2(
            "List.Core",
            "take",
            int_lit(5),
            sync_app(
                global(
                    "OwnedArray.Core",
                    "raw_into_list",
                    fun_ty(slice::from_ref(&oa), li.clone()),
                ),
                oa_make,
                li.clone(),
            ),
            &i,
            &li,
            li.clone(),
        ),
        [&bin_int, &i, &li],
        i.clone(),
    );
    let oa_fn = expr(
        ExprKind::Lambda {
            params: vec![param("n", i.clone())],
            body: Box::new(oa_body),
        },
        unary_int.clone(),
    );

    let lit_list = expr(ExprKind::List((1..=6).map(int_lit).collect()), li.clone());
    let lt_n = expr(
        ExprKind::Lambda {
            params: vec![param("x", i.clone())],
            body: Box::new(bin(
                BinOp::Lt,
                local("x", i.clone()),
                local("n", i.clone()),
                b,
            )),
        },
        pred_int.clone(),
    );
    let each_stop_fn = expr(
        ExprKind::Lambda {
            params: vec![param("n", i.clone())],
            body: Box::new(call3(
                "List.Core",
                "fold_left",
                add_cb.clone(),
                int_lit(0),
                call2(
                    "List.Slice",
                    "take_while",
                    lt_n,
                    lit_list,
                    &pred_int,
                    &li,
                    li.clone(),
                ),
                [&bin_int, &i, &li],
                i.clone(),
            )),
        },
        unary_int.clone(),
    );
    let declined_fn = expr(
        ExprKind::Lambda {
            params: vec![param("s", sq.clone())],
            body: Box::new(call3(
                "Seq",
                "fold_pure",
                add_cb,
                int_lit(0),
                local("s", sq.clone()),
                [&bin_int, &i, &sq],
                i.clone(),
            )),
        },
        fun_ty(slice::from_ref(&sq), i),
    );

    let app_mod = make_module(
        "FusionApp",
        vec![
            value_item("bytes_sum", unary_int.clone(), bytes_fn),
            value_item("seq_pipeline", unary_int.clone(), seq_fn),
            value_item("owned_pipeline", unary_int.clone(), oa_fn),
            value_item("list_early_exit", unary_int, each_stop_fn),
            value_item(
                "declined_opaque",
                fun_ty(slice::from_ref(&sq), int_ty()),
                declined_fn,
            ),
        ],
        Vec::new(),
        [
            "bytes_sum",
            "seq_pipeline",
            "owned_pipeline",
            "list_early_exit",
        ]
        .into_iter()
        .map(|name| HostExport {
            name: name.into(),
            export_name: name.into(),
            span: s(),
        })
        .collect(),
    );

    let mut prog = make_program(vec![bytes_mod, oa_mod, app_mod]);
    let val = |lang: &str, m: &str, n: &str| LangItem {
        lang: lang.into(),
        module: m.into(),
        namespace: Namespace::Value,
        name: n.into(),
        package: Some("std".into()),
    };
    let ty = |lang: &str, m: &str, n: &str| LangItem {
        lang: lang.into(),
        module: m.into(),
        namespace: Namespace::Type,
        name: n.into(),
        package: Some("std".into()),
    };
    prog.lang.extend([
        ty("list", "Prelude", "List"),
        ty("bytes", "Bytes", "Bytes"),
        val("bytes_length", "Bytes", "length"),
        val("bytes_get_proven", "Bytes", "get_proven"),
        ty("seq", "Seq", "Seq"),
        val("seq_range", "Seq", "range"),
        val("seq_map", "Seq", "map"),
        val("list_map", "List", "map"),
        val("list_filter", "List.Core", "filter"),
        val("list_take", "List.Core", "take"),
        val("list_fold_left", "List.Core", "fold_left"),
    ]);
    prog
}
