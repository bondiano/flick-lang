//! Synthetic IR fixtures for `#2540` Go-parity codegen regression checks.

use std::slice;

use flick_ir::{
    Adapter, Arith, Arm, BinOp, Binding, Constructor, ConstructorDecl, ExprKind, Foreign,
    ForeignMode, Handled, Handler, IrType, Item, ItemKind, LangItem, Lit, Namespace, Num, OpArm,
    OpClass, Param, Pat, Rep, Stage, TypeDecl, TypeRef,
};

use super::tests_cps_fixtures::{host_export, perform_expr};
use super::tests_fixtures::{
    app, bin, bool_ty, expr, fun_ty, global, int_lit, int_ty, local, make_module, make_program,
    param, s, value_item,
};

fn named(m: &str, n: &str, args: Vec<TypeRef>) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: m.into(),
        name: n.into(),
        args,
    })
}

fn con(
    m: &str,
    ty: &str,
    name: &str,
    fields: Vec<TypeRef>,
    type_args: Vec<TypeRef>,
) -> Constructor {
    Constructor {
        module: m.into(),
        ty: ty.into(),
        name: name.into(),
        arity: fields.len(),
        rep: Rep::Tagged,
        dicts: 0,
        fields,
        type_args,
    }
}

fn lang_item(lang: &str, module: &str, ns: Namespace, name: &str) -> LangItem {
    LangItem {
        lang: lang.into(),
        module: module.into(),
        namespace: ns,
        name: name.into(),
        package: Some("std".into()),
    }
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
        #[cfg(not(target_arch = "wasm32"))]
        record_written_order: None,
        result_args: None,
    }
}

fn foreign_item(name: &str, from: &str, export: &str, arity: usize) -> Item {
    Item {
        kind: ItemKind::Foreign(Foreign {
            name: name.into(),
            source_name: None,
            mode: ForeignMode::Pure,
            binding: Binding::Module {
                from: from.into(),
                name: export.into(),
            },
            stages: vec![false; arity],
            dicts: 0,
            arity,
            adapter: Adapter::default(),
            catch: None,
            type_params: Vec::new(),
            ty: None,
        }),
        span: s(),
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "builds tail-control handler IR fixture"
)]
pub(super) fn build_hspec_tail_control_program() -> flick_ir::Program {
    let i = int_ty();
    let resume_ty = fun_ty(slice::from_ref(&i), i.clone());
    let drive_ty = fun_ty(&[i.clone(), i.clone()], i.clone());
    let next_n = bin(
        BinOp::Arith(Arith::Sub, Num::Int),
        local("n", i.clone()),
        int_lit(1),
        i.clone(),
    );
    let step_in = bin(
        BinOp::Arith(Arith::Add, Num::Int),
        local("acc", i.clone()),
        bin(
            BinOp::Arith(Arith::Rem, Num::Int),
            local("n", i.clone()),
            int_lit(11),
            i.clone(),
        ),
        i.clone(),
    );
    let adj = perform_expr("Policy", "adjust", step_in, i.clone());
    let rec_call = app(
        app(
            global("GoParity", "drive", drive_ty.clone()),
            next_n,
            fun_ty(slice::from_ref(&i), i.clone()),
        ),
        adj,
        i.clone(),
    );
    let drive_body = expr(
        ExprKind::Lambda {
            params: vec![param("n", i.clone()), param("acc", i.clone())],
            body: Box::new(expr(
                ExprKind::If(
                    Box::new(bin(BinOp::Eq, local("n", i.clone()), int_lit(0), bool_ty())),
                    Box::new(local("acc", i.clone())),
                    Box::new(rec_call),
                ),
                i.clone(),
            )),
        },
        drive_ty.clone(),
    );
    let adjust_arm = OpArm {
        name: "adjust".into(),
        class: OpClass::Control,
        dicts: 0,
        arity: 1,
        covers: true,
        function: expr(
            ExprKind::Lambda {
                params: vec![param("v", i.clone()), param("resume", resume_ty.clone())],
                body: Box::new(app(
                    local("resume", resume_ty.clone()),
                    bin(
                        BinOp::Arith(Arith::Rem, Num::Int),
                        bin(
                            BinOp::Arith(Arith::Add, Num::Int),
                            local("v", i.clone()),
                            int_lit(3),
                            i.clone(),
                        ),
                        int_lit(1_000_003),
                        i.clone(),
                    ),
                    i.clone(),
                )),
            },
            fun_ty(&[i.clone(), resume_ty], i.clone()),
        ),
    };
    let ret_clause = expr(
        ExprKind::Lambda {
            params: vec![param("r", i.clone())],
            body: Box::new(bin(
                BinOp::Arith(Arith::Add, Num::Int),
                local("r", i.clone()),
                int_lit(7),
                i.clone(),
            )),
        },
        fun_ty(slice::from_ref(&i), i.clone()),
    );
    let run_ty = fun_ty(slice::from_ref(&i), i.clone());
    let run_body = expr(
        ExprKind::Lambda {
            params: vec![param("n", i.clone())],
            body: Box::new(expr(
                ExprKind::Handle(Box::new(Handler {
                    body: app(
                        app(
                            global("GoParity", "drive", drive_ty.clone()),
                            local("n", i.clone()),
                            fun_ty(slice::from_ref(&i), i.clone()),
                        ),
                        int_lit(0),
                        i.clone(),
                    ),
                    effects: vec![Handled {
                        record: false,
                        effect: "Policy".into(),
                        operations: vec![adjust_arm],
                    }],
                    ret: Some(ret_clause),
                    errors: Vec::new(),
                })),
                i,
            )),
        },
        run_ty.clone(),
    );
    let m = make_module(
        "GoParity",
        vec![
            value_item("drive", drive_ty, drive_body),
            value_item("run_policy", run_ty, run_body),
        ],
        Vec::new(),
        vec![host_export("run_policy")],
    );
    make_program(vec![m])
}

#[expect(
    clippy::too_many_lines,
    reason = "builds List.initialize tuple-fold IR fixture"
)]
pub(super) fn build_list_init_tuple_fold_program() -> flick_ir::Program {
    let i = int_ty();
    let list_i = named("Prelude", "List", vec![i.clone()]);
    let pair_i = TypeRef::new(IrType::Tuple(vec![i.clone(), i.clone()]));
    let i_to_i = fun_ty(slice::from_ref(&i), i.clone());
    let f_init = expr(
        ExprKind::Lambda {
            params: vec![param("idx", i.clone())],
            body: Box::new(bin(
                BinOp::Arith(Arith::Add, Num::Int),
                local("idx", i.clone()),
                int_lit(1),
                i.clone(),
            )),
        },
        i_to_i.clone(),
    );
    let init_ty = fun_ty(&[i.clone(), i_to_i.clone()], list_i.clone());
    let xs = app(
        app(
            global("List", "initialize", init_ty),
            local("n", i.clone()),
            fun_ty(slice::from_ref(&i_to_i), list_i.clone()),
        ),
        f_init,
        list_i.clone(),
    );
    let f_map = expr(
        ExprKind::Lambda {
            params: vec![param("x", i.clone())],
            body: Box::new(bin(
                BinOp::Arith(Arith::Mul, Num::Int),
                local("x", i.clone()),
                int_lit(3),
                i.clone(),
            )),
        },
        i_to_i.clone(),
    );
    let ys = app(
        app(
            global(
                "List",
                "map",
                fun_ty(&[i_to_i, list_i.clone()], list_i.clone()),
            ),
            f_map,
            fun_ty(slice::from_ref(&list_i), list_i.clone()),
        ),
        xs,
        list_i.clone(),
    );
    let fold_fn = expr(
        ExprKind::Lambda {
            params: vec![
                Param {
                    pat: Pat::Tuple(vec![Pat::Bind("acc".into()), Pat::Bind("cnt".into())]),
                    stage: Stage::Pure,
                    ty: Some(pair_i.clone()),
                    binder_types: vec![("acc".into(), i.clone()), ("cnt".into(), i.clone())],
                },
                param("x", i.clone()),
            ],
            body: Box::new(expr(
                ExprKind::Tuple(vec![
                    bin(
                        BinOp::Arith(Arith::Add, Num::Int),
                        local("acc", i.clone()),
                        local("x", i.clone()),
                        i.clone(),
                    ),
                    bin(
                        BinOp::Arith(Arith::Add, Num::Int),
                        local("cnt", i.clone()),
                        int_lit(1),
                        i.clone(),
                    ),
                ]),
                pair_i.clone(),
            )),
        },
        fun_ty(&[pair_i.clone(), i.clone()], pair_i.clone()),
    );
    let fold_ty = fun_ty(
        &[
            fun_ty(&[pair_i.clone(), i.clone()], pair_i.clone()),
            pair_i.clone(),
            list_i.clone(),
        ],
        pair_i.clone(),
    );
    let folded = app(
        app(
            app(
                global("List", "fold_left", fold_ty),
                fold_fn,
                fun_ty(&[pair_i.clone(), list_i.clone()], pair_i.clone()),
            ),
            expr(
                ExprKind::Tuple(vec![int_lit(0), int_lit(0)]),
                pair_i.clone(),
            ),
            fun_ty(slice::from_ref(&list_i), pair_i.clone()),
        ),
        ys,
        pair_i,
    );
    let run_ty = fun_ty(slice::from_ref(&i), i.clone());
    let run_fn = expr(
        ExprKind::Lambda {
            params: vec![param("n", i.clone())],
            body: Box::new(expr(
                ExprKind::Match(
                    Box::new(folded),
                    vec![Arm {
                        pat: Pat::Tuple(vec![Pat::Bind("sum".into()), Pat::Bind("cnt".into())]),
                        binder_types: vec![("sum".into(), i.clone()), ("cnt".into(), i.clone())],
                        guard: None,
                        body: bin(
                            BinOp::Arith(Arith::Add, Num::Int),
                            local("sum", i.clone()),
                            local("cnt", i.clone()),
                            i,
                        ),
                    }],
                ),
                int_ty(),
            )),
        },
        run_ty.clone(),
    );
    let mut list_mod = make_module(
        "List",
        vec![
            foreign_item("initialize", "flick:List", "initialize", 2),
            foreign_item("map", "flick:List", "map", 2),
            foreign_item("fold_left", "flick:List", "fold_left", 3),
        ],
        Vec::new(),
        Vec::new(),
    );
    list_mod.builtin = true;
    let app_mod = make_module(
        "FuseApp",
        vec![value_item("sum_init", run_ty, run_fn)],
        Vec::new(),
        vec![host_export("sum_init")],
    );
    let mut prog = make_program(vec![list_mod, app_mod]);
    prog.lang.extend([
        lang_item("list", "Prelude", Namespace::Type, "List"),
        lang_item("list_map", "List", Namespace::Value, "map"),
        lang_item("list_fold_left", "List", Namespace::Value, "fold_left"),
    ]);
    prog
}

#[expect(
    clippy::too_many_lines,
    reason = "constructs Stream.range + map_effect_par + run_fold + typed error IR fixture"
)]
pub(super) fn build_par_stream_and_error_program() -> flick_ir::Program {
    let i = int_ty();
    let b = bool_ty();
    let stream_i = named("Stream", "Stream", vec![i.clone()]);
    let err_ty = named("ParApp", "Boom", Vec::new());
    let res_ty = named("Prelude", "Result", vec![err_ty.clone(), i.clone()]);
    let opt_i = named("Prelude", "Option", vec![i.clone()]);
    let opts_ty = TypeRef::new(IrType::Record {
        fields: vec![
            ("concurrency".into(), opt_i.clone()),
            ("unordered".into(), b.clone()),
        ],
        tail: None,
    });
    let boom_ctor = con("ParApp", "Boom", "Boom", vec![i.clone()], Vec::new());
    let err_ctor = con(
        "Prelude",
        "Result",
        "Err",
        vec![err_ty.clone()],
        vec![err_ty.clone(), i.clone()],
    );
    let some_ctor = con(
        "Prelude",
        "Option",
        "Some",
        vec![i.clone()],
        vec![i.clone()],
    );
    let map_cb = expr(
        ExprKind::Lambda {
            params: vec![param("x", i.clone())],
            body: Box::new(expr(
                ExprKind::If(
                    Box::new(bin(
                        BinOp::Eq,
                        local("x", i.clone()),
                        local("fail_at", i.clone()),
                        b.clone(),
                    )),
                    Box::new(app(
                        global(
                            "Prelude",
                            "from_result",
                            fun_ty(slice::from_ref(&res_ty), i.clone()),
                        ),
                        app(
                            expr(
                                ExprKind::Con(err_ctor),
                                fun_ty(slice::from_ref(&err_ty), res_ty.clone()),
                            ),
                            app(
                                expr(
                                    ExprKind::Con(boom_ctor.clone()),
                                    fun_ty(slice::from_ref(&i), err_ty.clone()),
                                ),
                                local("x", i.clone()),
                                err_ty,
                            ),
                            res_ty,
                        ),
                        i.clone(),
                    )),
                    Box::new(bin(
                        BinOp::Arith(Arith::Mul, Num::Int),
                        local("x", i.clone()),
                        int_lit(2),
                        i.clone(),
                    )),
                ),
                i.clone(),
            )),
        },
        fun_ty(slice::from_ref(&i), i.clone()),
    );
    let fold_cb = expr(
        ExprKind::Lambda {
            params: vec![param("acc", i.clone()), param("x", i.clone())],
            body: Box::new(bin(
                BinOp::Arith(Arith::Add, Num::Int),
                local("acc", i.clone()),
                local("x", i.clone()),
                i.clone(),
            )),
        },
        fun_ty(&[i.clone(), i.clone()], i.clone()),
    );
    let opts = expr(
        ExprKind::Record(vec![
            (
                "concurrency".into(),
                app(
                    expr(
                        ExprKind::Con(some_ctor),
                        fun_ty(slice::from_ref(&i), opt_i.clone()),
                    ),
                    int_lit(4),
                    opt_i,
                ),
            ),
            ("unordered".into(), expr(ExprKind::Lit(Lit::Bool(false)), b)),
        ]),
        opts_ty.clone(),
    );
    let rng = app(
        app(
            global(
                "Stream",
                "range",
                fun_ty(&[i.clone(), i.clone()], stream_i.clone()),
            ),
            int_lit(1),
            fun_ty(slice::from_ref(&i), stream_i.clone()),
        ),
        int_lit(64),
        stream_i.clone(),
    );
    let mapped = app(
        app(
            app(
                global(
                    "Stream",
                    "map_effect_par",
                    fun_ty(
                        &[
                            opts_ty,
                            fun_ty(slice::from_ref(&i), i.clone()),
                            stream_i.clone(),
                        ],
                        stream_i.clone(),
                    ),
                ),
                opts,
                fun_ty(
                    &[fun_ty(slice::from_ref(&i), i.clone()), stream_i.clone()],
                    stream_i.clone(),
                ),
            ),
            map_cb,
            fun_ty(slice::from_ref(&stream_i), stream_i.clone()),
        ),
        rng,
        stream_i.clone(),
    );
    let folded = app(
        app(
            app(
                global(
                    "Stream",
                    "run_fold",
                    fun_ty(
                        &[
                            i.clone(),
                            fun_ty(&[i.clone(), i.clone()], i.clone()),
                            stream_i.clone(),
                        ],
                        i.clone(),
                    ),
                ),
                int_lit(0),
                fun_ty(
                    &[fun_ty(&[i.clone(), i.clone()], i.clone()), stream_i.clone()],
                    i.clone(),
                ),
            ),
            fold_cb,
            fun_ty(slice::from_ref(&stream_i), i.clone()),
        ),
        mapped,
        i.clone(),
    );
    let tried = expr(
        ExprKind::Handle(Box::new(Handler {
            body: folded,
            effects: Vec::new(),
            ret: None,
            errors: vec![Arm {
                pat: Pat::Con(boom_ctor, vec![Pat::Bind("code".into())]),
                binder_types: vec![("code".into(), i.clone())],
                guard: None,
                body: bin(
                    BinOp::Arith(Arith::Sub, Num::Int),
                    int_lit(0),
                    local("code", i.clone()),
                    i.clone(),
                ),
            }],
        })),
        i.clone(),
    );
    let run_ty = fun_ty(slice::from_ref(&i), i.clone());
    let run_fn = expr(
        ExprKind::Lambda {
            params: vec![param("fail_at", i.clone())],
            body: Box::new(tried),
        },
        run_ty.clone(),
    );
    let var_a = TypeRef::new(IrType::Var("a".into()));
    let var_e = TypeRef::new(IrType::Var("e".into()));
    let prelude = make_module(
        "Prelude",
        vec![foreign_item("from_result", "flick:rt", "fromResult", 1)],
        vec![
            TypeDecl {
                name: "Option".into(),
                params: vec!["a".into()],
                error: false,
                constructors: vec![
                    ctor_decl("None", Vec::new()),
                    ctor_decl("Some", vec![var_a.clone()]),
                ],
                alias: None,
                foreign_forms: Vec::new(),
            },
            TypeDecl {
                name: "Result".into(),
                params: vec!["e".into(), "a".into()],
                error: false,
                constructors: vec![ctor_decl("Err", vec![var_e]), ctor_decl("Ok", vec![var_a])],
                alias: None,
                foreign_forms: Vec::new(),
            },
        ],
        Vec::new(),
    );
    let stream_mod = make_module(
        "Stream",
        vec![
            foreign_item("range", "flick:Stream", "range", 2),
            foreign_item("map_effect_par", "flick:Stream", "flickMapEffectPar", 3),
            foreign_item("run_fold", "flick:Stream", "flickRunFold", 3),
        ],
        Vec::new(),
        Vec::new(),
    );
    let app_mod = make_module(
        "ParApp",
        vec![value_item("run_par", run_ty, run_fn)],
        vec![TypeDecl {
            name: "Boom".into(),
            params: Vec::new(),
            error: true,
            constructors: vec![ctor_decl("Boom", vec![i])],
            alias: None,
            foreign_forms: Vec::new(),
        }],
        vec![host_export("run_par")],
    );
    make_program(vec![app_mod, prelude, stream_mod])
}
