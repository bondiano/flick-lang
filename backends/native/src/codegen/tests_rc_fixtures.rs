//! Synthetic IR fixture exercising recursive ADT DropReuse/Reuse, aliasing, and escaping closures.

use std::slice;

use flick_ir::{
    Adapter, Arith, Arm, BinOp, Binding, Constructor, ConstructorDecl, ExprKind, Foreign,
    ForeignMode, HostExport, IrType, Item, ItemKind, Lit, Num, Pat, Rep, Stmt, TypeDecl, TypeRef,
};

use super::tests_fixtures::{
    app, bin, expr, fun_ty, int_lit, int_ty, local, make_module, make_program, param, s, str_ty,
    value_item,
};

#[expect(
    clippy::too_many_lines,
    reason = "constructs recursive ADT DropReuse/aliasing and escaping closure IR fixture"
)]
pub(super) fn build_recursive_rc_program() -> flick_ir::Program {
    let i = int_ty();
    let s_ty = str_ty();
    let node_ty = TypeRef::new(IrType::Named {
        module: "RcTest".into(),
        name: "Node".into(),
        args: Vec::new(),
    });
    let node_decl = TypeDecl {
        name: "Node".into(),
        params: Vec::new(),
        error: false,
        constructors: vec![
            ConstructorDecl {
                name: "Leaf".into(),
                rep: Rep::Tagged,
                type_params: Vec::new(),
                existentials: Vec::new(),
                constraints: Vec::new(),
                fields: vec![i.clone(), s_ty.clone()],
                record: None,
                record_written_order: None,
                result_args: None,
            },
            ConstructorDecl {
                name: "Link".into(),
                rep: Rep::Tagged,
                type_params: Vec::new(),
                existentials: Vec::new(),
                constraints: Vec::new(),
                fields: vec![i.clone(), node_ty.clone()],
                record: None,
                record_written_order: None,
                result_args: None,
            },
        ],
        alias: None,
        foreign_forms: Vec::new(),
    };
    let leaf_ctor = Constructor {
        module: "RcTest".into(),
        ty: "Node".into(),
        name: "Leaf".into(),
        arity: 2,
        rep: Rep::Tagged,
        dicts: 0,
        fields: vec![i.clone(), s_ty.clone()],
        type_args: Vec::new(),
    };
    let link_ctor = Constructor {
        module: "RcTest".into(),
        ty: "Node".into(),
        name: "Link".into(),
        arity: 2,
        rep: Rep::Tagged,
        dicts: 0,
        fields: vec![i.clone(), node_ty.clone()],
        type_args: Vec::new(),
    };

    // bump : Node -> Node (matches Link and reconstructs Link -> exercises DropReuse + Reuse!)
    let bump_ty = fun_ty(slice::from_ref(&node_ty), node_ty.clone());
    let bump = value_item(
        "bump",
        bump_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("n", node_ty.clone())],
                body: Box::new(expr(
                    ExprKind::Match(
                        Box::new(local("n", node_ty.clone())),
                        vec![
                            Arm {
                                pat: Pat::Con(
                                    leaf_ctor.clone(),
                                    vec![Pat::Bind("v".into()), Pat::Bind("t".into())],
                                ),
                                binder_types: vec![
                                    ("v".into(), i.clone()),
                                    ("t".into(), s_ty.clone()),
                                ],
                                guard: None,
                                body: app(
                                    app(
                                        expr(
                                            ExprKind::Con(leaf_ctor.clone()),
                                            fun_ty(&[i.clone(), s_ty.clone()], node_ty.clone()),
                                        ),
                                        bin(
                                            BinOp::Arith(Arith::Add, Num::Int),
                                            local("v", i.clone()),
                                            int_lit(1),
                                            i.clone(),
                                        ),
                                        fun_ty(slice::from_ref(&s_ty), node_ty.clone()),
                                    ),
                                    local("t", s_ty.clone()),
                                    node_ty.clone(),
                                ),
                            },
                            Arm {
                                pat: Pat::Con(
                                    link_ctor.clone(),
                                    vec![Pat::Bind("v".into()), Pat::Bind("next".into())],
                                ),
                                binder_types: vec![
                                    ("v".into(), i.clone()),
                                    ("next".into(), node_ty.clone()),
                                ],
                                guard: None,
                                body: app(
                                    app(
                                        expr(
                                            ExprKind::Con(link_ctor.clone()),
                                            fun_ty(&[i.clone(), node_ty.clone()], node_ty.clone()),
                                        ),
                                        bin(
                                            BinOp::Arith(Arith::Add, Num::Int),
                                            local("v", i.clone()),
                                            int_lit(10),
                                            i.clone(),
                                        ),
                                        fun_ty(slice::from_ref(&node_ty), node_ty.clone()),
                                    ),
                                    local("next", node_ty.clone()),
                                    node_ty.clone(),
                                ),
                            },
                        ],
                    ),
                    node_ty.clone(),
                )),
            },
            bump_ty.clone(),
        ),
    );

    // node_val : Node -> Int
    let node_val_ty = fun_ty(slice::from_ref(&node_ty), i.clone());
    let str_len = |arg| {
        app(
            expr(
                ExprKind::Global {
                    module: "String".into(),
                    name: "length".into(),
                    type_args: Vec::new(),
                },
                fun_ty(slice::from_ref(&s_ty), i.clone()),
            ),
            arg,
            i.clone(),
        )
    };
    let node_val = value_item(
        "node_val",
        node_val_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("n", node_ty.clone())],
                body: Box::new(expr(
                    ExprKind::Match(
                        Box::new(local("n", node_ty.clone())),
                        vec![
                            Arm {
                                pat: Pat::Con(
                                    leaf_ctor.clone(),
                                    vec![Pat::Bind("v".into()), Pat::Bind("t".into())],
                                ),
                                binder_types: vec![
                                    ("v".into(), i.clone()),
                                    ("t".into(), s_ty.clone()),
                                ],
                                guard: None,
                                body: bin(
                                    BinOp::Arith(Arith::Add, Num::Int),
                                    local("v", i.clone()),
                                    str_len(local("t", s_ty.clone())),
                                    i.clone(),
                                ),
                            },
                            Arm {
                                pat: Pat::Con(
                                    link_ctor.clone(),
                                    vec![Pat::Bind("v".into()), Pat::Bind("next".into())],
                                ),
                                binder_types: vec![
                                    ("v".into(), i.clone()),
                                    ("next".into(), node_ty.clone()),
                                ],
                                guard: None,
                                body: bin(
                                    BinOp::Arith(Arith::Add, Num::Int),
                                    local("v", i.clone()),
                                    app(
                                        expr(
                                            ExprKind::Global {
                                                module: "RcTest".into(),
                                                name: "node_val".into(),
                                                type_args: Vec::new(),
                                            },
                                            node_val_ty.clone(),
                                        ),
                                        local("next", node_ty.clone()),
                                        i.clone(),
                                    ),
                                    i.clone(),
                                ),
                            },
                        ],
                    ),
                    i.clone(),
                )),
            },
            node_val_ty.clone(),
        ),
    );

    // make_adder : String -> (Int -> Int)  (escaping closure capturing dynamic heap String!)
    let cl_ty = fun_ty(slice::from_ref(&i), i.clone());
    let make_adder_ty = fun_ty(slice::from_ref(&s_ty), cl_ty.clone());
    let make_adder = value_item(
        "make_adder",
        make_adder_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("prefix", s_ty.clone())],
                body: Box::new(expr(
                    ExprKind::Lambda {
                        params: vec![param("x", i.clone())],
                        body: Box::new(bin(
                            BinOp::Arith(Arith::Add, Num::Int),
                            str_len(local("prefix", s_ty.clone())),
                            local("x", i.clone()),
                            i.clone(),
                        )),
                    },
                    cl_ty.clone(),
                )),
            },
            make_adder_ty.clone(),
        ),
    );

    // check_rc : Int -> Int
    // 1. Unique node -> bump (reuses in-place!).
    // 2. Aliased node -> bump(shared) must NOT mutate `shared`!
    // 3. Escaping closure capturing dynamic string called twice then dropped!
    let dyn_str = bin(
        BinOp::Concat,
        expr(ExprKind::Lit(Lit::String("ab".into())), s_ty.clone()),
        expr(ExprKind::Lit(Lit::String("cde".into())), s_ty.clone()),
        s_ty.clone(),
    );
    let mk_leaf = |v: i32, st| {
        app(
            app(
                expr(
                    ExprKind::Con(leaf_ctor.clone()),
                    fun_ty(&[i.clone(), s_ty.clone()], node_ty.clone()),
                ),
                int_lit(v),
                fun_ty(slice::from_ref(&s_ty), node_ty.clone()),
            ),
            st,
            node_ty.clone(),
        )
    };
    let mk_link = |v: i32, next| {
        app(
            app(
                expr(
                    ExprKind::Con(link_ctor.clone()),
                    fun_ty(&[i.clone(), node_ty.clone()], node_ty.clone()),
                ),
                int_lit(v),
                fun_ty(slice::from_ref(&node_ty), node_ty.clone()),
            ),
            next,
            node_ty.clone(),
        )
    };
    let call_bump = |arg| {
        app(
            expr(
                ExprKind::Global {
                    module: "RcTest".into(),
                    name: "bump".into(),
                    type_args: Vec::new(),
                },
                bump_ty.clone(),
            ),
            arg,
            node_ty.clone(),
        )
    };
    let call_val = |arg| {
        app(
            expr(
                ExprKind::Global {
                    module: "RcTest".into(),
                    name: "node_val".into(),
                    type_args: Vec::new(),
                },
                node_val_ty.clone(),
            ),
            arg,
            i.clone(),
        )
    };

    let check_ty = fun_ty(slice::from_ref(&i), i.clone());
    let check_rc = value_item(
        "check_rc",
        check_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("k", i.clone())],
                body: Box::new(expr(
                    ExprKind::Block(
                        vec![
                            // Unique chain: Link(5, Leaf(1, "abcde")) -> bump -> Link(15, Leaf(1, "abcde")) -> val = 15+1+5 = 21
                            Stmt::let_typed(
                                Pat::Bind("u".into()),
                                vec![("u".into(), node_ty.clone())],
                                call_bump(mk_link(5, mk_leaf(1, dyn_str.clone()))),
                            ),
                            // Shared node: Link(2, Leaf(3, "abcde")) -> val(shared)=10, val(bump(shared))=20
                            Stmt::let_typed(
                                Pat::Bind("shared".into()),
                                vec![("shared".into(), node_ty.clone())],
                                mk_link(2, mk_leaf(3, dyn_str.clone())),
                            ),
                            Stmt::let_typed(
                                Pat::Bind("bumped".into()),
                                vec![("bumped".into(), node_ty.clone())],
                                call_bump(local("shared", node_ty.clone())),
                            ),
                            // Escaping closure capturing dynamic "abcde" (len 5): f(k) + f(1) = (5+k) + (5+1)
                            Stmt::let_typed(
                                Pat::Bind("f".into()),
                                vec![("f".into(), cl_ty.clone())],
                                app(
                                    expr(
                                        ExprKind::Global {
                                            module: "RcTest".into(),
                                            name: "make_adder".into(),
                                            type_args: Vec::new(),
                                        },
                                        make_adder_ty,
                                    ),
                                    dyn_str,
                                    cl_ty.clone(),
                                ),
                            ),
                        ],
                        Box::new(bin(
                            BinOp::Arith(Arith::Add, Num::Int),
                            bin(
                                BinOp::Arith(Arith::Add, Num::Int),
                                call_val(local("u", node_ty.clone())),
                                bin(
                                    BinOp::Arith(Arith::Add, Num::Int),
                                    call_val(local("shared", node_ty.clone())),
                                    call_val(local("bumped", node_ty)),
                                    i.clone(),
                                ),
                                i.clone(),
                            ),
                            bin(
                                BinOp::Arith(Arith::Add, Num::Int),
                                app(local("f", cl_ty.clone()), local("k", i.clone()), i.clone()),
                                app(local("f", cl_ty), int_lit(1), i.clone()),
                                i.clone(),
                            ),
                            i.clone(),
                        )),
                    ),
                    i.clone(),
                )),
            },
            check_ty,
        ),
    );

    let string_mod = make_module(
        "String",
        vec![Item {
            kind: ItemKind::Foreign(Foreign {
                name: "length".into(),
                source_name: None,
                mode: ForeignMode::Pure,
                binding: Binding::Module {
                    from: "flick:rt".into(),
                    name: "length".into(),
                },
                stages: vec![false],
                dicts: 0,
                arity: 1,
                adapter: Adapter::default(),
                catch: None,
                type_params: Vec::new(),
                ty: Some(fun_ty(&[s_ty], i)),
            }),
            span: s(),
        }],
        Vec::new(),
        Vec::new(),
    );

    make_program(vec![
        string_mod,
        make_module(
            "RcTest",
            vec![bump, node_val, make_adder, check_rc],
            vec![node_decl],
            vec![HostExport {
                name: "check_rc".into(),
                export_name: "check_rc".into(),
                span: s(),
            }],
        ),
    ])
}
