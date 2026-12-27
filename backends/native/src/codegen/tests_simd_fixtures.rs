//! Core Flick IR fixture builders for `#2562` dense collection SIMD kernels.

use std::slice;

use flick_ir::{
    Adapter, Arith, BinOp, Binding, Expr, ExprKind, Foreign, ForeignMode, HostExport, IrType, Item,
    ItemKind, Lang, LangItem, Lit, Namespace, Num, Pat, Program, Stmt, StorageExpr, StorageOp,
    StorageOwner, TypeRef,
};

use super::tests_fixtures::{
    app, bin, bool_ty, expr, fun_ty, global, int_lit, int_ty, local, make_module, make_program,
    param, s, value_item,
};

pub(super) fn float_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Float".into(),
        args: Vec::new(),
    })
}

pub(super) fn bytes_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Bytes".into(),
        name: "Bytes".into(),
        args: Vec::new(),
    })
}

pub(super) fn list_ty(elem: TypeRef) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "List".into(),
        name: "List".into(),
        args: vec![elem],
    })
}

pub(super) fn local_arr_ty(elem: TypeRef) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Local.Array".into(),
        name: "Array".into(),
        args: vec![
            TypeRef::new(IrType::Named {
                module: "$native-region".into(),
                name: "r".into(),
                args: Vec::new(),
            }),
            elem,
        ],
    })
}

pub(super) fn slice_ty(elem: TypeRef) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "OwnedArray".into(),
        name: "Slice".into(),
        args: vec![elem],
    })
}

pub(super) fn storage_e(op: StorageOp, operands: Vec<Expr>, ty: TypeRef) -> Expr {
    expr(
        ExprKind::Storage(Box::new(StorageExpr {
            op,
            operands,
            evidence: None,
        })),
        ty,
    )
}

pub(super) fn var_e(name: &str, ty: TypeRef) -> Expr {
    expr(ExprKind::Var(name.into()), ty)
}

pub(super) fn unit_e() -> Expr {
    expr(ExprKind::Lit(Lit::Unit), int_ty())
}

pub(super) fn step_i(step: i32) -> Stmt {
    Stmt::Assign(
        "i".into(),
        bin(
            BinOp::Arith(Arith::Add, Num::Int),
            var_e("i", int_ty()),
            int_lit(step),
            int_ty(),
        ),
    )
}

pub(super) fn add_extra_lang(prog: &mut Program) {
    for (lang, module, name) in [
        (Lang::Float, "Prelude", "Float"),
        (Lang::Float32, "Prelude", "Float32"),
        (Lang::Int64, "Prelude", "Int64"),
        (Lang::UInt8, "Prelude", "UInt8"),
        (Lang::Bytes, "Bytes", "Bytes"),
    ] {
        prog.lang.push(LangItem {
            lang: lang.name().into(),
            module: module.into(),
            namespace: Namespace::Type,
            name: name.into(),
            package: None,
        });
    }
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

fn let_s(name: &str, value: Expr, ty: TypeRef) -> Stmt {
    Stmt::Let {
        pat: Pat::Bind(name.into()),
        value,
        binder_types: vec![(name.into(), ty)],
    }
}

fn bytes_len_call(buf: &str) -> Expr {
    let bt = bytes_ty();
    let i = int_ty();
    app(
        global("Simd", "bytes_len", fun_ty(slice::from_ref(&bt), i.clone())),
        local(buf, bt),
        i,
    )
}

fn bytes_at_call(idx: Expr, buf: &str) -> Expr {
    let bt = bytes_ty();
    let i = int_ty();
    app(
        app(
            global(
                "Simd",
                "bytes_at",
                fun_ty(&[i.clone(), bt.clone()], i.clone()),
            ),
            idx,
            fun_ty(slice::from_ref(&bt), i.clone()),
        ),
        local(buf, bt),
        i,
    )
}

fn build_byte_scan_fn(
    name: &str,
    params: Vec<flick_ir::Param>,
    ty: TypeRef,
    init_i: Expr,
    pred: Expr,
) -> Item {
    let i = int_ty();
    let b = bool_ty();
    let cond = bin(
        BinOp::And,
        bin(
            BinOp::Lt,
            var_e("i", i.clone()),
            local("n", i.clone()),
            b.clone(),
        ),
        bin(BinOp::Lt, var_e("found", i.clone()), int_lit(0), b),
        bool_ty(),
    );
    let body = expr(
        ExprKind::Block(
            vec![
                let_s("b", bytes_at_call(var_e("i", i.clone()), "bs"), i.clone()),
                Stmt::Expr(expr(
                    ExprKind::If(
                        Box::new(pred),
                        Box::new(expr(
                            ExprKind::Block(
                                vec![Stmt::Assign("found".into(), var_e("i", i.clone()))],
                                Box::new(unit_e()),
                            ),
                            i.clone(),
                        )),
                        Box::new(expr(
                            ExprKind::Block(vec![step_i(1)], Box::new(unit_e())),
                            i.clone(),
                        )),
                    ),
                    i.clone(),
                )),
            ],
            Box::new(unit_e()),
        ),
        i.clone(),
    );
    value_item(
        name,
        ty.clone(),
        expr(
            ExprKind::Lambda {
                params,
                body: Box::new(expr(
                    ExprKind::Block(
                        vec![
                            let_s("n", bytes_len_call("bs"), i.clone()),
                            Stmt::var("i".into(), Some(i.clone()), init_i),
                            Stmt::var("found".into(), Some(i.clone()), int_lit(-1)),
                            Stmt::Expr(expr(
                                ExprKind::Loop {
                                    condition: Box::new(cond),
                                    body: Box::new(body),
                                },
                                i.clone(),
                            )),
                        ],
                        Box::new(var_e("found", i.clone())),
                    ),
                    i,
                )),
            },
            ty,
        ),
    )
}

fn build_array_xform(
    name: &str,
    arr_ty: TypeRef,
    elem_ty: TypeRef,
    xform: impl FnOnce(Expr) -> Expr,
) -> Item {
    let i = int_ty();
    let b = bool_ty();
    let loc_r = StorageOwner::Local("r".into());
    let fty = fun_ty(&[arr_ty.clone(), arr_ty.clone(), i.clone()], i.clone());
    let loaded = storage_e(
        StorageOp::ArrayLoad {
            owner: loc_r.clone(),
        },
        vec![local("src", arr_ty.clone()), var_e("i", i.clone())],
        elem_ty,
    );
    let stored = storage_e(
        StorageOp::ArrayStore { owner: loc_r },
        vec![
            local("dst", arr_ty.clone()),
            var_e("i", i.clone()),
            xform(loaded),
        ],
        i.clone(),
    );
    value_item(
        name,
        fty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![
                    param("src", arr_ty.clone()),
                    param("dst", arr_ty),
                    param("n", i.clone()),
                ],
                body: Box::new(expr(
                    ExprKind::Block(
                        vec![
                            Stmt::var("i".into(), Some(i.clone()), int_lit(0)),
                            Stmt::Expr(expr(
                                ExprKind::Loop {
                                    condition: Box::new(bin(
                                        BinOp::Lt,
                                        var_e("i", i.clone()),
                                        local("n", i.clone()),
                                        b,
                                    )),
                                    body: Box::new(expr(
                                        ExprKind::Block(
                                            vec![Stmt::Expr(stored), step_i(1)],
                                            Box::new(unit_e()),
                                        ),
                                        i.clone(),
                                    )),
                                },
                                i.clone(),
                            )),
                        ],
                        Box::new(local("n", i.clone())),
                    ),
                    i,
                )),
            },
            fty,
        ),
    )
}

/// Builds the full `#2562` dense SIMD kernel suite program.
#[expect(
    clippy::too_many_lines,
    reason = "assembles all 8 dense SIMD kernels and foreign bindings in one module"
)]
pub(super) fn build_dense_simd_suite() -> Program {
    let i = int_ty();
    let b = bool_ty();
    let f = float_ty();
    let bt = bytes_ty();
    let li = list_ty(i.clone());
    let sl_i = slice_ty(i.clone());

    let foreigns = vec![
        foreign_item(
            "bytes_len",
            "flick:rt",
            "bytesLength",
            1,
            fun_ty(slice::from_ref(&bt), i.clone()),
        ),
        foreign_item(
            "bytes_at",
            "flick:rt",
            "bytesAt",
            2,
            fun_ty(&[i.clone(), bt.clone()], i.clone()),
        ),
        foreign_item(
            "slice_get",
            "flick:rt",
            "ownedArraySliceGet",
            2,
            fun_ty(&[sl_i.clone(), i.clone()], i.clone()),
        ),
        foreign_item(
            "slice_set",
            "flick:rt",
            "ownedArraySliceSet",
            3,
            fun_ty(&[sl_i.clone(), i.clone(), i.clone()], i.clone()),
        ),
    ];

    let byte_find = build_byte_scan_fn(
        "byte_find",
        vec![param("bs", bt.clone()), param("needle", i.clone())],
        fun_ty(&[bt.clone(), i.clone()], i.clone()),
        int_lit(0),
        bin(
            BinOp::Eq,
            local("b", i.clone()),
            local("needle", i.clone()),
            b.clone(),
        ),
    );
    let utf8_non_ascii = build_byte_scan_fn(
        "utf8_first_non_ascii",
        vec![param("bs", bt.clone())],
        fun_ty(slice::from_ref(&bt), i.clone()),
        int_lit(0),
        bin(BinOp::Ge, local("b", i.clone()), int_lit(128), b.clone()),
    );
    let json_pred = bin(
        BinOp::Or,
        bin(
            BinOp::Or,
            bin(BinOp::Eq, local("b", i.clone()), int_lit(34), b.clone()),
            bin(BinOp::Eq, local("b", i.clone()), int_lit(92), b.clone()),
            b.clone(),
        ),
        bin(BinOp::Lt, local("b", i.clone()), int_lit(32), b.clone()),
        b.clone(),
    );
    let json_delim = build_byte_scan_fn(
        "json_next_delim",
        vec![param("bs", bt.clone()), param("start", i.clone())],
        fun_ty(&[bt, i.clone()], i.clone()),
        local("start", i.clone()),
        json_pred,
    );

    let int_xform = build_array_xform("transform_i32", local_arr_ty(i.clone()), i.clone(), |x| {
        bin(
            BinOp::Arith(Arith::Add, Num::Int),
            bin(BinOp::Arith(Arith::Mul, Num::Int), x, int_lit(3), i.clone()),
            int_lit(7),
            i.clone(),
        )
    });
    let float_xform = build_array_xform("transform_f64", local_arr_ty(f.clone()), f.clone(), |x| {
        bin(
            BinOp::Arith(Arith::Add, Num::Float),
            bin(
                BinOp::Arith(Arith::Mul, Num::Float),
                x,
                expr(ExprKind::Lit(Lit::Float(1.5)), f.clone()),
                f.clone(),
            ),
            expr(ExprKind::Lit(Lit::Float(2.25)), f.clone()),
            f.clone(),
        )
    });
    let bool_xform = build_array_xform(
        "invert_bool_array",
        local_arr_ty(b.clone()),
        b.clone(),
        |x| expr(ExprKind::Not(Box::new(x)), b.clone()),
    );

    let slice_xform_ty = fun_ty(&[sl_i.clone(), sl_i.clone(), i.clone()], i.clone());
    let sl_get = app(
        app(
            global(
                "Simd",
                "slice_get",
                fun_ty(&[sl_i.clone(), i.clone()], i.clone()),
            ),
            local("src", sl_i.clone()),
            fun_ty(slice::from_ref(&i), i.clone()),
        ),
        var_e("i", i.clone()),
        i.clone(),
    );
    let sl_calc = bin(
        BinOp::Arith(Arith::Add, Num::Int),
        bin(
            BinOp::Arith(Arith::Mul, Num::Int),
            sl_get,
            int_lit(3),
            i.clone(),
        ),
        int_lit(7),
        i.clone(),
    );
    let sl_set = app(
        app(
            app(
                global(
                    "Simd",
                    "slice_set",
                    fun_ty(&[sl_i.clone(), i.clone(), i.clone()], i.clone()),
                ),
                local("dst", sl_i.clone()),
                fun_ty(&[i.clone(), i.clone()], i.clone()),
            ),
            var_e("i", i.clone()),
            fun_ty(slice::from_ref(&i), i.clone()),
        ),
        sl_calc,
        i.clone(),
    );
    let slice_xform = value_item(
        "transform_i32_slices",
        slice_xform_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![
                    param("src", sl_i.clone()),
                    param("dst", sl_i),
                    param("n", i.clone()),
                ],
                body: Box::new(expr(
                    ExprKind::Block(
                        vec![
                            Stmt::var("i".into(), Some(i.clone()), int_lit(0)),
                            Stmt::Expr(expr(
                                ExprKind::Loop {
                                    condition: Box::new(bin(
                                        BinOp::Lt,
                                        var_e("i", i.clone()),
                                        local("n", i.clone()),
                                        b,
                                    )),
                                    body: Box::new(expr(
                                        ExprKind::Block(
                                            vec![Stmt::Expr(sl_set), step_i(1)],
                                            Box::new(unit_e()),
                                        ),
                                        i.clone(),
                                    )),
                                },
                                i.clone(),
                            )),
                        ],
                        Box::new(local("n", i.clone())),
                    ),
                    i.clone(),
                )),
            },
            slice_xform_ty,
        ),
    );

    let sl_ty = fun_ty(slice::from_ref(&li), i.clone());
    let sum_list_each = value_item(
        "sum_list_each",
        sl_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("xs", li.clone())],
                body: Box::new(expr(
                    ExprKind::Block(
                        vec![
                            Stmt::var("acc".into(), Some(i.clone()), int_lit(0)),
                            Stmt::Expr(expr(
                                ExprKind::Each {
                                    stop: None,
                                    pat: Pat::Bind("x".into()),
                                    binder_types: vec![("x".into(), i.clone())],
                                    source: Box::new(local("xs", li)),
                                    body: Box::new(expr(
                                        ExprKind::Block(
                                            vec![Stmt::Assign(
                                                "acc".into(),
                                                bin(
                                                    BinOp::Arith(Arith::Add, Num::Int),
                                                    var_e("acc", i.clone()),
                                                    local("x", i.clone()),
                                                    i.clone(),
                                                ),
                                            )],
                                            Box::new(unit_e()),
                                        ),
                                        i.clone(),
                                    )),
                                },
                                i.clone(),
                            )),
                        ],
                        Box::new(var_e("acc", i.clone())),
                    ),
                    i,
                )),
            },
            sl_ty,
        ),
    );

    let mut items = foreigns;
    items.extend([
        byte_find,
        utf8_non_ascii,
        json_delim,
        int_xform,
        slice_xform,
        float_xform,
        sum_list_each,
        bool_xform,
    ]);
    let exports = [
        "byte_find",
        "utf8_first_non_ascii",
        "json_next_delim",
        "transform_i32",
        "transform_i32_slices",
        "transform_f64",
        "sum_list_each",
        "invert_bool_array",
    ]
    .into_iter()
    .map(|name| HostExport {
        name: name.into(),
        export_name: name.into(),
        span: s(),
    })
    .collect();
    let mut prog = make_program(vec![make_module("Simd", items, Vec::new(), exports)]);
    add_extra_lang(&mut prog);
    prog
}
