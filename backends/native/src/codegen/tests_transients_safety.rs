//! Shared stdlib collection IR helpers and safety fixture for native transient tests (`#2563`).

use std::slice;

use flick_ir::{
    Adapter, Arith, Arm, BinOp, Binding, Constructor, ConstructorDecl, Expr, ExprKind, Foreign,
    ForeignMode, HostExport, IrType, Item, ItemKind, Lang, LangItem, Lit, Module, Namespace, Num,
    Pat, Program, Rep, Stmt, TypeDecl, TypeRef,
};

use super::tests_fixtures::{
    app, bin, expr, fun_ty, global, int_lit, int_ty, local, make_module, make_program, param, s,
    str_ty, value_item,
};

pub(super) fn named_ty(module: &str, name: &str, args: Vec<TypeRef>) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: module.into(),
        name: name.into(),
        args,
    })
}

pub(super) fn bool_ty() -> TypeRef {
    named_ty("Prelude", "Bool", Vec::new())
}

pub(super) fn float_ty() -> TypeRef {
    named_ty("Prelude", "Float", Vec::new())
}

pub(super) fn opt_ty(inner: TypeRef) -> TypeRef {
    named_ty("Option", "Option", vec![inner])
}

pub(super) fn hm_ty(k: TypeRef, v: TypeRef) -> TypeRef {
    named_ty("HashMap", "HashMap", vec![k, v])
}

pub(super) fn hs_ty(k: TypeRef) -> TypeRef {
    named_ty("HashSet", "HashSet", vec![k])
}

pub(super) fn trie_ty(v: TypeRef) -> TypeRef {
    named_ty("Trie", "Trie", vec![v])
}

pub(super) fn ring_ty(v: TypeRef) -> TypeRef {
    named_ty("HashRing", "HashRing", vec![v])
}

pub(super) fn let_s(name: &str, value: Expr, ty: TypeRef) -> Stmt {
    Stmt::Let {
        pat: Pat::Bind(name.into()),
        value,
        binder_types: vec![(name.into(), ty)],
    }
}

pub(super) fn var_s(name: &str, value: Expr, ty: TypeRef) -> Stmt {
    Stmt::Var {
        name: name.into(),
        value,
        ty: Some(ty),
    }
}

pub(super) fn var_ref(name: &str, ty: TypeRef) -> Expr {
    expr(ExprKind::Var(name.into()), ty)
}

pub(super) fn str_lit(v: &str) -> Expr {
    expr(ExprKind::Lit(Lit::String(v.into())), str_ty())
}

pub(super) fn add_i(a: Expr, b: Expr) -> Expr {
    bin(BinOp::Arith(Arith::Add, Num::Int), a, b, int_ty())
}

pub(super) fn app2(f: Expr, a: Expr, b: Expr, ret: TypeRef) -> Expr {
    let mid = fun_ty(slice::from_ref(b.ty.as_ref().expect("b ty")), ret.clone());
    app(app(f, a, mid), b, ret)
}

pub(super) fn app3(f: Expr, a: Expr, b: Expr, c: Expr, ret: TypeRef) -> Expr {
    let f2 = fun_ty(slice::from_ref(c.ty.as_ref().expect("c ty")), ret.clone());
    let f1 = fun_ty(slice::from_ref(b.ty.as_ref().expect("b ty")), f2.clone());
    app(app(app(f, a, f1), b, f2), c, ret)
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

pub(super) fn unwrap_opt_int(e: Expr, fallback: i32) -> Expr {
    let some_ctor = Constructor {
        module: "Option".into(),
        ty: "Option".into(),
        name: "Some".into(),
        arity: 1,
        rep: Rep::Tagged,
        dicts: 0,
        fields: vec![int_ty()],
        type_args: vec![int_ty()],
    };
    let none_ctor = Constructor {
        module: "Option".into(),
        ty: "Option".into(),
        name: "None".into(),
        arity: 0,
        rep: Rep::Tagged,
        dicts: 0,
        fields: Vec::new(),
        type_args: vec![int_ty()],
    };
    expr(
        ExprKind::Match(
            Box::new(e),
            vec![
                Arm {
                    pat: Pat::Con(some_ctor, vec![Pat::Bind("v".into())]),
                    guard: None,
                    body: local("v", int_ty()),
                    binder_types: vec![("v".into(), int_ty())],
                },
                Arm {
                    pat: Pat::Con(none_ctor, Vec::new()),
                    guard: None,
                    body: int_lit(fallback),
                    binder_types: Vec::new(),
                },
            ],
        ),
        int_ty(),
    )
}

#[expect(
    clippy::too_many_lines,
    reason = "declares stdlib HashMap/HashSet/Trie/HashRing foreign modules for test fixtures"
)]
pub(super) fn finish_collection_program(app_mod: Module) -> Program {
    let i = int_ty();
    let st = str_ty();
    let fl = float_ty();
    let b = bool_ty();
    let m_ii = hm_ty(i.clone(), i.clone());
    let s_i = hs_ty(i.clone());
    let t_i = trie_ty(i.clone());
    let r_s = ring_ty(st.clone());

    let opt_mod = make_module(
        "Option",
        Vec::new(),
        vec![TypeDecl {
            name: "Option".into(),
            params: vec!["a".into()],
            error: false,
            constructors: vec![
                ctor_decl("Some", vec![TypeRef::new(IrType::Var("a".into()))]),
                ctor_decl("None", Vec::new()),
            ],
            alias: None,
            foreign_forms: Vec::new(),
        }],
        Vec::new(),
    );
    let map_mod = make_module(
        "HashMap",
        vec![
            foreign_item("empty", "flick:rt", "hashMapEmpty", 0, m_ii.clone()),
            foreign_item(
                "insert",
                "flick:rt",
                "hashMapInsert",
                3,
                fun_ty(&[i.clone(), i.clone(), m_ii.clone()], m_ii.clone()),
            ),
            foreign_item(
                "remove",
                "flick:rt",
                "hashMapRemove",
                2,
                fun_ty(&[i.clone(), m_ii.clone()], m_ii.clone()),
            ),
            foreign_item(
                "lookup",
                "flick:rt",
                "hashMapGet",
                2,
                fun_ty(&[i.clone(), m_ii.clone()], opt_ty(i.clone())),
            ),
            foreign_item(
                "size",
                "flick:rt",
                "hashMapSize",
                1,
                fun_ty(slice::from_ref(&m_ii), i.clone()),
            ),
        ],
        Vec::new(),
        Vec::new(),
    );
    let set_mod = make_module(
        "HashSet",
        vec![
            foreign_item("empty", "flick:rt", "hashSetEmpty", 0, s_i.clone()),
            foreign_item(
                "insert",
                "flick:rt",
                "hashSetInsert",
                2,
                fun_ty(&[i.clone(), s_i.clone()], s_i.clone()),
            ),
            foreign_item(
                "remove",
                "flick:rt",
                "hashSetRemove",
                2,
                fun_ty(&[i.clone(), s_i.clone()], s_i.clone()),
            ),
            foreign_item(
                "has",
                "flick:rt",
                "hashSetHas",
                2,
                fun_ty(&[i.clone(), s_i.clone()], b.clone()),
            ),
            foreign_item(
                "size",
                "flick:rt",
                "hashSetSize",
                1,
                fun_ty(slice::from_ref(&s_i), i.clone()),
            ),
        ],
        Vec::new(),
        Vec::new(),
    );
    let trie_mod = make_module(
        "Trie",
        vec![
            foreign_item("empty", "flick:rt", "trieEmpty", 0, t_i.clone()),
            foreign_item(
                "insert",
                "flick:rt",
                "trieInsert",
                3,
                fun_ty(&[st.clone(), i.clone(), t_i.clone()], t_i.clone()),
            ),
            foreign_item(
                "remove",
                "flick:rt",
                "trieRemove",
                2,
                fun_ty(&[st.clone(), t_i.clone()], t_i.clone()),
            ),
            foreign_item(
                "get",
                "flick:rt",
                "trieGet",
                2,
                fun_ty(&[st.clone(), t_i.clone()], opt_ty(i.clone())),
            ),
            foreign_item(
                "size",
                "flick:rt",
                "trieSize",
                1,
                fun_ty(slice::from_ref(&t_i), i.clone()),
            ),
        ],
        Vec::new(),
        Vec::new(),
    );
    let ring_mod = make_module(
        "HashRing",
        vec![
            foreign_item(
                "make",
                "flick:rt",
                "hashRingMake",
                1,
                fun_ty(slice::from_ref(&i), r_s.clone()),
            ),
            foreign_item(
                "add",
                "flick:rt",
                "hashRingAdd",
                3,
                fun_ty(&[fl, st.clone(), r_s.clone()], r_s.clone()),
            ),
            foreign_item(
                "remove",
                "flick:rt",
                "hashRingRemove",
                2,
                fun_ty(&[st.clone(), r_s.clone()], r_s.clone()),
            ),
            foreign_item(
                "has",
                "flick:rt",
                "hashRingHas",
                2,
                fun_ty(&[st, r_s.clone()], b),
            ),
            foreign_item(
                "size",
                "flick:rt",
                "hashRingSize",
                1,
                fun_ty(slice::from_ref(&r_s), i),
            ),
        ],
        Vec::new(),
        Vec::new(),
    );
    let mut prog = make_program(vec![opt_mod, map_mod, set_mod, trie_mod, ring_mod, app_mod]);
    prog.lang.push(LangItem {
        lang: Lang::Float.name().into(),
        module: "Prelude".into(),
        namespace: Namespace::Type,
        name: "Float".into(),
        package: None,
    });
    prog
}

/// Builds a program where an intermediate `HashMap` is aliased in a tuple AND
/// captured by a closure — the pass must decline mutating across the alias.
#[expect(
    clippy::too_many_lines,
    reason = "constructs synthetic tuple-alias and escaping-closure safety IR fixture"
)]
pub(super) fn build_declined_safety_program() -> Program {
    let i = int_ty();
    let m_ii = hm_ty(i.clone(), i.clone());
    let hm_ins = fun_ty(&[i.clone(), i.clone(), m_ii.clone()], m_ii.clone());
    let hm_get = fun_ty(&[i.clone(), m_ii.clone()], opt_ty(i.clone()));
    let pair_ty = TypeRef::new(IrType::Tuple(vec![m_ii.clone(), i.clone()]));
    let getter_ty = fun_ty(slice::from_ref(&i), opt_ty(i.clone()));

    let body = expr(
        ExprKind::Block(
            vec![
                let_s(
                    "m0",
                    app3(
                        global("HashMap", "insert", hm_ins.clone()),
                        int_lit(1),
                        int_lit(10),
                        global("HashMap", "empty", m_ii.clone()),
                        m_ii.clone(),
                    ),
                    m_ii.clone(),
                ),
                let_s(
                    "holder",
                    expr(
                        ExprKind::Tuple(vec![local("m0", m_ii.clone()), int_lit(7)]),
                        pair_ty.clone(),
                    ),
                    pair_ty.clone(),
                ),
                let_s(
                    "getter",
                    expr(
                        ExprKind::Lambda {
                            params: vec![param("k", i.clone())],
                            body: Box::new(app2(
                                global("HashMap", "lookup", hm_get.clone()),
                                local("k", i.clone()),
                                local("m0", m_ii.clone()),
                                opt_ty(i.clone()),
                            )),
                        },
                        getter_ty.clone(),
                    ),
                    getter_ty.clone(),
                ),
                let_s(
                    "m1",
                    app3(
                        global("HashMap", "insert", hm_ins),
                        int_lit(1),
                        int_lit(99),
                        local("m0", m_ii.clone()),
                        m_ii.clone(),
                    ),
                    m_ii.clone(),
                ),
                let_s(
                    "from_holder",
                    expr(
                        ExprKind::Match(
                            Box::new(local("holder", pair_ty)),
                            vec![Arm {
                                pat: Pat::Tuple(vec![Pat::Bind("snap".into()), Pat::Wild]),
                                guard: None,
                                body: unwrap_opt_int(
                                    app2(
                                        global("HashMap", "lookup", hm_get.clone()),
                                        int_lit(1),
                                        local("snap", m_ii.clone()),
                                        opt_ty(i.clone()),
                                    ),
                                    -1,
                                ),
                                binder_types: vec![("snap".into(), m_ii.clone())],
                            }],
                        ),
                        i.clone(),
                    ),
                    i.clone(),
                ),
                let_s(
                    "from_closure",
                    unwrap_opt_int(
                        app(local("getter", getter_ty), int_lit(1), opt_ty(i.clone())),
                        -1,
                    ),
                    i.clone(),
                ),
                let_s(
                    "from_new",
                    unwrap_opt_int(
                        app2(
                            global("HashMap", "lookup", hm_get),
                            int_lit(1),
                            local("m1", m_ii),
                            opt_ty(i.clone()),
                        ),
                        -1,
                    ),
                    i.clone(),
                ),
            ],
            Box::new(add_i(
                local("from_holder", i.clone()),
                add_i(
                    local("from_closure", i.clone()),
                    local("from_new", i.clone()),
                ),
            )),
        ),
        i.clone(),
    );

    let app_mod = make_module(
        "Safety",
        vec![value_item(
            "check_alias",
            fun_ty(slice::from_ref(&i), i.clone()),
            expr(
                ExprKind::Lambda {
                    params: vec![param("_u", i.clone())],
                    body: Box::new(body),
                },
                fun_ty(slice::from_ref(&i), i.clone()),
            ),
        )],
        Vec::new(),
        vec![HostExport {
            name: "check_alias".into(),
            export_name: "check_alias".into(),
            span: s(),
        }],
    );
    finish_collection_program(app_mod)
}
