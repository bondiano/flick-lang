//! End-to-end `HashMap`/`HashSet`/`Trie`/`HashRing` benchmark IR fixture (`#2563`).

use std::slice;

use flick_ir::{Arith, BinOp, ExprKind, HostExport, Lit, Num, Program, Stmt};

use super::tests_fixtures::{
    app, bin, expr, fun_ty, global, int_lit, int_ty, local, make_module, param, s, str_ty,
    value_item,
};
use super::tests_transients_safety::{
    add_i, app2, app3, bool_ty, finish_collection_program, float_ty, hm_ty, hs_ty, let_s, opt_ty,
    ring_ty, str_lit, trie_ty, unwrap_opt_int, var_ref, var_s,
};

#[expect(
    clippy::too_many_lines,
    reason = "constructs end-to-end HashMap/HashSet/Trie/HashRing transient benchmark program"
)]
pub(super) fn build_transient_program() -> Program {
    let i = int_ty();
    let st = str_ty();
    let fl = float_ty();
    let m_ii = hm_ty(i.clone(), i.clone());
    let s_i = hs_ty(i.clone());
    let t_i = trie_ty(i.clone());
    let r_s = ring_ty(st.clone());

    let map_ins = fun_ty(&[i.clone(), i.clone(), m_ii.clone()], m_ii.clone());
    let map_rm = fun_ty(&[i.clone(), m_ii.clone()], m_ii.clone());
    let map_get = fun_ty(&[i.clone(), m_ii.clone()], opt_ty(i.clone()));
    let map_sz = fun_ty(slice::from_ref(&m_ii), i.clone());
    let set_ins = fun_ty(&[i.clone(), s_i.clone()], s_i.clone());
    let set_rm = fun_ty(&[i.clone(), s_i.clone()], s_i.clone());
    let set_sz = fun_ty(slice::from_ref(&s_i), i.clone());
    let trie_ins = fun_ty(&[st.clone(), i.clone(), t_i.clone()], t_i.clone());
    let trie_rm = fun_ty(&[st.clone(), t_i.clone()], t_i.clone());
    let trie_get = fun_ty(&[st.clone(), t_i.clone()], opt_ty(i.clone()));
    let trie_sz = fun_ty(slice::from_ref(&t_i), i.clone());
    let ring_mk = fun_ty(slice::from_ref(&i), r_s.clone());
    let ring_add = fun_ty(&[fl.clone(), st.clone(), r_s.clone()], r_s.clone());
    let ring_rm = fun_ty(&[st.clone(), r_s.clone()], r_s.clone());
    let ring_sz = fun_ty(slice::from_ref(&r_s), i.clone());

    let bench_map_body = expr(
        ExprKind::Block(
            vec![
                var_s("m", global("HashMap", "empty", m_ii.clone()), m_ii.clone()),
                var_s("idx", int_lit(0), i.clone()),
                Stmt::Expr(expr(
                    ExprKind::Loop {
                        condition: Box::new(bin(
                            BinOp::Lt,
                            var_ref("idx", i.clone()),
                            local("n", i.clone()),
                            bool_ty(),
                        )),
                        body: Box::new(expr(
                            ExprKind::Block(
                                vec![
                                    Stmt::Assign(
                                        "m".into(),
                                        app3(
                                            global("HashMap", "insert", map_ins.clone()),
                                            var_ref("idx", i.clone()),
                                            bin(
                                                BinOp::Arith(Arith::Mul, Num::Int),
                                                var_ref("idx", i.clone()),
                                                int_lit(3),
                                                i.clone(),
                                            ),
                                            var_ref("m", m_ii.clone()),
                                            m_ii.clone(),
                                        ),
                                    ),
                                    Stmt::Assign(
                                        "idx".into(),
                                        add_i(var_ref("idx", i.clone()), int_lit(1)),
                                    ),
                                ],
                                Box::new(int_lit(0)),
                            ),
                            i.clone(),
                        )),
                    },
                    i.clone(),
                )),
                let_s("snap", var_ref("m", m_ii.clone()), m_ii.clone()),
                var_s("m2", local("snap", m_ii.clone()), m_ii.clone()),
                var_s("j", int_lit(0), i.clone()),
                Stmt::Expr(expr(
                    ExprKind::Loop {
                        condition: Box::new(bin(
                            BinOp::Lt,
                            var_ref("j", i.clone()),
                            int_lit(200),
                            bool_ty(),
                        )),
                        body: Box::new(expr(
                            ExprKind::Block(
                                vec![
                                    Stmt::Assign(
                                        "m2".into(),
                                        app3(
                                            global("HashMap", "insert", map_ins),
                                            var_ref("j", i.clone()),
                                            int_lit(9999),
                                            var_ref("m2", m_ii.clone()),
                                            m_ii.clone(),
                                        ),
                                    ),
                                    Stmt::Assign(
                                        "m2".into(),
                                        app2(
                                            global("HashMap", "remove", map_rm),
                                            add_i(var_ref("j", i.clone()), int_lit(200)),
                                            var_ref("m2", m_ii.clone()),
                                            m_ii.clone(),
                                        ),
                                    ),
                                    Stmt::Assign(
                                        "j".into(),
                                        add_i(var_ref("j", i.clone()), int_lit(1)),
                                    ),
                                ],
                                Box::new(int_lit(0)),
                            ),
                            i.clone(),
                        )),
                    },
                    i.clone(),
                )),
                let_s(
                    "snap_v",
                    unwrap_opt_int(
                        app2(
                            global("HashMap", "lookup", map_get.clone()),
                            int_lit(10),
                            local("snap", m_ii.clone()),
                            opt_ty(i.clone()),
                        ),
                        -1,
                    ),
                    i.clone(),
                ),
                let_s(
                    "m2_v",
                    unwrap_opt_int(
                        app2(
                            global("HashMap", "lookup", map_get),
                            int_lit(10),
                            var_ref("m2", m_ii.clone()),
                            opt_ty(i.clone()),
                        ),
                        -1,
                    ),
                    i.clone(),
                ),
                let_s(
                    "sz2",
                    app(
                        global("HashMap", "size", map_sz),
                        var_ref("m2", m_ii),
                        i.clone(),
                    ),
                    i.clone(),
                ),
            ],
            Box::new(add_i(
                local("snap_v", i.clone()),
                add_i(local("m2_v", i.clone()), local("sz2", i.clone())),
            )),
        ),
        i.clone(),
    );

    let bench_all_body = expr(
        ExprKind::Block(
            vec![
                var_s("s", global("HashSet", "empty", s_i.clone()), s_i.clone()),
                var_s("k", int_lit(0), i.clone()),
                Stmt::Expr(expr(
                    ExprKind::Loop {
                        condition: Box::new(bin(
                            BinOp::Lt,
                            var_ref("k", i.clone()),
                            local("n", i.clone()),
                            bool_ty(),
                        )),
                        body: Box::new(expr(
                            ExprKind::Block(
                                vec![
                                    Stmt::Assign(
                                        "s".into(),
                                        app2(
                                            global("HashSet", "insert", set_ins),
                                            var_ref("k", i.clone()),
                                            var_ref("s", s_i.clone()),
                                            s_i.clone(),
                                        ),
                                    ),
                                    Stmt::Assign(
                                        "k".into(),
                                        add_i(var_ref("k", i.clone()), int_lit(1)),
                                    ),
                                ],
                                Box::new(int_lit(0)),
                            ),
                            i.clone(),
                        )),
                    },
                    i.clone(),
                )),
                let_s(
                    "s2",
                    app2(
                        global("HashSet", "remove", set_rm),
                        int_lit(0),
                        var_ref("s", s_i.clone()),
                        s_i.clone(),
                    ),
                    s_i.clone(),
                ),
                let_s(
                    "t0",
                    app3(
                        global("Trie", "insert", trie_ins.clone()),
                        str_lit("alpha"),
                        int_lit(10),
                        global("Trie", "empty", t_i.clone()),
                        t_i.clone(),
                    ),
                    t_i.clone(),
                ),
                let_s(
                    "t1",
                    app3(
                        global("Trie", "insert", trie_ins.clone()),
                        str_lit("alpine"),
                        int_lit(20),
                        local("t0", t_i.clone()),
                        t_i.clone(),
                    ),
                    t_i.clone(),
                ),
                let_s(
                    "t2",
                    app3(
                        global("Trie", "insert", trie_ins),
                        str_lit("beta"),
                        int_lit(30),
                        local("t1", t_i.clone()),
                        t_i.clone(),
                    ),
                    t_i.clone(),
                ),
                let_s(
                    "t3",
                    app2(
                        global("Trie", "remove", trie_rm),
                        str_lit("alpha"),
                        local("t2", t_i.clone()),
                        t_i.clone(),
                    ),
                    t_i.clone(),
                ),
                let_s(
                    "r0",
                    app(
                        global("HashRing", "make", ring_mk),
                        int_lit(16),
                        r_s.clone(),
                    ),
                    r_s.clone(),
                ),
                let_s(
                    "r1",
                    app3(
                        global("HashRing", "add", ring_add.clone()),
                        expr(ExprKind::Lit(Lit::Float(1.0)), fl.clone()),
                        str_lit("n1"),
                        local("r0", r_s.clone()),
                        r_s.clone(),
                    ),
                    r_s.clone(),
                ),
                let_s(
                    "r2",
                    app3(
                        global("HashRing", "add", ring_add),
                        expr(ExprKind::Lit(Lit::Float(2.0)), fl),
                        str_lit("n2"),
                        local("r1", r_s.clone()),
                        r_s.clone(),
                    ),
                    r_s.clone(),
                ),
                let_s(
                    "r3",
                    app2(
                        global("HashRing", "remove", ring_rm),
                        str_lit("n1"),
                        local("r2", r_s.clone()),
                        r_s.clone(),
                    ),
                    r_s.clone(),
                ),
                let_s(
                    "ssz",
                    app(
                        global("HashSet", "size", set_sz),
                        local("s2", s_i),
                        i.clone(),
                    ),
                    i.clone(),
                ),
                let_s(
                    "tsz",
                    app(
                        global("Trie", "size", trie_sz),
                        local("t3", t_i.clone()),
                        i.clone(),
                    ),
                    i.clone(),
                ),
                let_s(
                    "tv",
                    unwrap_opt_int(
                        app2(
                            global("Trie", "get", trie_get),
                            str_lit("alpine"),
                            local("t3", t_i),
                            opt_ty(i.clone()),
                        ),
                        -1,
                    ),
                    i.clone(),
                ),
                let_s(
                    "rsz",
                    app(
                        global("HashRing", "size", ring_sz),
                        local("r3", r_s),
                        i.clone(),
                    ),
                    i.clone(),
                ),
            ],
            Box::new(add_i(
                local("ssz", i.clone()),
                add_i(
                    local("tsz", i.clone()),
                    add_i(local("tv", i.clone()), local("rsz", i.clone())),
                ),
            )),
        ),
        i.clone(),
    );

    let app_mod = make_module(
        "App",
        vec![
            value_item(
                "bench_map",
                fun_ty(slice::from_ref(&i), i.clone()),
                expr(
                    ExprKind::Lambda {
                        params: vec![param("n", i.clone())],
                        body: Box::new(bench_map_body),
                    },
                    fun_ty(slice::from_ref(&i), i.clone()),
                ),
            ),
            value_item(
                "bench_all_colls",
                fun_ty(slice::from_ref(&i), i.clone()),
                expr(
                    ExprKind::Lambda {
                        params: vec![param("n", i.clone())],
                        body: Box::new(bench_all_body),
                    },
                    fun_ty(slice::from_ref(&i), i.clone()),
                ),
            ),
        ],
        Vec::new(),
        vec![
            HostExport {
                name: "bench_map".into(),
                export_name: "bench_map".into(),
                span: s(),
            },
            HostExport {
                name: "bench_all_colls".into(),
                export_name: "bench_all_colls".into(),
                span: s(),
            },
        ],
    );
    finish_collection_program(app_mod)
}
