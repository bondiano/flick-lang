//! End-to-end execution regression test for POSIX `Queue`, `Deferred`, `Ref`,
//! and fused `Stream.from_queue` pipelines.

use std::path::Path;
use std::process::Command;
use std::{env, fs, process, slice};

use flick_ir::{
    Adapter, Arith, BinOp, Binding, Expr, ExprKind, Foreign, ForeignMode, IrType, Item, ItemKind,
    Lit, Num, Pat, Stmt, TypeRef,
};

use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_cps_fixtures::host_export;
use super::tests_fixtures::{
    app, bin, expr, fun_ty, global, int_lit, int_ty, local, make_module, make_program, param, s,
    value_item,
};
use super::{EmitOptions, EmittedModule, emit_with_options};

pub(super) fn foreign_item(name: &str, fmod: &str, fname: &str, arity: usize, ty: TypeRef) -> Item {
    Item {
        span: s(),
        kind: ItemKind::Foreign(Foreign {
            name: name.into(),
            source_name: None,
            mode: ForeignMode::Effect,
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
    }
}

pub(super) fn named_ty(module: &str, name: &str, args: Vec<TypeRef>) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: module.into(),
        name: name.into(),
        args,
    })
}

pub(super) fn compile_and_run_http(emitted: &EmittedModule, tag: &str, driver_c: &str) {
    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }
    let tmp = env::temp_dir().join(format!("flick-http-streams-{tag}-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");
    for (rel, body) in emitted.runtime_usage.selected_files() {
        let p = tmp.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).expect("mkdir rt");
        }
        fs::write(p, body).expect("write rt");
    }
    let ll = tmp.join("mod.ll");
    let bc = tmp.join("mod.bc");
    let obj = tmp.join("mod.o");
    let drv = tmp.join("driver.c");
    let exe = tmp.join("app");
    fs::write(&ll, &emitted.llvm_ir).expect("write ll");
    fs::write(&drv, driver_c).expect("write driver");
    assert!(
        Command::new("opt")
            .args([
                "-passes=verify,default<O2>",
                ll.to_str().expect("ll"),
                "-o",
                bc.to_str().expect("bc"),
            ])
            .status()
            .expect("opt")
            .success(),
        "opt failed for {tag}"
    );
    assert!(
        Command::new("llc")
            .args([
                "-O2",
                "-relocation-model=pic",
                "-filetype=obj",
                bc.to_str().expect("bc"),
                "-o",
                obj.to_str().expect("obj"),
            ])
            .status()
            .expect("llc")
            .success(),
        "llc failed for {tag}"
    );
    let mut cc = Command::new("clang");
    cc.args([
        "-O2",
        "-std=c99",
        "-pthread",
        "-Wno-unused-command-line-argument",
        &format!("-I{}", tmp.join("runtime/include").display()),
        obj.to_str().expect("obj"),
        drv.to_str().expect("drv"),
    ]);
    for (rel, _) in emitted.runtime_usage.selected_files() {
        if Path::new(rel)
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("c"))
        {
            cc.arg(tmp.join(rel));
        }
    }
    cc.args(["-lm", "-o", exe.to_str().expect("exe")]);
    assert!(
        cc.status().expect("clang").success(),
        "clang failed for {tag}"
    );
    let out = Command::new(&exe).output().expect("run exe");
    assert!(
        out.status.success(),
        "{tag} failed: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "builds end-to-end Queue, Deferred, Ref, and fused Stream.from_queue IR fixture"
)]
fn queue_deferred_ref_and_stream_from_queue_execute_cleanly() {
    let i = int_ty();
    let b = named_ty("Prelude", "Bool", Vec::new());
    let u = named_ty("Prelude", "Unit", Vec::new());
    let q_ty = named_ty("Queue", "Queue", vec![i.clone()]);
    let d_ty = named_ty("Deferred", "Deferred", vec![i.clone()]);
    let st_ty = named_ty("Stream.Core", "Stream", vec![i.clone()]);
    let r_ty = named_ty("Ref", "Ref", vec![i.clone()]);
    let map_fn_ty = fun_ty(slice::from_ref(&i), i.clone());
    let fold_fn_ty = fun_ty(&[i.clone(), i.clone()], i.clone());

    let q_mod = make_module(
        "Queue",
        vec![
            foreign_item(
                "bounded",
                "flick:Queue",
                "bounded",
                1,
                fun_ty(slice::from_ref(&i), q_ty.clone()),
            ),
            foreign_item(
                "offer",
                "flick:Queue",
                "offer",
                2,
                fun_ty(&[i.clone(), q_ty.clone()], b.clone()),
            ),
            foreign_item(
                "end",
                "flick:Queue",
                "end",
                1,
                fun_ty(slice::from_ref(&q_ty), b.clone()),
            ),
        ],
        Vec::new(),
        Vec::new(),
    );
    let d_mod = make_module(
        "Deferred",
        vec![
            foreign_item(
                "make",
                "flick:Deferred",
                "make",
                1,
                fun_ty(slice::from_ref(&u), d_ty.clone()),
            ),
            foreign_item(
                "succeed",
                "flick:Deferred",
                "succeed",
                2,
                fun_ty(&[i.clone(), d_ty.clone()], b.clone()),
            ),
            foreign_item(
                "await_",
                "flick:Deferred",
                "await",
                1,
                fun_ty(slice::from_ref(&d_ty), i.clone()),
            ),
        ],
        Vec::new(),
        Vec::new(),
    );
    let st_mod = make_module(
        "Stream",
        vec![
            foreign_item(
                "from_queue",
                "flick:Stream",
                "fromQueue",
                1,
                fun_ty(slice::from_ref(&q_ty), st_ty.clone()),
            ),
            foreign_item(
                "map",
                "flick:Stream",
                "map",
                2,
                fun_ty(&[map_fn_ty.clone(), st_ty.clone()], st_ty.clone()),
            ),
            foreign_item(
                "run_fold",
                "flick:Stream",
                "flickRunFold",
                3,
                fun_ty(&[i.clone(), fold_fn_ty.clone(), st_ty.clone()], i.clone()),
            ),
        ],
        Vec::new(),
        Vec::new(),
    );
    let r_mod = make_module(
        "Ref",
        vec![
            foreign_item(
                "make",
                "flick:rt",
                "refMake",
                1,
                fun_ty(slice::from_ref(&i), r_ty.clone()),
            ),
            foreign_item(
                "get",
                "flick:rt",
                "refGet",
                1,
                fun_ty(slice::from_ref(&r_ty), i.clone()),
            ),
            foreign_item(
                "set",
                "flick:rt",
                "refSet",
                2,
                fun_ty(&[r_ty.clone(), i.clone()], u.clone()),
            ),
        ],
        Vec::new(),
        Vec::new(),
    );

    let call2 = |m: &str, n: &str, ft: TypeRef, a1: Expr, a2: Expr, rt: TypeRef| {
        app(app(global(m, n, ft), a1, rt.clone()), a2, rt)
    };
    let map_cb = expr(
        ExprKind::Lambda {
            params: vec![param("x", i.clone())],
            body: Box::new(bin(
                BinOp::Arith(Arith::Mul, Num::Int),
                local("x", i.clone()),
                int_lit(3),
                i.clone(),
            )),
        },
        map_fn_ty.clone(),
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
        fold_fn_ty.clone(),
    );
    let body = expr(
        ExprKind::Block(
            vec![
                Stmt::Let {
                    pat: Pat::Bind("q".into()),
                    binder_types: vec![("q".into(), q_ty.clone())],
                    value: app(
                        global(
                            "Queue",
                            "bounded",
                            fun_ty(slice::from_ref(&i), q_ty.clone()),
                        ),
                        int_lit(8),
                        q_ty.clone(),
                    ),
                },
                Stmt::Expr(call2(
                    "Queue",
                    "offer",
                    fun_ty(&[i.clone(), q_ty.clone()], b.clone()),
                    int_lit(10),
                    local("q", q_ty.clone()),
                    b.clone(),
                )),
                Stmt::Expr(call2(
                    "Queue",
                    "offer",
                    fun_ty(&[i.clone(), q_ty.clone()], b.clone()),
                    int_lit(20),
                    local("q", q_ty.clone()),
                    b.clone(),
                )),
                Stmt::Expr(app(
                    global("Queue", "end", fun_ty(slice::from_ref(&q_ty), b.clone())),
                    local("q", q_ty.clone()),
                    b.clone(),
                )),
                Stmt::Let {
                    pat: Pat::Bind("sum".into()),
                    binder_types: vec![("sum".into(), i.clone())],
                    value: app(
                        app(
                            app(
                                global(
                                    "Stream",
                                    "run_fold",
                                    fun_ty(&[i.clone(), fold_fn_ty, st_ty.clone()], i.clone()),
                                ),
                                int_lit(0),
                                i.clone(),
                            ),
                            fold_cb,
                            i.clone(),
                        ),
                        call2(
                            "Stream",
                            "map",
                            fun_ty(&[map_fn_ty, st_ty.clone()], st_ty.clone()),
                            map_cb,
                            app(
                                global(
                                    "Stream",
                                    "from_queue",
                                    fun_ty(slice::from_ref(&q_ty), st_ty.clone()),
                                ),
                                local("q", q_ty),
                                st_ty.clone(),
                            ),
                            st_ty,
                        ),
                        i.clone(),
                    ),
                },
                Stmt::Let {
                    pat: Pat::Bind("r".into()),
                    binder_types: vec![("r".into(), r_ty.clone())],
                    value: app(
                        global("Ref", "make", fun_ty(slice::from_ref(&i), r_ty.clone())),
                        local("sum", i.clone()),
                        r_ty.clone(),
                    ),
                },
                Stmt::Expr(call2(
                    "Ref",
                    "set",
                    fun_ty(&[r_ty.clone(), i.clone()], u.clone()),
                    local("r", r_ty.clone()),
                    bin(
                        BinOp::Arith(Arith::Add, Num::Int),
                        app(
                            global("Ref", "get", fun_ty(slice::from_ref(&r_ty), i.clone())),
                            local("r", r_ty.clone()),
                            i.clone(),
                        ),
                        int_lit(7),
                        i.clone(),
                    ),
                    u.clone(),
                )),
                Stmt::Let {
                    pat: Pat::Bind("d".into()),
                    binder_types: vec![("d".into(), d_ty.clone())],
                    value: app(
                        global(
                            "Deferred",
                            "make",
                            fun_ty(slice::from_ref(&u), d_ty.clone()),
                        ),
                        expr(ExprKind::Lit(Lit::Unit), u),
                        d_ty.clone(),
                    ),
                },
                Stmt::Expr(call2(
                    "Deferred",
                    "succeed",
                    fun_ty(&[i.clone(), d_ty.clone()], b.clone()),
                    app(
                        global("Ref", "get", fun_ty(slice::from_ref(&r_ty), i.clone())),
                        local("r", r_ty),
                        i.clone(),
                    ),
                    local("d", d_ty.clone()),
                    b,
                )),
            ],
            Box::new(app(
                global(
                    "Deferred",
                    "await_",
                    fun_ty(slice::from_ref(&d_ty), i.clone()),
                ),
                local("d", d_ty),
                i.clone(),
            )),
        ),
        i.clone(),
    );
    let main_mod = make_module(
        "StreamTest",
        vec![value_item(
            "run",
            fun_ty(slice::from_ref(&i), i.clone()),
            expr(
                ExprKind::Lambda {
                    params: vec![param("_n", i.clone())],
                    body: Box::new(body),
                },
                fun_ty(slice::from_ref(&i), i.clone()),
            ),
        )],
        Vec::new(),
        vec![host_export("run")],
    );
    let prog = make_program(vec![q_mod, d_mod, st_mod, r_mod, main_mod]);
    let emitted = emit_with_options(
        &prog,
        None,
        &[("StreamTest".into(), "run".into())],
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit");
    assert!(
        emitted.llvm_ir.contains("flick_par_queue_take_batch"),
        "expected fused queue-stream batch loop in emitted IR"
    );
    let sym = &emitted.exports[0].llvm_symbol;
    let driver = format!(
        r#"
#include <stdio.h>
#include "flick_native.h"
extern int32_t {sym}(int32_t);
int main(void) {{
    int32_t got = {sym}(0);
    if (got != 97) {{ fprintf(stderr, "expected 97, got %d\n", got); return 1; }}
    flick_rc_pool_drain();
    flick_alloc_stats_t st = flick_alloc_stats();
    if (st.live_allocations != 0u) {{
        fprintf(stderr, "leaked %llu allocs\n", (unsigned long long)st.live_allocations);
        return 2;
    }}
    return 0;
}}
"#
    );
    compile_and_run_http(&emitted, "queue-stream", &driver);
}
