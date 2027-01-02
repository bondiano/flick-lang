//! Release `ir_opt` codegen regression tests for `flick/native`:
//! 1. CPS abort/control handler arms with untyped `OpArm` lambdas recover the
//!    unboxed `Perform` argument type after `ir_opt` collapses single-arm matches.
//! 2. Boxed-representation (`Fallback` mode) lambdas preserve `LlvmType::Ptr`
//!    return ABI even when their body carries a concrete `TypeRef` (e.g. `Unit`).

use std::path::Path;
use std::process::Command;
use std::{env, fs, process, slice};

use flick_ir::{
    Arith, Arm, BinOp, Expr, ExprKind, Handled, Handler, IrType, Lit, Num, OpArm, OpClass, Pat,
    Stmt, TypeRef,
};

use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_cps_fixtures::{host_export, perform_expr};
use super::tests_fixtures::{
    app, bin, bool_ty, expr, fun_ty, global, int_lit, int_ty, local, make_module, make_program,
    param, value_item,
};
use super::{EmitOptions, EmittedModule, emit_with_options};

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "constructs full Flick IR module fixture for CPS abort handler regression"
)]
fn cps_abort_handler_unpacks_unboxed_perform_arg_after_release_ir_opt() {
    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }

    let i = int_ty();
    let b = bool_ty();
    let sp = int_lit(0).span;
    let i_to_i = fun_ty(slice::from_ref(&i), i.clone());
    let body_fn = expr(
        ExprKind::Lambda {
            params: vec![param("n", i.clone())],
            body: Box::new(expr(
                ExprKind::If(
                    Box::new(bin(BinOp::Le, local("n", i.clone()), int_lit(0), b)),
                    Box::new(int_lit(0)),
                    Box::new(perform_expr(
                        "Halt",
                        "stop",
                        bin(
                            BinOp::Arith(Arith::Add, Num::Int),
                            local("n", i.clone()),
                            int_lit(91),
                            i.clone(),
                        ),
                        i.clone(),
                    )),
                ),
                i.clone(),
            )),
        },
        i_to_i.clone(),
    );
    let mut untyped_arg = param("$arg", i.clone());
    untyped_arg.ty = None;
    let mut untyped_resume = param("_resume", i_to_i.clone());
    untyped_resume.ty = None;
    let run_body = expr(
        ExprKind::Handle(Box::new(Handler {
            body: app(
                global("AbortBox", "probe", i_to_i.clone()),
                local("start", i.clone()),
                i.clone(),
            ),
            effects: vec![Handled {
                record: false,
                effect: "Halt".into(),
                operations: vec![OpArm {
                    name: "stop".into(),
                    class: OpClass::Control,
                    dicts: 0,
                    arity: 1,
                    covers: true,
                    function: Expr::new(
                        ExprKind::Lambda {
                            params: vec![untyped_arg, untyped_resume],
                            body: Box::new(expr(
                                ExprKind::Match(
                                    Box::new(Expr::new(ExprKind::Local("$arg".into()), sp)),
                                    vec![Arm {
                                        pat: Pat::Bind("code".into()),
                                        binder_types: vec![("code".into(), i.clone())],
                                        guard: None,
                                        body: bin(
                                            BinOp::Arith(Arith::Add, Num::Int),
                                            bin(
                                                BinOp::Arith(Arith::Mul, Num::Int),
                                                local("code", i.clone()),
                                                int_lit(2),
                                                i.clone(),
                                            ),
                                            int_lit(5),
                                            i.clone(),
                                        ),
                                    }],
                                ),
                                i.clone(),
                            )),
                        },
                        sp,
                    ),
                }],
            }],
            errors: Vec::new(),
            ret: None,
        })),
        i.clone(),
    );
    let run_fn = expr(
        ExprKind::Lambda {
            params: vec![param("start", i.clone())],
            body: Box::new(run_body),
        },
        i_to_i.clone(),
    );
    let module = make_module(
        "AbortBox",
        vec![
            value_item("probe", i_to_i.clone(), body_fn),
            value_item("run", i_to_i, run_fn),
        ],
        Vec::new(),
        vec![host_export("run")],
    );
    let prog = make_program(vec![module]);
    let em = emit_with_options(
        &prog,
        None,
        &[("AbortBox".into(), "run".into())],
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit AbortBox");
    run_emitted_with_c_driver(
        &em,
        "abort-box",
        "#include <stdint.h>\nextern int32_t run(int32_t);\nint main(void) { return run(12) == (12 + 91) * 2 + 5 ? 0 : 1; }\n",
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "constructs full Flick IR module fixture for polymorphic boxed-ABI lambda regression"
)]
fn boxed_rep_lambda_returns_ptr_even_with_concrete_body_type() {
    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }

    let i = int_ty();
    let u = TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Unit".into(),
        args: Vec::new(),
    });
    let u_lit = expr(ExprKind::Lit(Lit::Unit), u.clone());
    let i_to_u = fun_ty(slice::from_ref(&i), u.clone());
    let a_ty = TypeRef::new(IrType::Var("a".into()));
    let cb_ty = fun_ty(&[a_ty.clone(), i.clone()], u.clone());
    let poly_ty = TypeRef::new(IrType::Forall {
        vars: vec!["a".into()],
        constraints: Vec::new(),
        body: fun_ty(&[a_ty.clone(), cb_ty.clone()], i.clone()),
    });

    let invoke_body = expr(
        ExprKind::Lambda {
            params: vec![param("x", a_ty.clone()), param("cb", cb_ty)],
            body: Box::new(expr(
                ExprKind::Block(
                    vec![Stmt::Expr(app(
                        app(
                            local("cb", fun_ty(&[a_ty.clone(), i.clone()], u.clone())),
                            local("x", a_ty),
                            i_to_u.clone(),
                        ),
                        int_lit(7),
                        u.clone(),
                    ))],
                    Box::new(int_lit(42)),
                ),
                i.clone(),
            )),
        },
        poly_ty.clone(),
    );
    let noop_body = expr(
        ExprKind::Lambda {
            params: vec![param("_n", i.clone())],
            body: Box::new(u_lit),
        },
        i_to_u.clone(),
    );
    let curried_cb = expr(
        ExprKind::Lambda {
            params: vec![param("v", i.clone())],
            body: Box::new(expr(
                ExprKind::Lambda {
                    params: vec![param("y", i.clone())],
                    body: Box::new(app(
                        global("BoxedRet", "noop", i_to_u.clone()),
                        local("y", i.clone()),
                        u.clone(),
                    )),
                },
                i_to_u.clone(),
            )),
        },
        fun_ty(&[i.clone(), i.clone()], u.clone()),
    );
    let main_ty = fun_ty(slice::from_ref(&i), i.clone());
    let main_body = expr(
        ExprKind::Lambda {
            params: vec![param("seed", i.clone())],
            body: Box::new(app(
                app(
                    global("BoxedRet", "invoke_cb", poly_ty.clone()),
                    local("seed", i.clone()),
                    fun_ty(&[fun_ty(&[i.clone(), i.clone()], u)], i.clone()),
                ),
                curried_cb,
                i,
            )),
        },
        main_ty.clone(),
    );
    let module = make_module(
        "BoxedRet",
        vec![
            value_item("noop", i_to_u, noop_body),
            value_item("invoke_cb", poly_ty, invoke_body),
            value_item("run", main_ty, main_body),
        ],
        Vec::new(),
        vec![host_export("run")],
    );
    let prog = make_program(vec![module]);
    let em = emit_with_options(
        &prog,
        None,
        &[("BoxedRet".into(), "run".into())],
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true),
    )
    .expect("emit BoxedRet");
    run_emitted_with_c_driver(
        &em,
        "boxed-ret",
        "#include <stdint.h>\nextern int32_t run(int32_t);\nint main(void) { return run(11) == 42 ? 0 : 1; }\n",
    );
}

fn run_emitted_with_c_driver(em: &EmittedModule, tag: &str, driver_c: &str) {
    let tmp = env::temp_dir().join(format!("flick-{tag}-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");
    for (rel, body) in em.runtime_usage.selected_files() {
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
    fs::write(&ll, &em.llvm_ir).expect("write ll");
    fs::write(&drv, driver_c).expect("write drv");
    assert!(
        Command::new("opt")
            .args([
                "-passes=verify,default<O2>",
                ll.to_str().expect("ll"),
                "-o",
                bc.to_str().expect("bc")
            ])
            .status()
            .expect("opt")
            .success()
    );
    assert!(
        Command::new("llc")
            .args([
                "-O2",
                "-relocation-model=pic",
                "-filetype=obj",
                bc.to_str().expect("bc"),
                "-o",
                obj.to_str().expect("obj")
            ])
            .status()
            .expect("llc")
            .success()
    );
    let mut cc = Command::new("clang");
    cc.env("NIX_HARDENING_ENABLE", "").args([
        "-O2",
        "-std=c99",
        "-I",
        tmp.join("runtime/include").to_str().expect("inc"),
        drv.to_str().expect("drv"),
        obj.to_str().expect("obj"),
    ]);
    for (rel, _) in em.runtime_usage.selected_files() {
        if Path::new(rel).extension().is_some_and(|e| e == "c") {
            cc.arg(tmp.join(rel));
        }
    }
    cc.args(["-o", exe.to_str().expect("exe")]);
    assert!(cc.status().expect("clang").success());
    let out = Command::new(&exe).output().expect("run");
    assert!(out.status.success(), "{tag} run failed: {:?}", out.status);
    let _ = fs::remove_dir_all(&tmp);
}
