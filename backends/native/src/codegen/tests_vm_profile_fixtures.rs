//! Shared Flick IR and VM-profile fixture builders for `#2565` 4-condition tests.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;
use std::{fs, slice};

use flick_ir::vm_profile::{
    BranchCounts, FunctionProfile, FunctionProfileEntry, ProfileIdentity, TargetAssumptions,
    VmProfile, VmProfileHeader, compute_program_body_hashes,
};
use flick_ir::{
    Adapter, Arith, Arm, BinOp, Binding, Constructor, ConstructorDecl, ExprKind, Foreign,
    ForeignMode, Handled, Handler, HostExport, IrType, Item, ItemKind, Lit, Num, OpArm, OpClass,
    Pat, Program, Rep, Stage, TypeDecl, TypeRef,
};

use super::tests_fixtures::{
    app, bin, bool_ty, expr, fun_ty, global, int_lit, int_ty, local, make_module, make_program,
    param, s, str_ty, value_item,
};

fn unit_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Unit".into(),
        args: Vec::new(),
    })
}

fn adt_ty(name: &str) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Matrix".into(),
        name: name.into(),
        args: Vec::new(),
    })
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

fn make_ctor(name: &str, fields: Vec<TypeRef>) -> Constructor {
    Constructor {
        module: "Matrix".into(),
        ty: "Op".into(),
        name: name.into(),
        arity: fields.len(),
        rep: Rep::Tagged,
        dicts: 0,
        fields,
        type_args: Vec::new(),
    }
}

fn add_i(l: flick_ir::Expr, r: flick_ir::Expr) -> flick_ir::Expr {
    bin(BinOp::Arith(Arith::Add, Num::Int), l, r, int_ty())
}

fn mul_i(l: flick_ir::Expr, r: flick_ir::Expr) -> flick_ir::Expr {
    bin(BinOp::Arith(Arith::Mul, Num::Int), l, r, int_ty())
}

/// Builds a self-contained program exercising:
/// - `branch_work(x, flag)`: conditional branch + ADT `match`
/// - `cold_helper(x)`: unexecuted helper in training workload (placed `cold`)
/// - `effect_eval(x, abort_early)`: algebraic effect handler with abort/cancellation
/// - `poly_id`: polymorphic `forall a. a -> a` called at `Int` (hot) and `String` (cold)
#[expect(clippy::too_many_lines, reason = "builds rich 4-condition IR fixture")]
pub(super) fn build_matrix_program(edited_branch_body: bool, extra_adt_case: bool) -> Program {
    let op_ty = adt_ty("Op");
    let fast_ctor = make_ctor("Fast", vec![int_ty()]);
    let slow_ctor = make_ctor("Slow", vec![int_ty(), int_ty()]);
    let extra_ctor = make_ctor("Extra", vec![int_ty()]);
    let mut ctor_decls = vec![
        ctor_decl("Fast", vec![int_ty()]),
        ctor_decl("Slow", vec![int_ty(), int_ty()]),
    ];
    if extra_adt_case {
        ctor_decls.push(ctor_decl("Extra", vec![int_ty()]));
    }
    let op_decl = TypeDecl {
        name: "Op".into(),
        params: Vec::new(),
        error: false,
        constructors: ctor_decls,
        alias: None,
        foreign_forms: Vec::new(),
    };

    let tv_a = TypeRef::new(IrType::Var("a".into()));
    let poly_id_ty = fun_ty(slice::from_ref(&tv_a), tv_a.clone());
    let poly_id = Item {
        span: s(),
        kind: ItemKind::Value {
            name: "poly_id".into(),
            type_params: vec!["a".into()],
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: Some(poly_id_ty.clone()),
            body: expr(
                ExprKind::Lambda {
                    params: vec![param("x", tv_a.clone())],
                    body: Box::new(local("x", tv_a)),
                },
                poly_id_ty,
            ),
            inline: None,
            optimize: None,
        },
    };

    let cold_ty = fun_ty(&[int_ty()], int_ty());
    let cold_helper = value_item(
        "cold_helper",
        cold_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("x", int_ty())],
                body: Box::new(add_i(mul_i(local("x", int_ty()), int_lit(7)), int_lit(3))),
            },
            cold_ty,
        ),
    );

    let classify_ty = fun_ty(slice::from_ref(&op_ty), int_ty());
    let mut arms = vec![
        Arm {
            pat: Pat::Con(fast_ctor.clone(), vec![Pat::Bind("n".into())]),
            guard: None,
            body: add_i(local("n", int_ty()), int_lit(10)),
            binder_types: vec![("n".into(), int_ty())],
        },
        Arm {
            pat: Pat::Con(
                slow_ctor.clone(),
                vec![Pat::Bind("a".into()), Pat::Bind("b".into())],
            ),
            guard: None,
            body: add_i(
                mul_i(local("a", int_ty()), int_lit(3)),
                local("b", int_ty()),
            ),
            binder_types: vec![("a".into(), int_ty()), ("b".into(), int_ty())],
        },
    ];
    if extra_adt_case {
        arms.push(Arm {
            pat: Pat::Con(extra_ctor, vec![Pat::Bind("z".into())]),
            guard: None,
            body: local("z", int_ty()),
            binder_types: vec![("z".into(), int_ty())],
        });
    }
    let classify = value_item(
        "classify",
        classify_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("op", op_ty.clone())],
                body: Box::new(expr(
                    ExprKind::Match(Box::new(local("op", op_ty.clone())), arms),
                    int_ty(),
                )),
            },
            classify_ty.clone(),
        ),
    );

    let delta = if edited_branch_body { 2 } else { 1 };
    let bw_ty = fun_ty(&[int_ty(), int_ty()], int_ty());
    let cond = bin(BinOp::Lt, local("flag", int_ty()), int_lit(1), bool_ty());
    let fast_val = app(
        expr(ExprKind::Con(fast_ctor), fun_ty(&[int_ty()], op_ty.clone())),
        add_i(local("x", int_ty()), int_lit(delta)),
        op_ty.clone(),
    );
    let slow_val = app(
        app(
            expr(
                ExprKind::Con(slow_ctor),
                fun_ty(&[int_ty(), int_ty()], op_ty.clone()),
            ),
            local("x", int_ty()),
            fun_ty(&[int_ty()], op_ty.clone()),
        ),
        int_lit(5),
        op_ty.clone(),
    );
    let chosen_op = expr(
        ExprKind::If(Box::new(cond), Box::new(fast_val), Box::new(slow_val)),
        op_ty,
    );
    let branch_work = value_item(
        "branch_work",
        bw_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("x", int_ty()), param("flag", int_ty())],
                body: Box::new(app(
                    global("Matrix", "classify", classify_ty),
                    chosen_op,
                    int_ty(),
                )),
            },
            bw_ty.clone(),
        ),
    );

    let eff_ty = fun_ty(&[int_ty(), int_ty()], int_ty());
    let stop_perform = app(
        expr(
            ExprKind::Perform {
                effect: "Stop".into(),
                op: "cancel".into(),
                stages: vec![Stage::Pure],
            },
            fun_ty(&[int_ty()], int_ty()),
        ),
        local("x", int_ty()),
        int_ty(),
    );
    let eff_body = expr(
        ExprKind::If(
            Box::new(bin(
                BinOp::Eq,
                local("abort_early", int_ty()),
                int_lit(1),
                bool_ty(),
            )),
            Box::new(stop_perform),
            Box::new(app(
                app(
                    global("Matrix", "branch_work", bw_ty),
                    local("x", int_ty()),
                    fun_ty(&[int_ty()], int_ty()),
                ),
                local("abort_early", int_ty()),
                int_ty(),
            )),
        ),
        int_ty(),
    );
    let cancel_arm_ty = fun_ty(&[int_ty()], int_ty());
    let handled = expr(
        ExprKind::Handle(Box::new(Handler {
            body: eff_body,
            ret: None,
            effects: vec![Handled {
                record: false,
                effect: "Stop".into(),
                operations: vec![OpArm {
                    name: "cancel".into(),
                    class: OpClass::Abort,
                    dicts: 0,
                    arity: 1,
                    covers: true,
                    function: expr(
                        ExprKind::Lambda {
                            params: vec![param("code", int_ty())],
                            body: Box::new(add_i(local("code", int_ty()), int_lit(900))),
                        },
                        cancel_arm_ty,
                    ),
                }],
            }],
            errors: Vec::new(),
        })),
        int_ty(),
    );
    let effect_eval = value_item(
        "effect_eval",
        eff_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("x", int_ty()), param("abort_early", int_ty())],
                body: Box::new(handled),
            },
            eff_ty,
        ),
    );

    let mix_ty = fun_ty(&[int_ty()], int_ty());
    let cold_poly_call = app(
        expr(
            ExprKind::Global {
                module: "Matrix".into(),
                name: "poly_id".into(),
                type_args: vec![str_ty()],
            },
            fun_ty(&[str_ty()], str_ty()),
        ),
        expr(ExprKind::Lit(Lit::String("ok".into())), str_ty()),
        str_ty(),
    );
    let hot_poly_call = app(
        expr(
            ExprKind::Global {
                module: "Matrix".into(),
                name: "poly_id".into(),
                type_args: vec![int_ty()],
            },
            fun_ty(&[int_ty()], int_ty()),
        ),
        local("x", int_ty()),
        int_ty(),
    );
    let str_len_call = app(
        global("String", "length", fun_ty(&[str_ty()], int_ty())),
        cold_poly_call,
        int_ty(),
    );
    let budget_mix = value_item(
        "budget_mix",
        mix_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("x", int_ty())],
                body: Box::new(add_i(str_len_call, hot_poly_call)),
            },
            mix_ty,
        ),
    );

    let hot_caller_ty = fun_ty(&[int_ty()], int_ty());
    let hot_poly_caller = value_item(
        "hot_poly_caller",
        hot_caller_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("x", int_ty())],
                body: Box::new(app(
                    expr(
                        ExprKind::Global {
                            module: "Matrix".into(),
                            name: "poly_id".into(),
                            type_args: vec![int_ty()],
                        },
                        fun_ty(&[int_ty()], int_ty()),
                    ),
                    local("x", int_ty()),
                    int_ty(),
                )),
            },
            hot_caller_ty,
        ),
    );

    let cold_caller_ty = fun_ty(&[unit_ty()], int_ty());
    let cold_poly_caller = value_item(
        "cold_poly_caller",
        cold_caller_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("_u", unit_ty())],
                body: Box::new(app(
                    global("String", "length", fun_ty(&[str_ty()], int_ty())),
                    app(
                        expr(
                            ExprKind::Global {
                                module: "Matrix".into(),
                                name: "poly_id".into(),
                                type_args: vec![str_ty()],
                            },
                            fun_ty(&[str_ty()], str_ty()),
                        ),
                        expr(ExprKind::Lit(Lit::String("cold".into())), str_ty()),
                        str_ty(),
                    ),
                    int_ty(),
                )),
            },
            cold_caller_ty,
        ),
    );

    let host_exports: Vec<HostExport> = [
        "branch_work",
        "cold_helper",
        "effect_eval",
        "budget_mix",
        "hot_poly_caller",
        "cold_poly_caller",
    ]
    .into_iter()
    .map(|name| HostExport {
        name: name.into(),
        export_name: name.into(),
        span: s(),
    })
    .collect();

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
                ty: Some(fun_ty(&[str_ty()], int_ty())),
            }),
            span: s(),
        }],
        Vec::new(),
        Vec::new(),
    );

    make_program(vec![
        make_module(
            "Matrix",
            vec![
                poly_id,
                cold_helper,
                classify,
                branch_work,
                effect_eval,
                budget_mix,
                hot_poly_caller,
                cold_poly_caller,
            ],
            vec![op_decl],
            host_exports,
        ),
        string_mod,
    ])
}

pub(super) fn build_profile_for_program(
    program: &Program,
    branch_taken: u64,
    branch_not_taken: u64,
) -> VmProfile {
    let hashes = compute_program_body_hashes(program);
    let header = VmProfileHeader::new(
        "0.5.0",
        TargetAssumptions {
            pointer_bits: 64,
            vm_tier: "engine".into(),
            release_ir: true,
        },
        "matrix-train",
        "Matrix",
        "branch_work",
    );
    let mut profile = VmProfile::new(header);

    let mut bw_counts = FunctionProfile {
        call_count: 10_000,
        alloc_count: 10_000,
        ..FunctionProfile::default()
    };
    bw_counts.branch_counts.insert(
        0,
        BranchCounts {
            taken: branch_taken,
            not_taken: branch_not_taken,
        },
    );
    profile.entries.push(FunctionProfileEntry {
        identity: ProfileIdentity {
            module: "Matrix".into(),
            name: "branch_work".into(),
            ordinal: 0,
            body_hash: hashes[&("Matrix".into(), "branch_work".into())].clone(),
        },
        counts: bw_counts,
    });

    let mut cls_counts = FunctionProfile {
        call_count: 10_000,
        ..FunctionProfile::default()
    };
    let mut adt = BTreeMap::new();
    adt.insert(0, branch_taken);
    adt.insert(1, branch_not_taken);
    cls_counts.adt_case_counts.insert(0, adt);
    profile.entries.push(FunctionProfileEntry {
        identity: ProfileIdentity {
            module: "Matrix".into(),
            name: "classify".into(),
            ordinal: 0,
            body_hash: hashes[&("Matrix".into(), "classify".into())].clone(),
        },
        counts: cls_counts,
    });

    profile.entries.push(FunctionProfileEntry {
        identity: ProfileIdentity {
            module: "Matrix".into(),
            name: "hot_poly_caller".into(),
            ordinal: 0,
            body_hash: hashes[&("Matrix".into(), "hot_poly_caller".into())].clone(),
        },
        counts: FunctionProfile {
            call_count: 50_000,
            ..FunctionProfile::default()
        },
    });
    profile.entries.push(FunctionProfileEntry {
        identity: ProfileIdentity {
            module: "Matrix".into(),
            name: "poly_id".into(),
            ordinal: 0,
            body_hash: hashes[&("Matrix".into(), "poly_id".into())].clone(),
        },
        counts: FunctionProfile {
            call_count: 50_001,
            ..FunctionProfile::default()
        },
    });
    profile.entries.push(FunctionProfileEntry {
        identity: ProfileIdentity {
            module: "Matrix".into(),
            name: "cold_poly_caller".into(),
            ordinal: 0,
            body_hash: hashes[&("Matrix".into(), "cold_poly_caller".into())].clone(),
        },
        counts: FunctionProfile {
            call_count: 1,
            ..FunctionProfile::default()
        },
    });
    profile.canonicalize();
    profile
}

pub(super) fn compile_and_run_native_harness(
    tmp: &Path,
    tag: &str,
    emitted: &super::EmittedModule,
    c_driver: &str,
) -> Option<String> {
    if Command::new("opt").arg("--version").output().is_err()
        || Command::new("llc").arg("--version").output().is_err()
        || Command::new("clang").arg("--version").output().is_err()
    {
        return None;
    }
    let dir = tmp.join(tag);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("mkdir");
    let ll = dir.join("mod.ll");
    let bc = dir.join("mod.bc");
    let obj = dir.join("mod.o");
    let drv = dir.join("driver.c");
    let exe = dir.join("app");
    fs::write(&ll, &emitted.llvm_ir).expect("write ll");
    fs::write(&drv, c_driver).expect("write driver");

    let opt_out = Command::new("opt")
        .args([
            "-passes=verify,default<O2>",
            ll.to_str().expect("utf8"),
            "-o",
            bc.to_str().expect("utf8"),
        ])
        .output()
        .expect("opt");
    assert!(
        opt_out.status.success(),
        "opt failed for {tag}:\n{}\n--- IR ---\n{}",
        String::from_utf8_lossy(&opt_out.stderr),
        emitted.llvm_ir
    );

    let llc_out = Command::new("llc")
        .args([
            "-relocation-model=pic",
            "-O2",
            "-filetype=obj",
            bc.to_str().expect("utf8"),
            "-o",
            obj.to_str().expect("utf8"),
        ])
        .output()
        .expect("llc");
    assert!(
        llc_out.status.success(),
        "llc failed for {tag}: {}",
        String::from_utf8_lossy(&llc_out.stderr)
    );

    let mut clang_args: Vec<String> = vec!["-O2".into(), "-std=c99".into()];
    for (rel_path, contents) in emitted.runtime_usage.selected_files() {
        let dst = dir.join(rel_path);
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent).expect("rt dir");
        }
        fs::write(&dst, contents).expect("write rt");
        if Path::new(rel_path)
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("c"))
        {
            clang_args.push(dst.to_string_lossy().into_owned());
        }
    }
    clang_args.extend([
        format!("-I{}", dir.join("runtime/include").display()),
        obj.to_string_lossy().into_owned(),
        drv.to_string_lossy().into_owned(),
        "-o".into(),
        exe.to_string_lossy().into_owned(),
    ]);
    let clang_out = Command::new("clang")
        .args(&clang_args)
        .output()
        .expect("clang");
    assert!(
        clang_out.status.success(),
        "clang failed for {tag}: {}",
        String::from_utf8_lossy(&clang_out.stderr)
    );

    let run = Command::new(&exe).output().expect("run native");
    assert!(
        run.status.success(),
        "exe failed for {tag}: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    Some(String::from_utf8_lossy(&run.stdout).trim().to_owned())
}
