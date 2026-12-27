//! Debug-vs-release parity, `exports.json` report verification, and LLVM
//! native before/after measurement probe for `#2561`.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;
use std::{env, fs, process, slice};

use flick_backend::{
    Backend, BackendId, BackendPin, BuildRequest, DeclaredInputs, Environment,
    HostExport as BackendHostExport, Mode, OptionValue, Profile, Span as BackendSpan, Symbol,
    TargetRequest,
};
use flick_ir::{
    Arith, BinOp, Expr, ExprKind, HostExport, IrType, Lit, Num, Pat, Stmt, TypeRef,
    VERSION as IR_VERSION,
};

use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_fixtures::{
    app, bin, bool_ty, expr, fun_ty, global, int_lit, int_ty, local, make_module, make_program,
    param, s, str_ty, value_item,
};
use super::tests_fusion_fixtures::{build_fusion_program, bytes_module};
use super::{EmitOptions, emit_with_options};
use crate::component::Native;

const BENCH_DRIVER_C: &str = "\
#define _POSIX_C_SOURCE 200809L\n\
#include <stdint.h>\n\
#include <stdio.h>\n\
#include <time.h>\n\
#include <sys/resource.h>\n\
#include \"flick_native.h\"\n\
extern int32_t bytes_sum(int32_t);\n\
extern int32_t bytes_sum_loop(int32_t);\n\
extern int32_t seq_pipeline(int32_t);\n\
extern int32_t owned_pipeline(int32_t);\n\
static double now_ns(void){struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (double)ts.tv_sec*1e9+(double)ts.tv_nsec;}\n\
int main(void){\n\
  int32_t reps = 500000;\n\
  flick_alloc_stats_reset(); double t0=now_ns(); int32_t bf=bytes_sum(reps); double dt_bf=now_ns()-t0; flick_alloc_stats_t sf=flick_alloc_stats();\n\
  flick_alloc_stats_reset(); t0=now_ns(); int32_t bc=bytes_sum_loop(reps); double dt_bc=now_ns()-t0; flick_alloc_stats_t sc=flick_alloc_stats();\n\
  flick_alloc_stats_reset(); t0=now_ns(); int32_t sq=0; for(int i=0;i<reps;i++) sq+=seq_pipeline(10000); double dt_sq=now_ns()-t0; flick_alloc_stats_t ssq=flick_alloc_stats();\n\
  flick_alloc_stats_reset(); t0=now_ns(); int32_t oa=0; for(int i=0;i<10000;i++) oa+=owned_pipeline(256); double dt_oa=now_ns()-t0; flick_alloc_stats_t soa=flick_alloc_stats();\n\
  struct rusage ru; getrusage(RUSAGE_SELF, &ru);\n\
  printf(\"bytes_fused=%d %.2fns/el allocs=%llu live=%llu\\n\", bf, dt_bf/(reps*4.0), (unsigned long long)sf.allocations, (unsigned long long)sf.live_allocations);\n\
  printf(\"bytes_ctrl=%d %.2fns/el allocs=%llu live=%llu\\n\", bc, dt_bc/(reps*4.0), (unsigned long long)sc.allocations, (unsigned long long)sc.live_allocations);\n\
  printf(\"seq_fused=%d %.2fns/call allocs=%llu live=%llu\\n\", sq, dt_sq/reps, (unsigned long long)ssq.allocations, (unsigned long long)ssq.live_allocations);\n\
  printf(\"owned_fused=%d %.2fns/call allocs=%llu live=%llu\\n\", oa, dt_oa/10000.0, (unsigned long long)soa.allocations, (unsigned long long)soa.live_allocations);\n\
  printf(\"peak_rss_kb=%ld\\n\", ru.ru_maxrss);\n\
  return (bf == bc) ? 0 : 1;\n\
}\n";

fn make_build_request(cbor: Vec<u8>, identity: BackendId, profile: Profile) -> BuildRequest {
    BuildRequest {
        backend: BackendPin {
            identity,
            sha256: "0".repeat(64),
        },
        program: cbor,
        module_root: None,
        sources: Vec::new(),
        modules: Vec::new(),
        entries: Vec::new(),
        exports: [
            "bytes_sum",
            "seq_pipeline",
            "owned_pipeline",
            "list_early_exit",
        ]
        .into_iter()
        .map(|n| BackendHostExport {
            name: n.into(),
            symbol: Symbol {
                module: "FusionApp".into(),
                name: n.into(),
            },
            span: BackendSpan {
                file: 0,
                start: 0,
                end: 0,
            },
        })
        .collect(),
        target: TargetRequest {
            backend_api: flick_backend::VERSION.into(),
            ir_version: IR_VERSION.into(),
            language_version: "0.5.0".into(),
            runtime_abis: Vec::new(),
            environment: Environment {
                backend: "native".into(),
                platform: "linux-x86_64".into(),
            },
            tags: vec!["native".into()],
            host_package: None,
            profile,
            mode: Mode::WholeProgram,
            required_capabilities: Vec::new(),
            options: vec![OptionValue {
                key: "ir-only".into(),
                value: "true".into(),
            }],
        },
        inputs: Vec::new(),
        projections: Vec::new(),
        package_targets: Vec::new(),
        root_handlers: Vec::new(),
        foreign: Vec::new(),
        inline_foreign: Vec::new(),
        headers: None,
        test_roots: Vec::new(),
        toolchains: Vec::new(),
        runtime_dependencies: Vec::new(),
        declared_dependencies: None,
    }
}

#[test]
fn debug_profile_skips_fusion_and_release_profile_emits_pipeline_fusion_metadata() {
    let prog = build_fusion_program();
    let cbor = prog.to_cbor();
    let desc = Native.describe();
    let mut inputs = DeclaredInputs::new(&[], |_| None).expect("empty inputs");
    let rel = Native
        .generate(
            &make_build_request(cbor, desc.identity, Profile::Release),
            &mut inputs,
        )
        .expect("release ir-only generate");
    let rel_exports = rel
        .artifacts
        .iter()
        .find(|a| a.id == "exports")
        .expect("exports.json");
    let rel_json: serde_json::Value = serde_json::from_slice(&rel_exports.bytes).expect("json");
    assert_eq!(rel_json["pipeline_fusion"]["fused_count"], 4, "{rel_json}");
    assert!(
        rel_json["pipeline_fusion"]["by_skip_reason"]["iterator_cleanup_protocol"]
            .as_u64()
            .unwrap_or(0)
            >= 1
    );

    let dbg_emitted = emit_with_options(
        &prog,
        None,
        &[("FusionApp".into(), "bytes_sum".into())],
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(true, true).with_fuse_pipelines(false),
    );
    assert!(dbg_emitted.is_err());

    let dbg_ctrl = build_bytes_control_program();
    let dbg_out = emit_with_options(
        &dbg_ctrl,
        None,
        &[("Bench".into(), "bytes_sum_loop".into())],
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_fuse_pipelines(false),
    )
    .expect("debug unfused bytes control emits");
    assert_eq!(dbg_out.fusion_report.fused_count, 0);
}

fn compile_ll_to_obj(tmp: &Path, name: &str, ir: &str) -> (PathBuf, u64, f64) {
    let ll = tmp.join(format!("{name}.ll"));
    let bc = tmp.join(format!("{name}.bc"));
    let obj = tmp.join(format!("{name}.o"));
    fs::write(&ll, ir).expect("write ll");
    let t0 = Instant::now();
    assert!(
        Command::new("opt")
            .args([
                "-passes=verify,default<O2>",
                ll.to_str().expect("ll path"),
                "-o",
                bc.to_str().expect("bc path"),
            ])
            .status()
            .expect("opt status")
            .success()
    );
    assert!(
        Command::new("llc")
            .args([
                "-mtriple=x86_64-unknown-linux-gnu",
                "-relocation-model=pic",
                "-filetype=obj",
                "-O2",
                bc.to_str().expect("bc path"),
                "-o",
                obj.to_str().expect("obj path"),
            ])
            .status()
            .expect("llc status")
            .success()
    );
    let ms = t0.elapsed().as_secs_f64() * 1e3;
    let sz = fs::metadata(&obj).expect("obj metadata").len();
    (obj, sz, ms)
}

#[test]
#[ignore = "LLVM native benchmark probe; run with cargo test -p flick-backend-native measure_llvm_pipeline_fusion -- --ignored --nocapture"]
fn measure_llvm_pipeline_fusion() {
    let prog = build_fusion_program();
    let roots = vec![
        ("FusionApp".into(), "bytes_sum".into()),
        ("FusionApp".into(), "seq_pipeline".into()),
        ("FusionApp".into(), "owned_pipeline".into()),
        ("FusionApp".into(), "list_early_exit".into()),
    ];
    let t_emit = Instant::now();
    let emitted = emit_with_options(
        &prog,
        None,
        &roots,
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_fuse_pipelines(true),
    )
    .expect("emit");
    let emit_ms = t_emit.elapsed().as_secs_f64() * 1e3;

    let ctrl_prog = build_bytes_control_program();
    let t_ctrl = Instant::now();
    let ctrl_emitted = emit_with_options(
        &ctrl_prog,
        None,
        &[("Bench".into(), "bytes_sum_loop".into())],
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        EmitOptions::new(false, true).with_fuse_pipelines(false),
    )
    .expect("emit ctrl");
    let ctrl_emit_ms = t_ctrl.elapsed().as_secs_f64() * 1e3;

    let tmp = env::temp_dir().join(format!("flick-native-bench-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");
    for (rel, body) in emitted.runtime_usage.selected_files() {
        let p = tmp.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).expect("mkdir rt");
        }
        fs::write(p, body).expect("write rt");
    }
    let (fused_obj, fused_obj_bytes, fused_llvm_ms) =
        compile_ll_to_obj(&tmp, "fused", &emitted.llvm_ir);
    let (ctrl_obj, ctrl_obj_bytes, ctrl_llvm_ms) =
        compile_ll_to_obj(&tmp, "ctrl", &ctrl_emitted.llvm_ir);
    let driver = tmp.join("bench.c");
    let exe = tmp.join("bench.bin");
    fs::write(&driver, BENCH_DRIVER_C).expect("driver");
    let mut clang = Command::new("clang");
    clang.env("NIX_HARDENING_ENABLE", "").args([
        "-std=c99",
        "-O2",
        &format!("-I{}", tmp.join("runtime/include").display()),
        fused_obj.to_str().expect("fused obj"),
        ctrl_obj.to_str().expect("ctrl obj"),
    ]);
    for (rel, _) in emitted.runtime_usage.selected_files() {
        if Path::new(rel)
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("c"))
        {
            clang.arg(tmp.join(rel));
        }
    }
    clang.args([
        driver.to_str().expect("driver path"),
        "-o",
        exe.to_str().expect("exe path"),
    ]);
    assert!(clang.status().expect("clang status").success());
    let exe_bytes = fs::metadata(&exe).expect("exe metadata").len();
    let out = Command::new(&exe).output().expect("run bench");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    println!(
        "LLVM fused: emit={emit_ms:.2}ms llvm={fused_llvm_ms:.2}ms ir={}B obj={fused_obj_bytes}B exe={exe_bytes}B",
        emitted.llvm_ir.len()
    );
    println!(
        "LLVM ctrl:  emit={ctrl_emit_ms:.2}ms llvm={ctrl_llvm_ms:.2}ms ir={}B obj={ctrl_obj_bytes}B",
        ctrl_emitted.llvm_ir.len()
    );
    println!("{}", String::from_utf8_lossy(&out.stdout));
    let _ = fs::remove_dir_all(&tmp);
}

fn bytes_control_inner_body(
    i: &TypeRef,
    u: &TypeRef,
    bt: &TypeRef,
    b2i: &TypeRef,
    get_byte_ty: TypeRef,
) -> Expr {
    expr(
        ExprKind::Block(
            vec![
                Stmt::Let {
                    pat: Pat::Bind("x".into()),
                    value: bin(
                        BinOp::Arith(Arith::Mul, Num::Int),
                        app(
                            app(
                                global("Bytes", "get_proven", get_byte_ty),
                                expr(ExprKind::Var("k".into()), i.clone()),
                                b2i.clone(),
                            ),
                            local("bs", bt.clone()),
                            i.clone(),
                        ),
                        int_lit(2),
                        i.clone(),
                    ),
                    binder_types: vec![("x".into(), i.clone())],
                },
                Stmt::Assign(
                    "acc".into(),
                    bin(
                        BinOp::Arith(Arith::Add, Num::Int),
                        expr(ExprKind::Var("acc".into()), i.clone()),
                        local("x", i.clone()),
                        i.clone(),
                    ),
                ),
                Stmt::Assign(
                    "k".into(),
                    bin(
                        BinOp::Arith(Arith::Add, Num::Int),
                        expr(ExprKind::Var("k".into()), i.clone()),
                        int_lit(1),
                        i.clone(),
                    ),
                ),
            ],
            Box::new(expr(ExprKind::Lit(Lit::Unit), u.clone())),
        ),
        u.clone(),
    )
}

fn bytes_control_outer_body(
    i: &TypeRef,
    b: &TypeRef,
    u: &TypeRef,
    bt: &TypeRef,
    b2i: &TypeRef,
    get_byte_ty: TypeRef,
) -> Expr {
    let inner_body = bytes_control_inner_body(i, u, bt, b2i, get_byte_ty);
    expr(
        ExprKind::Block(
            vec![
                Stmt::Var {
                    name: "k".into(),
                    ty: Some(i.clone()),
                    value: int_lit(0),
                },
                Stmt::Expr(expr(
                    ExprKind::Loop {
                        condition: Box::new(bin(
                            BinOp::Lt,
                            expr(ExprKind::Var("k".into()), i.clone()),
                            local("len", i.clone()),
                            b.clone(),
                        )),
                        body: Box::new(inner_body),
                    },
                    u.clone(),
                )),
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
    )
}

fn build_bytes_control_program() -> flick_ir::Program {
    let i = int_ty();
    let b = bool_ty();
    let named = |m: &str, n: &str, args: Vec<TypeRef>| {
        TypeRef::new(IrType::Named {
            module: m.into(),
            name: n.into(),
            args,
        })
    };
    let u = named("Prelude", "Unit", Vec::new());
    let st = str_ty();
    let bt = named("Bytes", "Bytes", Vec::new());
    let li = named("Prelude", "List", vec![i.clone()]);
    let unary_int = fun_ty(slice::from_ref(&i), i.clone());
    let s2b = fun_ty(slice::from_ref(&st), bt.clone());
    let b2i = fun_ty(slice::from_ref(&bt), i.clone());
    let get_byte_ty = fun_ty(&[i.clone(), bt.clone()], i.clone());
    let bytes_mod = bytes_module(&bt, &li);
    let outer_body = bytes_control_outer_body(&i, &b, &u, &bt, &b2i, get_byte_ty);
    let body = expr(
        ExprKind::Block(
            vec![
                Stmt::Let {
                    pat: Pat::Bind("bs".into()),
                    value: app(
                        global("Bytes", "encode_utf8", s2b),
                        expr(ExprKind::Lit(Lit::String("abcd".into())), st),
                        bt.clone(),
                    ),
                    binder_types: vec![("bs".into(), bt.clone())],
                },
                Stmt::Let {
                    pat: Pat::Bind("len".into()),
                    value: app(global("Bytes", "length", b2i), local("bs", bt), i.clone()),
                    binder_types: vec![("len".into(), i.clone())],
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
                            b,
                        )),
                        body: Box::new(outer_body),
                    },
                    u,
                )),
            ],
            Box::new(expr(ExprKind::Var("acc".into()), i.clone())),
        ),
        i.clone(),
    );
    let m = make_module(
        "Bench",
        vec![value_item(
            "bytes_sum_loop",
            unary_int.clone(),
            expr(
                ExprKind::Lambda {
                    params: vec![param("reps", i)],
                    body: Box::new(body),
                },
                unary_int,
            ),
        )],
        Vec::new(),
        vec![HostExport {
            name: "bytes_sum_loop".into(),
            export_name: "bytes_sum_loop".into(),
            span: s(),
        }],
    );
    make_program(vec![bytes_mod, m])
}
