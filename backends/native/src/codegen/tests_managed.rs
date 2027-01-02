//! Managed ADT, capturing closure, UTF-16 string, and R3 component determinism tests.

use std::process::Command;
use std::{env, fs, process, slice};

use flick_backend::{
    Backend, BackendPin, BuildRequest, DeclaredInputs, Environment,
    HostExport as BackendHostExport, Mode, OptionValue, Profile, Span as BackendSpan, Symbol,
    TargetRequest, Toolchain,
};
use flick_ir::{
    Adapter, Arith, Arm, BinOp, Binding, Constructor, ConstructorDecl, ExprKind, Foreign,
    ForeignMode, HostExport, IrType, Item, ItemKind, Lit, Num, Pat, Rep, Stmt, TypeDecl, TypeRef,
    VERSION as IR_VERSION,
};

use super::emit;
use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_fixtures::{
    app, bin, build_scalar_suite_program, expr, fun_ty, int_lit, int_ty, local, make_module,
    make_program, param, s, str_ty, value_item,
};
use crate::Native;

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "builds and compiles end-to-end managed ADT/closure/UTF-16 fixture"
)]
fn managed_adt_closure_and_utf16_strings_execute_end_to_end() {
    let i = int_ty();
    let s_ty = str_ty();
    let pair_ty = TypeRef::new(IrType::Named {
        module: "Managed".into(),
        name: "Pair".into(),
        args: Vec::new(),
    });
    let pair_decl = TypeDecl {
        name: "Pair".into(),
        params: Vec::new(),
        error: false,
        constructors: vec![ConstructorDecl {
            name: "MkPair".into(),
            rep: Rep::Tagged,
            type_params: Vec::new(),
            existentials: Vec::new(),
            constraints: Vec::new(),
            fields: vec![i.clone(), s_ty.clone()],
            record: None,
            record_written_order: None,
            result_args: None,
        }],
        alias: None,
        foreign_forms: Vec::new(),
    };
    let mk_ctor = Constructor {
        module: "Managed".into(),
        ty: "Pair".into(),
        name: "MkPair".into(),
        arity: 2,
        rep: Rep::Tagged,
        dicts: 0,
        fields: vec![i.clone(), s_ty.clone()],
        type_args: Vec::new(),
    };
    let cl_ty = fun_ty(slice::from_ref(&i), i.clone());
    let lambda = expr(
        ExprKind::Lambda {
            params: vec![param("x", i.clone())],
            body: Box::new(bin(
                BinOp::Arith(Arith::Add, Num::Int),
                local("x", i.clone()),
                local("k", i.clone()),
                i.clone(),
            )),
        },
        cl_ty.clone(),
    );
    let call_f = app(local("f", cl_ty.clone()), int_lit(10), i.clone());
    let cat_s = bin(
        BinOp::Concat,
        expr(
            ExprKind::Lit(Lit::String("A\u{1F600}".into())),
            s_ty.clone(),
        ),
        expr(ExprKind::Lit(Lit::String("!".into())), s_ty.clone()),
        s_ty.clone(),
    );
    let mk_pair = app(
        app(
            expr(
                ExprKind::Con(mk_ctor.clone()),
                fun_ty(&[i.clone(), s_ty.clone()], pair_ty.clone()),
            ),
            call_f,
            fun_ty(slice::from_ref(&s_ty), pair_ty.clone()),
        ),
        cat_s,
        pair_ty.clone(),
    );
    let str_len_call = app(
        expr(
            ExprKind::Global {
                module: "String".into(),
                name: "length".into(),
                type_args: Vec::new(),
            },
            fun_ty(slice::from_ref(&s_ty), i.clone()),
        ),
        local("txt", s_ty.clone()),
        i.clone(),
    );
    let match_pair = expr(
        ExprKind::Match(
            Box::new(local("p", pair_ty.clone())),
            vec![Arm {
                pat: Pat::Con(
                    mk_ctor,
                    vec![Pat::Bind("n".into()), Pat::Bind("txt".into())],
                ),
                binder_types: vec![("n".into(), i.clone()), ("txt".into(), s_ty.clone())],
                guard: None,
                body: bin(
                    BinOp::Arith(Arith::Add, Num::Int),
                    local("n", i.clone()),
                    str_len_call,
                    i.clone(),
                ),
            }],
        ),
        i.clone(),
    );
    let fn_ty_k = fun_ty(slice::from_ref(&i), i.clone());
    let check_managed = value_item(
        "check_managed",
        fn_ty_k.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("k", i.clone())],
                body: Box::new(expr(
                    ExprKind::Block(
                        vec![
                            Stmt::let_typed(
                                Pat::Bind("f".into()),
                                vec![("f".into(), cl_ty)],
                                lambda,
                            ),
                            Stmt::let_typed(
                                Pat::Bind("p".into()),
                                vec![("p".into(), pair_ty)],
                                mk_pair,
                            ),
                        ],
                        Box::new(match_pair),
                    ),
                    i.clone(),
                )),
            },
            fn_ty_k,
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
    let program = make_program(vec![
        string_mod,
        make_module(
            "Managed",
            vec![check_managed],
            vec![pair_decl],
            vec![HostExport {
                name: "check_managed".into(),
                export_name: "check_managed".into(),
                span: s(),
            }],
        ),
    ]);

    let emitted = emit(
        &program,
        &[("Managed".into(), "check_managed".into())],
        TargetProfile::linux_x86_64(),
        &SourceIndex::default(),
        false,
    )
    .expect("managed emit");
    assert!(emitted.runtime_usage.has_rc() && emitted.runtime_usage.has_utf16());
    assert!(!emitted.runtime_usage.has_posix());

    if Command::new("opt").arg("--version").output().is_err() {
        return;
    }

    let tmp = env::temp_dir().join(format!("flick-native-managed-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("runtime/include")).expect("mkdir include");
    fs::create_dir_all(tmp.join("runtime/src")).expect("mkdir src");
    for (rel, text) in emitted.runtime_usage.selected_files() {
        fs::write(tmp.join(rel), text).expect("write runtime");
    }
    let ll = tmp.join("managed.ll");
    let bc = tmp.join("managed.bc");
    let obj = tmp.join("managed.o");
    let driver = tmp.join("driver.c");
    let exe = tmp.join("managed.bin");
    fs::write(&ll, &emitted.llvm_ir).expect("write ll");
    fs::write(
        &driver,
        "#include <stdio.h>\n\
         #include <stdint.h>\n\
         #include \"flick_native.h\"\n\
         extern int32_t check_managed(int32_t);\n\
         int main(void) {\n\
           flick_alloc_stats_reset();\n\
           int32_t r = check_managed(30);\n\
           flick_alloc_stats_t st = flick_alloc_stats();\n\
           if (r != 44) { fprintf(stderr, \"expected 44, got %d\\n\", r); return 1; }\n\
           if (st.allocations != 1) { fprintf(stderr, \"expected 1 dynamic concat alloc, got %llu\\n\", (unsigned long long)st.allocations); return 2; }\n\
           if (st.live_allocations != 0) { fprintf(stderr, \"leaked %llu allocs\\n\", (unsigned long long)st.live_allocations); return 3; }\n\
           return 0;\n\
         }\n",
    )
    .expect("write driver");

    assert!(
        Command::new("opt")
            .args([
                "-passes=verify,default<O2>",
                ll.to_str().expect("path"),
                "-o",
                bc.to_str().expect("path"),
            ])
            .status()
            .expect("opt")
            .success()
    );
    assert!(
        Command::new("llc")
            .args([
                "-mtriple=x86_64-unknown-linux-gnu",
                "-relocation-model=pic",
                "-filetype=obj",
                "-O2",
                bc.to_str().expect("path"),
                "-o",
                obj.to_str().expect("path"),
            ])
            .status()
            .expect("llc")
            .success()
    );
    assert!(
        Command::new("clang")
            .env("NIX_HARDENING_ENABLE", "")
            .args([
                "-std=c99",
                "-O2",
                &format!("-I{}", tmp.join("runtime/include").display()),
                obj.to_str().expect("path"),
                tmp.join("runtime/src/rc.c").to_str().expect("path"),
                tmp.join("runtime/src/string_utf16.c")
                    .to_str()
                    .expect("path"),
                driver.to_str().expect("path"),
                "-o",
                exe.to_str().expect("path"),
            ])
            .status()
            .expect("clang")
            .success()
    );
    assert!(Command::new(&exe).status().expect("run managed").success());
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn component_describe_and_ir_only_generate_are_deterministic() {
    let desc = Native.describe();
    assert_eq!(desc.identity.id, "flick/native");
    assert!(desc.host_tools.iter().any(|t| t == "opt"));
    assert!(desc.host_tools.iter().any(|t| t == "wasm-ld"));
    assert!(desc.projections.iter().any(|p| p.name == "flick.memory-ir"));

    let program = build_scalar_suite_program();
    let program_bytes = program.to_cbor();
    let req = BuildRequest {
        backend: BackendPin {
            identity: desc.identity,
            sha256: "0".repeat(64),
        },
        target: TargetRequest {
            backend_api: flick_backend::VERSION.into(),
            ir_version: IR_VERSION.into(),
            language_version: "0.5.0".into(),
            runtime_abis: Vec::new(),
            environment: Environment {
                backend: "native".into(),
                platform: "wasm32".into(),
            },
            tags: vec!["native".into(), "wasm32".into()],
            host_package: None,
            profile: Profile::Release,
            mode: Mode::WholeProgram,
            required_capabilities: Vec::new(),
            options: vec![OptionValue {
                key: "ir-only".into(),
                value: "true".into(),
            }],
        },
        program: program_bytes,
        module_root: None,
        modules: Vec::new(),
        sources: Vec::new(),
        inputs: Vec::new(),
        projections: Vec::new(),
        package_targets: Vec::new(),
        root_handlers: Vec::new(),
        foreign: Vec::new(),
        inline_foreign: Vec::new(),
        entries: Vec::new(),
        exports: vec![BackendHostExport {
            name: "score".into(),
            symbol: Symbol {
                module: "Suite".into(),
                name: "score".into(),
            },
            span: BackendSpan {
                file: 0,
                start: 0,
                end: 0,
            },
        }],
        headers: None,
        test_roots: Vec::new(),
        toolchains: vec![Toolchain {
            id: "opt".into(),
            version: "23.1.3".into(),
            sha256: "1".repeat(64),
        }],
        runtime_dependencies: Vec::new(),
        declared_dependencies: None,
    };
    let mut inputs = DeclaredInputs::new(&[], |_| None).expect("empty inputs");
    let r1 = Native.generate(&req, &mut inputs).expect("gen 1");
    let r2 = Native.generate(&req, &mut inputs).expect("gen 2");
    assert_eq!(r1, r2, "backend generation must be deterministic");
    assert!(r1.artifacts.iter().any(|a| a.path == "module.ll"));
    assert!(r1.artifacts.iter().any(|a| a.path == "exports.json"));
    assert!(r1.artifacts.iter().any(|a| a.path == "sourcemap.json"));
}
