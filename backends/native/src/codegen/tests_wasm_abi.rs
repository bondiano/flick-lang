//! End-to-end LLVM `wasm32` WIT, WASI, canonical ABI, and Perceus ownership
//! integration tests in embedded Wasmtime 48.0.8 (`#2537`).

use std::path::Path;
use std::process::Command;
use std::{env, fs, process, slice};

use flick_ir::{
    Adapter, Arith, BinOp, Binding, ExprKind, Foreign, ForeignMode, HostExport, IrType, Item,
    ItemKind, Lit, Num, Program, TypeRef,
};
use wasmtime::component::{Component, Linker};
use wasmtime::{Engine, ResourceLimiter, Store};

use super::ir_writer::SourceIndex;
use super::target::TargetProfile;
use super::tests_fixtures::{
    app, bin, bool_ty, expr, fun_ty, global, int_lit, int_ty, local, make_module, make_program,
    param, s, str_ty, value_item,
};
use super::{EmittedModule, emit};
use crate::wasm_pack::{PackOptions, package_wasi_command, package_wit_component};

fn unit_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Unit".into(),
        args: Vec::new(),
    })
}

fn has_llvm_wasm_tools() -> bool {
    ["opt", "llc", "clang", "wasm-ld"]
        .iter()
        .all(|t| Command::new(t).arg("--version").output().is_ok())
}

fn run_cmd(cmd: &str, args: &[&str]) {
    let out = Command::new(cmd)
        .args(args)
        .env("NIX_HARDENING_ENABLE", "")
        .output()
        .unwrap_or_else(|e| panic!("failed to run {cmd}: {e}"));
    assert!(
        out.status.success(),
        "{cmd} {:?} failed:\nSTDOUT:\n{}\nSTDERR:\n{}",
        args,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

fn link_llvm_wasm_core(tmp: &Path, stem: &str, emitted: &EmittedModule) -> Vec<u8> {
    let ll = tmp.join(format!("{stem}.ll"));
    let bc = tmp.join(format!("{stem}.bc"));
    let obj = tmp.join(format!("{stem}.o"));
    let wasm = tmp.join(format!("{stem}.wasm"));
    fs::write(&ll, &emitted.llvm_ir).expect("write ll");

    run_cmd(
        "opt",
        &[
            "-passes=verify,default<O2>",
            ll.to_str().expect("ll utf8"),
            "-o",
            bc.to_str().expect("bc utf8"),
        ],
    );
    run_cmd(
        "llc",
        &[
            "-mtriple=wasm32-unknown-unknown",
            "-filetype=obj",
            "-O2",
            bc.to_str().expect("bc utf8"),
            "-o",
            obj.to_str().expect("obj utf8"),
        ],
    );

    let rt_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("runtime");
    let inc = format!("-I{}", rt_root.join("include").display());
    let mut link_objs = vec![obj.to_string_lossy().into_owned()];
    for (idx, src) in ["src/rc.c", "src/string_utf16.c", "src/wasm_cabi.c"]
        .iter()
        .enumerate()
    {
        let rt_obj = tmp.join(format!("{stem}_rt_{idx}.o"));
        run_cmd(
            "clang",
            &[
                "--target=wasm32-unknown-unknown",
                "-std=c99",
                "-ffreestanding",
                "-fno-builtin",
                "-Wno-unused-command-line-argument",
                "-O2",
                &inc,
                "-c",
                rt_root.join(src).to_str().expect("src utf8"),
                "-o",
                rt_obj.to_str().expect("rt_obj utf8"),
            ],
        );
        link_objs.push(rt_obj.to_string_lossy().into_owned());
    }

    let mut ld_args: Vec<String> = vec!["--no-entry".into(), "--export-dynamic".into()];
    if !emitted.wasm_imports.is_empty() {
        ld_args.push("--allow-undefined".into());
    }
    for exp in &emitted.exports {
        ld_args.push(format!("--export={}", exp.export_name));
    }
    for sym in [
        "cabi_realloc",
        "flick_arena_mark",
        "flick_arena_reset",
        "flick_retain",
        "flick_release",
        "flick_heap_live_objects",
        "flick_heap_live_bytes",
        "flick_heap_peak_live_bytes",
        "flick_cabi_lift_utf16",
        "flick_cabi_lower_utf16",
        "flick_cabi_lift_str_list",
        "flick_cabi_lower_str_list",
    ] {
        ld_args.push(format!("--export={sym}"));
    }
    ld_args.push("--strip-all".into());
    ld_args.extend(link_objs);
    ld_args.push("-o".into());
    ld_args.push(wasm.to_string_lossy().into_owned());

    let arg_refs: Vec<&str> = ld_args.iter().map(String::as_str).collect();
    run_cmd("wasm-ld", &arg_refs);
    fs::read(&wasm).expect("read linked wasm")
}

/// Builds the exact `tools/wasm-perceus/wit/src/Boundary.fl` IR fixture.
#[expect(
    clippy::too_many_lines,
    reason = "constructs Boundary.fl IR fixture for WIT boundary test"
)]
fn build_boundary_program() -> Program {
    let i = int_ty();
    let st = str_ty();
    let b = bool_ty();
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
                ty: Some(fun_ty(slice::from_ref(&st), i.clone())),
            }),
            span: s(),
        }],
        Vec::new(),
        Vec::new(),
    );

    let tag_ty = fun_ty(slice::from_ref(&st), st.clone());
    let tag_item = value_item(
        "tag",
        tag_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("text", st.clone())],
                body: Box::new(bin(
                    BinOp::Concat,
                    local("text", st.clone()),
                    expr(ExprKind::Lit(Lit::String("!".into())), st.clone()),
                    st.clone(),
                )),
            },
            tag_ty,
        ),
    );

    let lengths_ty = fun_ty(&[i.clone(), i.clone()], i.clone());
    let text_call = app(
        global("Boundary", "text", fun_ty(slice::from_ref(&i), st.clone())),
        local("left", i.clone()),
        st.clone(),
    );
    let len_call = app(
        global("String", "length", fun_ty(slice::from_ref(&st), i.clone())),
        text_call,
        i.clone(),
    );
    let rec_call = app(
        app(
            global("Boundary", "lengths", lengths_ty.clone()),
            bin(
                BinOp::Arith(Arith::Sub, Num::Int),
                local("left", i.clone()),
                int_lit(1),
                i.clone(),
            ),
            fun_ty(slice::from_ref(&i), i.clone()),
        ),
        bin(
            BinOp::Arith(Arith::Add, Num::Int),
            local("sum", i.clone()),
            len_call,
            i.clone(),
        ),
        i.clone(),
    );
    let lengths_item = value_item(
        "lengths",
        lengths_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("left", i.clone()), param("sum", i.clone())],
                body: Box::new(expr(
                    ExprKind::If(
                        Box::new(bin(BinOp::Eq, local("left", i.clone()), int_lit(0), b)),
                        Box::new(local("sum", i.clone())),
                        Box::new(rec_call),
                    ),
                    i.clone(),
                )),
            },
            lengths_ty.clone(),
        ),
    );

    let measure_ty = fun_ty(slice::from_ref(&i), i.clone());
    let measure_item = value_item(
        "measure",
        measure_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("n", i.clone())],
                body: Box::new(app(
                    app(
                        global("Boundary", "lengths", lengths_ty),
                        local("n", i.clone()),
                        fun_ty(slice::from_ref(&i), i.clone()),
                    ),
                    int_lit(0),
                    i.clone(),
                )),
            },
            measure_ty,
        ),
    );

    let text_foreign = Item {
        kind: ItemKind::Foreign(Foreign {
            name: "text".into(),
            source_name: None,
            mode: ForeignMode::Pure,
            binding: Binding::Module {
                from: "wit:bench:memory/input".into(),
                name: "text".into(),
            },
            stages: vec![false],
            dicts: 0,
            arity: 1,
            adapter: Adapter::default(),
            catch: None,
            type_params: Vec::new(),
            ty: Some(fun_ty(&[i], st)),
        }),
        span: s(),
    };

    let boundary_mod = make_module(
        "Boundary",
        vec![text_foreign, tag_item, lengths_item, measure_item],
        Vec::new(),
        vec![
            HostExport {
                name: "tag".into(),
                export_name: "tag".into(),
                span: s(),
            },
            HostExport {
                name: "measure".into(),
                export_name: "measure".into(),
                span: s(),
            },
        ],
    );
    make_program(vec![string_mod, boundary_mod])
}

/// Builds a portable `#2047` memory-contract arithmetic/WASI module (`add`, `main`).
fn build_wasi_and_contract_program() -> Program {
    let i = int_ty();
    let u = unit_ty();
    let add_ty = fun_ty(&[i.clone(), i.clone()], i.clone());
    let add_item = value_item(
        "add",
        add_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("a", i.clone()), param("b", i.clone())],
                body: Box::new(bin(
                    BinOp::Arith(Arith::Add, Num::Int),
                    local("a", i.clone()),
                    local("b", i.clone()),
                    i,
                )),
            },
            add_ty,
        ),
    );
    let main_ty = fun_ty(slice::from_ref(&u), u.clone());
    let main_item = value_item(
        "main",
        main_ty.clone(),
        expr(
            ExprKind::Lambda {
                params: vec![param("_u", u.clone())],
                body: Box::new(expr(ExprKind::Lit(Lit::Unit), u)),
            },
            main_ty,
        ),
    );
    make_program(vec![make_module(
        "App",
        vec![add_item, main_item],
        Vec::new(),
        vec![HostExport {
            name: "add".into(),
            export_name: "add".into(),
            span: s(),
        }],
    )])
}

#[derive(Default)]
struct PeakLimiter {
    peak: usize,
}

impl ResourceLimiter for PeakLimiter {
    fn memory_growing(
        &mut self,
        _current: usize,
        desired: usize,
        _maximum: Option<usize>,
    ) -> wasmtime::Result<bool> {
        self.peak = self.peak.max(desired);
        Ok(true)
    }

    fn table_growing(
        &mut self,
        _current: usize,
        _desired: usize,
        _maximum: Option<usize>,
    ) -> wasmtime::Result<bool> {
        Ok(true)
    }
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end LLVM wasm32 WIT boundary, WASI command, contract, and async refusal test"
)]
fn llvm_wasm_wit_perceus_boundary_and_wasi_command_run_in_wasmtime() {
    if !has_llvm_wasm_tools() {
        return;
    }
    let tmp = env::temp_dir().join(format!("flick-llvm-wasm-abi-{}", process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("tmp dir");

    // 1. Real `tools/wasm-perceus/wit` (`Boundary.fl`) compiled via LLVM -> WIT Component -> Wasmtime 48.0.8.
    let program = build_boundary_program();
    let roots = vec![
        ("Boundary".into(), "tag".into()),
        ("Boundary".into(), "measure".into()),
    ];
    let sources = SourceIndex::new(&[("Boundary.fl".into(), String::new())]);
    let emitted = emit(&program, &roots, TargetProfile::wasm32(), &sources, false)
        .expect("emit Boundary wasm32 IR");
    assert_eq!(emitted.wasm_imports.len(), 1);
    assert_eq!(emitted.wasm_imports[0].module, "wit:bench:memory/input");
    assert_eq!(emitted.wasm_imports[0].name, "text");

    let core_wasm = link_llvm_wasm_core(&tmp, "boundary", &emitted);
    let world_wit = r"
package bench:memory;

interface input {
    text: func(index: s32) -> string;
}

world boundary {
    import input;
    export tag: func(value: string) -> string;
    export measure: func(count: s32) -> s32;
}
";
    let component_bytes = package_wit_component(
        &core_wasm,
        world_wit,
        Some("boundary"),
        PackOptions { allow_async: false },
    )
    .expect("package LLVM core into WIT component");

    let engine = Engine::default();
    let component = Component::new(&engine, &component_bytes).expect("Wasmtime compile component");
    let mut store = Store::new(&engine, PeakLimiter::default());
    store.limiter(|m| m);
    let mut linker = Linker::new(&engine);
    let imported = "λ🍐".repeat(1024);
    linker
        .instance("bench:memory/input")
        .expect("import instance")
        .func_wrap("text", move |_, (_index,): (i32,)| Ok((imported.clone(),)))
        .expect("wrap text import");
    let guest = linker
        .instantiate(&mut store, &component)
        .expect("instantiate boundary component");

    let tag = guest
        .get_typed_func::<(&str,), (String,)>(&mut store, "tag")
        .expect("tag export");
    let input = "a🍐λ".repeat(1024);
    let expected = format!("{input}!");
    for _ in 0..500 {
        let (got,) = tag.call(&mut store, (&input,)).expect("tag call");
        assert_eq!(got, expected);
    }
    let export_peak = store.data().peak;
    assert!(
        export_peak <= 6 * 65536,
        "500x 4096-unit UTF-16 exports must stay bounded by post-return arena reset, got {export_peak} bytes"
    );

    let measure = guest
        .get_typed_func::<(i32,), (i32,)>(&mut store, "measure")
        .expect("measure export");
    let (total_units,) = measure.call(&mut store, (500,)).expect("measure call");
    assert_eq!(total_units, 3072 * 500);
    let import_peak = store.data().peak;
    assert!(
        import_peak <= 8 * 65536,
        "500x 3072-unit UTF-16 imports must stay bounded, got {import_peak} bytes"
    );

    // 2. WASI CLI command (`wasi:cli/command@0.2.0`) and `#2047` WIT query on LLVM wasm32.
    let app_prog = build_wasi_and_contract_program();
    let app_roots = vec![("App".into(), "add".into()), ("App".into(), "main".into())];
    let app_emitted = emit(
        &app_prog,
        &app_roots,
        TargetProfile::wasm32(),
        &SourceIndex::new(&[("App.fl".into(), String::new())]),
        false,
    )
    .expect("emit App wasm32");
    let app_core = link_llvm_wasm_core(&tmp, "app", &app_emitted);

    let wasi_comp = package_wasi_command(&app_core, "App.main").expect("package WASI command");
    let wasi_parsed = Component::new(&engine, &wasi_comp).expect("compile WASI command");
    let mut wasi_store = Store::new(&engine, ());
    let wasi_inst = Linker::new(&engine)
        .instantiate(&mut wasi_store, &wasi_parsed)
        .expect("instantiate WASI command");
    let run_iface = wasi_inst
        .get_export_index(&mut wasi_store, None, "wasi:cli/run@0.2.0")
        .expect("wasi:cli/run interface");
    let run_fn_idx = wasi_inst
        .get_export_index(&mut wasi_store, Some(&run_iface), "run")
        .expect("run function");
    let run_fn = wasi_inst
        .get_typed_func::<(), (Result<(), ()>,)>(&mut wasi_store, run_fn_idx)
        .expect("typed run func");
    assert_eq!(
        run_fn.call(&mut wasi_store, ()).expect("run call").0,
        Ok(())
    );

    let contract_wit =
        "package flick:contract; world math { export add: func(a: s32, b: s32) -> s32; }";
    let contract_comp = package_wit_component(
        &app_core,
        contract_wit,
        Some("math"),
        PackOptions { allow_async: false },
    )
    .expect("package contract WIT component");
    let contract_parsed = Component::new(&engine, &contract_comp).expect("compile contract");
    let contract_inst = Linker::new(&engine)
        .instantiate(&mut wasi_store, &contract_parsed)
        .expect("instantiate contract");
    let add_fn = contract_inst
        .get_typed_func::<(i32, i32), (i32,)>(&mut wasi_store, "add")
        .expect("add export");
    assert_eq!(add_fn.call(&mut wasi_store, (19, 23)).expect("add").0, 42);

    // 3. Explicit refusal of unsupported async/WASIp3 worlds in synchronous profile.
    let async_wit = r"
package wasi:clocks@0.3.0;
interface monotonic-clock {
    wait-for: func(ns: u64);
}
world timer {
    import monotonic-clock;
    export add: func(a: s32, b: s32) -> s32;
}
";
    let refused = package_wit_component(
        &app_core,
        async_wit,
        Some("timer"),
        PackOptions { allow_async: false },
    )
    .expect_err("WASIp3 timer import must be refused in sync profile");
    assert!(
        refused.contains("WASIp3") || refused.contains("synchronous profile"),
        "unexpected refusal message: {refused}"
    );

    println!(
        "LLVM wasm32 WIT perceus_boundary: component={}B export_peak={}B ({} pages) import_peak={}B ({} pages) wasi_cmd={}B",
        component_bytes.len(),
        export_peak,
        export_peak / 65536,
        import_peak,
        import_peak / 65536,
        wasi_comp.len(),
    );

    let _ = fs::remove_dir_all(&tmp);
}
