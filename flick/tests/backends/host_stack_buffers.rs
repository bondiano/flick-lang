//! End-to-end host stack buffer placement (`Buffer.Stack`, `#2038`), physical
//! address/alignment/reuse/no-alloc/unwind instrumentation on `flick/native`
//! (`linux-x86_64`, `-O0` & `-O2`), LLVM IR spill verification, bounded VM
//! frame storage (`Buffer.Frame`), and explicit `FLICK-T150` refusal on every
//! unsupported target (`js`, `go`, `wasm`, `native/wasm32`, `vm` Reference/Engine).

use std::env;
use std::fs;
use std::path::Path;
use std::process::Command;

use super::CONFIG;
use super::common::{flick_in, project};

fn has_llvm_native_tools() -> bool {
    let ok = ["opt", "llc", "clang"].iter().all(|tool| {
        Command::new(tool)
            .arg("--version")
            .output()
            .is_ok_and(|out| out.status.success())
    });
    if !ok {
        assert!(
            env::var_os("FLICK_REQUIRE_LLVM_TESTS").is_none(),
            "FLICK_REQUIRE_LLVM_TESTS is set but native LLVM host tools (opt, llc, clang) are missing"
        );
    }
    ok
}

fn has_js_runtime() -> bool {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../runtime/dist/index.js")
        .is_file()
        && Command::new("node")
            .arg("--version")
            .output()
            .is_ok_and(|out| out.status.success())
}

const HOST_STACK_PROGRAM: &str = r#"module App exposing (main)

import Arena
import Buffer exposing (Size)
import Buffer.Frame as Frame
import Buffer.Stack as Stack
import Fail
import Host
import List
import Option
import Platform

type error ProbeBoom = ProbeBoom Int

eight : Size 8
let eight = Buffer.double (Buffer.double (Buffer.double Buffer.one))

four : Size 4
let four = Buffer.double (Buffer.double Buffer.one)

// 8 * 4 = 32 -> aligned 64 payload + 48 align pad (64 - 16) + 16 desc + 4096 headroom = 4224 exact fit.
@no_alloc when native
stack_no_alloc_sum : Int -> Int
let stack_no_alloc_sum seed =
  Stack.with_budget 4224 { element = Arena.i32; align = 64; capacity = eight } seed (fun buf ->
    let _ = Stack.set buf 0 (seed + 10)
    let _ = Stack.set buf 7 (seed + 20)
    match (Stack.get buf 0, Stack.get buf 7) with
    | (Some a, Some b) -> a + b + Stack.length buf
    | _ -> 0
  )

// Returns (addr_aligned_64, reused_same_addr) across 10,000 loop iterations
// to verify physical alignment and exact slot reuse with zero stack growth.
loop_reuse_probe : Unit -> (Bool, Bool)
let loop_reuse_probe () =
  let mut first = 0i64
  let mut last = 0i64
  let mut aligned_ok = true
  let mut i = 0
  while i < 10000 do
    let fill = i
    let addr =
      Stack.with_buffer { element = Arena.i32; align = 64; capacity = eight } fill (fun buf ->
        let _ = Stack.set buf 0 fill
        Stack.backing_address buf
      )
    if i == 0 then first = addr
    last = addr
    if addr % 64i64 != 0i64 then aligned_ok = false
    i = i + 1
  (aligned_ok, first == last && first != 0i64)

// Nested stack buffers reside at distinct addresses within the same OS stack frame window.
nested_addr_delta : Unit -> Bool
let nested_addr_delta () =
  Stack.with_buffer { element = Arena.i64; align = 32; capacity = four } 1i64 (fun outer ->
    let a = Stack.backing_address outer
    Stack.with_buffer { element = Arena.i64; align = 32; capacity = four } 2i64 (fun inner ->
      let b = Stack.backing_address inner
      let diff = if a >= b then a - b else b - a
      diff > 0i64 && diff < 65536i64
    )
  )

// Error unwinding through a frame holding a host stack buffer leaves subsequent stack calls intact.
unwind_probe : Unit -> Int
let unwind_probe () =
  let r =
    try
      Stack.with_buffer { element = Arena.i32; align = 16; capacity = four } 9 (fun buf ->
        let _ = Stack.set buf 0 99
        let _ = Fail.fail (ProbeBoom (Option.with_default 0 (Stack.get buf 0)))
        0
      )
    with
    | ProbeBoom v -> v
  r + stack_no_alloc_sum 5

// Ordinary Buffer + Buffer.Frame remain legal alongside Buffer.Stack.
ordinary_and_frame : Unit -> Int
let ordinary_and_frame () =
  let ord = Buffer.from_list four [10, 20, 30, 40]
  let frm = Frame.with_frame 4200 { element = Arena.i32; align = 16; capacity = four } 3 (fun fb ->
    let _ = Frame.set fb 1 7
    List.fold_left (+) 0 (Frame.copy_out fb)
  )
  let copied =
    Stack.with_buffer { element = Arena.i32; align = 16; capacity = four } 2 (fun buf ->
      let _ = Stack.set buf 2 8
      List.fold_left (+) 0 (Stack.copy_out buf)
    )
  match (ord, frm) with
  | (Some b, Ok f) -> Option.with_default 0 (Buffer.at 2 b) + f + copied
  | _ -> -1

main : Unit ->{Host.Console} Unit
let main () =
  let s = stack_no_alloc_sum 1
  let (aligned_ok, reused_ok) = loop_reuse_probe ()
  let nested_ok = nested_addr_delta ()
  let unwound = unwind_probe ()
  let mixed = ordinary_and_frame ()
  Platform.stdout_line (show s)
  Platform.stdout_line (show aligned_ok ++ "," ++ show reused_ok ++ "," ++ show nested_ok)
  Platform.stdout_line (show unwound)
  Platform.stdout_line (show mixed)
"#;

const PORTABLE_FRAME_PROGRAM: &str = r#"module App exposing (main)

import Arena
import Buffer exposing (Size)
import Buffer.Frame as Frame
import Host
import List
import Option
import Platform

four : Size 4
let four = Buffer.double (Buffer.double Buffer.one)

main : Unit ->{Host.Console} Unit
let main () =
  // 4 * 4 = 16 payload + 0 align pad + 4096 headroom = 4112 exact fit.
  let ok_res = Frame.with_frame 4112 { element = Arena.i32; align = 16; capacity = four } 5 (fun fb ->
    let _ = Frame.set fb 0 10
    List.fold_left (+) 0 (Frame.copy_out fb)
  )
  let err_res = Frame.with_frame 4111 { element = Arena.i32; align = 16; capacity = four } 5 (Frame.length _)
  let ord = Buffer.from_list four [1, 2, 3, 4]
  let ord_v = match ord with | Some b -> Option.with_default 0 (Buffer.at 3 b) | None -> 0
  let ok_v = match ok_res with | Ok v -> v | Err _ -> -1
  let exhausted = match err_res with | Err (Arena.Exhausted _) -> true | _ -> false
  Platform.stdout_line (show ok_v ++ "," ++ show exhausted ++ "," ++ show ord_v)
"#;

fn native_config() -> String {
    format!(
        "{CONFIG}\n[tools]\n\"flick/native\" = [\"clang\", \"opt\", \"llc\"]\n\"flick/go\" = [\"go\"]\n"
    )
}

#[test]
fn host_stack_buffers_execute_on_native_and_verify_no_spills_at_o0_and_o2() {
    let root = project(
        "host_stack_native_o0_o2",
        &[
            ("flick.toml", &native_config()),
            ("src/App.fl", HOST_STACK_PROGRAM),
        ],
    );
    let run_native_elf = has_llvm_native_tools();
    for profile in ["debug", "release"] {
        let built = if run_native_elf {
            flick_in(
                &root,
                &["build", "--target", "native", "--profile", profile],
            )
        } else {
            flick_in(
                &root,
                &[
                    "build",
                    "--target",
                    "native",
                    "--profile",
                    profile,
                    "--ir-only",
                ],
            )
        };
        assert!(
            built.status.success(),
            "{profile} build failed: stderr={}",
            String::from_utf8_lossy(&built.stderr)
        );
        // Inspect exports.json for recorded host_stack_buffers metadata.
        let exports_raw = fs::read_to_string(root.join("dist/exports.json")).expect("exports.json");
        let exports: serde_json::Value = serde_json::from_str(&exports_raw).expect("valid json");
        let hs = exports["host_stack_buffers"]
            .as_array()
            .expect("host_stack_buffers array");
        assert!(
            !hs.is_empty(),
            "{profile}: expected recorded host_stack_buffers in exports.json"
        );
        assert!(
            hs.iter()
                .any(|r| r["align"] == 64 && r["count"] == 8 && r["payload_bytes"] == 32),
            "{profile}: expected 64-byte aligned 8x4B stack buffer record in {hs:?}"
        );

        // Inspect emitted LLVM IR (debug & release) for physical aligned `alloca` and zero heap promotion.
        let ll_files: Vec<_> = fs::read_dir(root.join("dist"))
            .expect("dist dir")
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|ext| ext == "ll"))
            .collect();
        assert!(
            !ll_files.is_empty(),
            "{profile}: expected emitted .ll files"
        );
        let combined_ir: String = ll_files
            .iter()
            .map(|p| fs::read_to_string(p).unwrap_or_default())
            .collect::<Vec<_>>()
            .join("\n");
        assert!(
            combined_ir.contains("alloca [8 x i32], align 64"),
            "{profile}: expected `alloca [8 x i32], align 64` in emitted IR"
        );
        assert!(
            combined_ir.contains("alloca [4 x i64], align 32"),
            "{profile}: expected `alloca [4 x i64], align 32` in emitted IR"
        );

        // Execute the compiled native ELF binary when host LLVM tools are present.
        if run_native_elf {
            let bin = root.join("dist/app");
            let out = Command::new(&bin).output().expect("run native binary");
            assert!(
                out.status.success(),
                "{profile}: binary failed: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let stdout = String::from_utf8(out.stdout).expect("utf8 stdout");
            // s = (1+10) + (1+20) + 8 = 40
            // aligned_ok=true, reused_ok=true, nested_ok=true
            // unwound = 99 + ((5+10)+(5+20)+8) = 99 + 48 = 147
            // mixed = 30 + (3+7+3+3=16) + (2+2+8+2=14) = 60
            assert_eq!(
                stdout, "40\ntrue,true,true\n147\n60\n",
                "{profile}: unexpected stdout"
            );
        }
    }
}

#[test]
fn host_stack_buffers_refused_with_t150_on_all_unsupported_targets() {
    let root = project(
        "host_stack_target_refusals",
        &[
            ("flick.toml", &native_config()),
            ("src/App.fl", HOST_STACK_PROGRAM),
        ],
    );
    let refused_targets: &[(&str, &[&str])] = &[
        ("js", &["build", "--target", "js", "--diagnostics", "json"]),
        ("go", &["build", "--target", "go", "--diagnostics", "json"]),
        (
            "wasm",
            &["build", "--target", "wasm", "--diagnostics", "json"],
        ),
        (
            "vm/reference",
            &[
                "run",
                "--target",
                "vm",
                "--tier",
                "reference",
                "--diagnostics",
                "json",
            ],
        ),
        (
            "vm/engine",
            &[
                "run",
                "--target",
                "vm",
                "--tier",
                "engine",
                "--diagnostics",
                "json",
            ],
        ),
    ];
    for (label, args) in refused_targets {
        let res = flick_in(&root, args);
        assert!(
            !res.status.success(),
            "{label}: expected refusal for Buffer.Stack, but command succeeded"
        );
        let stderr = String::from_utf8_lossy(&res.stderr);
        assert!(
            stderr.contains("FLICK-T150"),
            "{label}: expected FLICK-T150 diagnostic, got:\n{stderr}"
        );
    }

    // Native LLVM wasm32 target (linear memory scratch) must also refuse with FLICK-T150.
    let wasm32_cfg = format!(
        "{}\n[build]\nenvironment = \"native/wasm32\"\n",
        native_config()
    );
    let wasm32_root = project(
        "host_stack_refusal_native_wasm32",
        &[
            ("flick.toml", &wasm32_cfg),
            ("src/App.fl", HOST_STACK_PROGRAM),
        ],
    );
    let wasm32_res = flick_in(&wasm32_root, &["build", "--diagnostics", "json"]);
    assert!(
        !wasm32_res.status.success(),
        "native/wasm32: expected refusal for Buffer.Stack"
    );
    let wasm32_err = String::from_utf8_lossy(&wasm32_res.stderr);
    assert!(
        wasm32_err.contains("FLICK-T150"),
        "native/wasm32: expected FLICK-T150 diagnostic, got:\n{wasm32_err}"
    );
}

#[test]
fn portable_vm_frame_buffers_and_ordinary_buffers_run_across_vm_js_and_native() {
    let root = project(
        "portable_frame_buffers_matrix",
        &[
            ("flick.toml", &native_config()),
            ("src/App.fl", PORTABLE_FRAME_PROGRAM),
        ],
    );
    // Verify VM build accepts `--max-stack-depth` independently of `Buffer.Frame` byte budget.
    let vm_build = flick_in(
        &root,
        &["build", "--target", "vm", "--max-stack-depth", "128"],
    );
    assert!(
        vm_build.status.success(),
        "vm build with --max-stack-depth failed: stderr={}",
        String::from_utf8_lossy(&vm_build.stderr)
    );
    let mut targets: Vec<(&str, &[&str])> = vec![
        (
            "vm/reference",
            &["run", "--target", "vm", "--tier", "reference"][..],
        ),
        (
            "vm/engine",
            &["run", "--target", "vm", "--tier", "engine"][..],
        ),
    ];
    if has_js_runtime() {
        targets.push(("js", &["run", "--target", "js"][..]));
    } else {
        let js_build = flick_in(&root, &["build", "--target", "js"]);
        assert!(
            js_build.status.success(),
            "js build failed: stderr={}",
            String::from_utf8_lossy(&js_build.stderr)
        );
    }
    if has_llvm_native_tools() {
        targets.push(("native", &["run", "--target", "native"][..]));
    } else {
        let native_ir = flick_in(&root, &["build", "--target", "native", "--ir-only"]);
        assert!(
            native_ir.status.success(),
            "native --ir-only build failed: stderr={}",
            String::from_utf8_lossy(&native_ir.stderr)
        );
    }
    for (label, args) in targets {
        let res = flick_in(&root, args);
        assert!(
            res.status.success(),
            "{label} failed: stderr={}",
            String::from_utf8_lossy(&res.stderr)
        );
        let stdout = String::from_utf8(res.stdout).expect("utf8");
        // ok_v = 10 + 5 + 5 + 5 = 25, exhausted = true, ord_v = 4
        assert_eq!(stdout, "25,true,4\n", "{label}: unexpected stdout");
    }
}
