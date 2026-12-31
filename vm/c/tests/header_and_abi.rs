//! Header/ABI drift check, safety-comment audit, and strict C99 (`-std=c99
//! -Wall -Wextra -Werror`) end-to-end integration test against `flick_vm.h`
//! and `libflick_vm_c.a`.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::{self, Command};

use flick_core::diagnostics::Severity;
use flick_core::iface::{Decl, Interface, Namespace};
use flick_core::ir::memory::Name;
use flick_core::project::{self, TargetOverride};
use flick_core::repl::lower_compilation;
use flick_core::source::SourceMap;
use flick_vm::image::build_static_image;

fn crate_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn extract_header_functions(header: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut in_comment = false;
    for raw_line in header.lines() {
        let line = raw_line.trim();
        if line.starts_with("/*") {
            in_comment = !line.contains("*/");
            continue;
        }
        if in_comment {
            if line.contains("*/") {
                in_comment = false;
            }
            continue;
        }
        if line.is_empty()
            || line.starts_with('#')
            || line.starts_with("typedef")
            || line.starts_with("extern \"C\"")
            || line.contains("(*")
        {
            continue;
        }
        if let Some(paren_idx) = line.find('(') {
            let prefix = line[..paren_idx].trim();
            if let Some(name) = prefix
                .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .rfind(|tok| !tok.is_empty())
                && name.starts_with("flick_")
            {
                out.insert(name.to_owned());
            }
        }
    }
    out
}

fn extract_rust_exports(src_dir: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for entry in fs::read_dir(src_dir).expect("read src dir") {
        let path = entry.expect("entry").path();
        if path.extension().and_then(|e| e.to_str()) != Some("rs") {
            continue;
        }
        let text = fs::read_to_string(&path).expect("read rs");
        let lines: Vec<&str> = text.lines().collect();
        for (i, line) in lines.iter().enumerate() {
            if line.contains("extern \"C\" fn flick_")
                && let Some(pos) = line.find("fn flick_")
            {
                let rest = &line[pos + 3..];
                let name: String = rest
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                assert!(
                    i > 0 && lines[i - 1].contains("no_mangle"),
                    "{}:{} missing #[unsafe(no_mangle)] before `{name}`",
                    path.display(),
                    i + 1
                );
                out.insert(name);
            }
        }
    }
    out
}

#[test]
fn header_declares_exact_exported_abi_symbols_and_safety_comments() {
    let root = crate_dir();
    let header_path = root.join("include/flick_vm.h");
    let header = fs::read_to_string(&header_path).expect("read flick_vm.h");

    assert!(header.contains("#ifndef FLICK_VM_H"));
    assert!(header.contains("#define FLICK_VM_H"));
    assert!(header.contains("#ifdef __cplusplus"));
    assert!(header.contains("extern \"C\" {"));

    let mut header_syms = extract_header_functions(&header);
    let ui_header = fs::read_to_string(root.join("include/flick_ui.h")).expect("read flick_ui.h");
    header_syms.extend(extract_header_functions(&ui_header));
    let rust_syms = extract_rust_exports(&root.join("src"));
    assert!(
        header_syms.len() >= 40,
        "expected >= 40 C API functions, found {}",
        header_syms.len()
    );
    assert_eq!(
        header_syms, rust_syms,
        "C header declarations must match #[unsafe(no_mangle)] Rust exports 1-to-1"
    );

    // Every `unsafe {` block in `vm/c/src/*.rs` must carry a preceding `// SAFETY:` comment.
    for entry in fs::read_dir(root.join("src")).expect("read src") {
        let path = entry.expect("entry").path();
        if path.extension().and_then(|e| e.to_str()) != Some("rs") {
            continue;
        }
        let src = fs::read_to_string(&path).expect("read src");
        let lines: Vec<&str> = src.lines().collect();
        for (idx, line) in lines.iter().enumerate() {
            let trimmed = line.trim();
            if trimmed.starts_with("//") {
                continue;
            }
            if trimmed.contains("unsafe {") {
                let start = idx.saturating_sub(6);
                let has_safety = lines[start..=idx]
                    .iter()
                    .any(|prev| prev.contains("// SAFETY:"));
                assert!(
                    has_safety,
                    "{}:{} missing `// SAFETY:` comment before `unsafe` block: {trimmed}",
                    path.display(),
                    idx + 1
                );
            }
        }
    }
}

struct MemHost(BTreeMap<PathBuf, String>);

impl project::Host for MemHost {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        self.0
            .get(p)
            .map(|s| s.as_bytes().to_vec())
            .ok_or_else(|| io::ErrorKind::NotFound.into())
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }
}

fn compile_c_test_image() -> Vec<u8> {
    let src = r#"
module Game.Score exposing (apply_turn, fetch_sum, work, spin, alloc_big, may_fail_call, send_area)

import Arena
import Buffer
import BufferPool exposing (Lease)
import Static exposing (Area)

turn_bonus : () ->{IO} Int
foreign turn_bonus from "host" "turn_bonus"

fetch_async : Int ->{IO} Int
foreign fetch_async from "host:async" "fetch_async"

may_fail : Int ->{IO} Int
foreign may_fail from "host" "may_fail"

apply_turn : { score : Int; points : Int } ->{IO} Int
let apply_turn turn =
    turn.score + turn.points + turn_bonus ()

fetch_sum : Int ->{IO} Int
let fetch_sum seed =
    let a = fetch_async seed
    let b = fetch_async (a + 1)
    a + b

sum_loop : Int -> Int -> Int
let sum_loop n acc =
    if n <= 0 then acc else sum_loop (n - 1) (acc + n)

work : Int -> Int
let work n =
    sum_loop n 0

spin : Int -> Int
let spin n =
    if n <= 0 then 0 else spin (n - 1) + 1

alloc_big : Int -> List Int -> List Int
let alloc_big n acc =
    if n <= 0 then acc else alloc_big (n - 1) ([n] ++ acc)

may_fail_call : Int ->{IO} Int
let may_fail_call x =
    may_fail x

exchange : Lease t m n UInt8 ->{Async, IO} Unit
foreign effect exchange from "host:radio" "exchange"
  retention call
  reviewed "radio@1"

area : Area Buffer.Managed 1 UInt8
let area = Static.area Arena.managed_memory { element = Arena.u8; align = 1; capacity = Buffer.one } 0

send_area : Unit ->{Async, IO, State} Unit
let send_area () = scope {
  match Static.claim area with
  | Err Static.Claimed -> ()
  | Ok lease ->
    exchange lease
    BufferPool.release lease
}
"#;
    let mut files = BTreeMap::new();
    let root_path = PathBuf::from("/Game/Score.fl");
    files.insert(root_path.clone(), src.to_owned());
    let host = MemHost(files);
    let mut sources = SourceMap::default();
    let target = TargetOverride {
        target: Some("vm".to_owned()),
        ..TargetOverride::default()
    };
    let (diags, comp, _) = project::compile_for(
        &host,
        &mut sources,
        None,
        &[root_path],
        None,
        Some(&target),
        None,
    );
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {diags:?}"
    );
    let mut roots = Vec::new();
    for module in &comp.modules {
        for export in &module.interface.exports {
            if export.entity.namespace == Namespace::Value
                && export.entity.module == module.name
                && matches!(export.decl, Decl::Let)
            {
                roots.push(Name::new(&module.name, &export.entity.name));
            }
        }
    }
    let lowered = lower_compilation(&comp, &roots, false).expect("lower");
    let interfaces: Vec<Interface> = comp
        .modules
        .iter()
        .map(|m| m.interface.as_ref().clone())
        .collect();
    let declarations: Vec<&Interface> = comp
        .modules
        .iter()
        .map(|m| m.declarations.as_ref())
        .collect();
    build_static_image(lowered.program, interfaces, None, lowered.root)
        .and_then(|img| img.with_declaration_foreign_schemes(&declarations))
        .expect("build image")
        .encode()
        .expect("encode image")
}

fn find_or_build_staticlib(scratch: &Path) -> PathBuf {
    let exe = env::current_exe().expect("current_exe");
    for ancestor in exe.ancestors() {
        let candidate = ancestor.join("libflick_vm_c.a");
        if candidate.is_file() {
            return candidate;
        }
    }
    let target_dir = scratch.join("cargo-target");
    let status = Command::new(env!("CARGO"))
        .args(["build", "-p", "flick-vm-c", "--lib"])
        .env("CARGO_TARGET_DIR", &target_dir)
        .env("CARGO_BUILD_JOBS", "8")
        .status()
        .expect("invoke cargo build for libflick_vm_c.a");
    assert!(status.success(), "cargo build -p flick-vm-c --lib failed");
    let built = target_dir.join("debug/libflick_vm_c.a");
    assert!(built.is_file(), "expected staticlib at {}", built.display());
    built
}

const C99_HARNESS: &str = include_str!("c99_harness.c");

#[test]
fn strict_c99_end_to_end_abi_test() {
    let scratch = env::temp_dir().join(format!("flick_vm_c_abi_test_{}", process::id()));
    let _ = fs::remove_dir_all(&scratch);
    fs::create_dir_all(&scratch).expect("create scratch dir");

    let image_bytes = compile_c_test_image();
    let image_path = scratch.join("game_score.fvm");
    fs::write(&image_path, &image_bytes).expect("write image");

    let c_src_path = scratch.join("abi_test.c");
    fs::write(&c_src_path, C99_HARNESS).expect("write C99 test");

    let staticlib = find_or_build_staticlib(&scratch);
    let include_dir = crate_dir().join("include");
    let bin_path = scratch.join("abi_test_bin");

    let mut cc = Command::new("cc");
    cc.args(["-std=c99", "-Wall", "-Wextra", "-Werror", "-I"])
        .arg(&include_dir)
        .arg(&c_src_path)
        .arg(&staticlib)
        .arg("-o")
        .arg(&bin_path)
        .args(["-lpthread", "-ldl", "-lm"]);
    let compile = cc.output().expect("run cc");
    assert!(
        compile.status.success(),
        "C99 compile failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&compile.stdout),
        String::from_utf8_lossy(&compile.stderr),
    );

    let run = Command::new(&bin_path)
        .arg(&image_path)
        .output()
        .expect("run compiled C99 test");
    let _ = fs::remove_dir_all(&scratch);
    assert!(
        run.status.success(),
        "C99 ABI test binary failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr),
    );
}
