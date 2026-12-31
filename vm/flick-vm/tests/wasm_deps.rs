//! Verifies that `flick-vm` and `flick-vm-wasm` built for
//! `wasm32-unknown-unknown` pull in zero OS-only or native-codegen runtime
//! dependencies (`tokio`, `hyper`, `wasmtime`, `wasmparser`, `libffi`,
//! `rustix`, `mio`, `memmap2`). Pure-Rust `wasm-encoder` (`default-features = false`)
//! is permitted on `wasm32` so browser native regions emit core Wasm bytes.

#![cfg(not(target_arch = "wasm32"))]

use std::collections::BTreeSet;
use std::env;
use std::path::Path;
use std::process::Command;

const FORBIDDEN_WASM_DEPS: &[&str] = &[
    "tokio",
    "hyper",
    "wasmtime",
    "wasmparser",
    "libffi",
    "rustix",
    "mio",
    "memmap2",
    "flick-vm-host",
    "flick-vm-map",
];

const NATIVE_GRAPHICS: &[&str] = &[
    "wgpu",
    "wgpu-core",
    "wgpu-hal",
    "winit",
    "naga",
    "ash",
    "wayland-client",
    "x11rb",
    "sdl2",
    "glutin",
];

fn collect_runtime_deps(package: &str, extra_args: &[&str]) -> BTreeSet<String> {
    let cargo = env::var("CARGO").unwrap_or_else(|_| "cargo".to_owned());
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../Cargo.toml");
    let output = Command::new(cargo)
        .args(["tree", "--manifest-path"])
        .arg(&manifest)
        .args([
            "-p", package, "-e", "normal", "--prefix", "none", "--format", "{p}",
        ])
        .args(extra_args)
        .output()
        .expect("run cargo tree");
    assert!(
        output.status.success(),
        "cargo tree failed for {package} ({extra_args:?}): {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter_map(|line| line.split_whitespace().next())
        .map(str::to_owned)
        .collect()
}

#[test]
fn wasm32_dependency_graph_contains_no_os_runtime_crates() {
    for (package, label, extra) in [
        ("flick-vm-core", "default features", &[][..]),
        (
            "flick-vm-core",
            "record-shapes",
            &["--features", "record-shapes"][..],
        ),
        ("flick-vm-stdlib", "default features", &[][..]),
        ("flick-vm-kernel", "default features", &[][..]),
        (
            "flick-vm-kernel",
            "record-shapes",
            &["--features", "record-shapes"][..],
        ),
        ("flick-vm-reference", "default features", &[][..]),
        ("flick-vm-engine", "default features", &[][..]),
        (
            "flick-vm-engine",
            "wasm-region-emit,record-shapes",
            &["--features", "wasm-region-emit,record-shapes"][..],
        ),
        ("flick-vm", "default features", &[][..]),
        (
            "flick-vm",
            "--no-default-features",
            &["--no-default-features"][..],
        ),
        ("flick-vm-wasm", "default features", &[][..]),
    ] {
        let args = [&["--target", "wasm32-unknown-unknown"][..], extra].concat();
        let deps = collect_runtime_deps(package, &args);
        assert!(
            deps.contains(package),
            "expected {package} in resolved dependency graph ({label})"
        );
        for &forbidden in FORBIDDEN_WASM_DEPS.iter().chain(NATIVE_GRAPHICS) {
            assert!(
                !deps.contains(forbidden),
                "forbidden OS crate `{forbidden}` found in {package} wasm32 dependency graph ({label}): {deps:?}"
            );
        }
    }
}

#[test]
fn server_has_no_graphics_or_window_stack() {
    let deps = collect_runtime_deps(
        "flick-vm",
        &["--no-default-features", "--features", "dist-server"],
    );
    assert!(deps.contains("flick-vm-host"));
    for &name in NATIVE_GRAPHICS {
        assert!(
            !deps.contains(name),
            "server unexpectedly depends on {name}"
        );
    }
}

#[test]
fn mobile_embedding_uses_no_desktop_services_or_native_codegen() {
    for target in [
        "aarch64-apple-ios",
        "aarch64-apple-ios-sim",
        "aarch64-linux-android",
    ] {
        let deps = collect_runtime_deps(
            "flick-vm-c",
            &[
                "--target",
                target,
                "--no-default-features",
                "--features",
                "dist-mobile",
            ],
        );
        assert!(deps.contains("flick-vm"));
        for &name in FORBIDDEN_WASM_DEPS.iter().chain(NATIVE_GRAPHICS) {
            assert!(
                !deps.contains(name),
                "{target} unexpectedly depends on {name}"
            );
        }
    }
}

#[test]
fn graphics_and_window_stacks_are_feature_scoped() {
    for feature in ["graphics", "dist-client", "dist-dev"] {
        let deps = collect_runtime_deps(
            "flick-vm",
            &["--no-default-features", "--features", feature],
        );
        assert!(deps.contains("wgpu"), "{feature} needs graphics");
        assert_eq!(deps.contains("winit"), feature != "graphics", "{feature}");
    }
}
