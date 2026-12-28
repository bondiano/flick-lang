//! Verified target-specific minimal C99 runtime static archives (`#2551`).
//!
//! Prebuilds deterministic static archives (`libflick_rt.a`) per native target
//! and freestanding `wasm32` profile, bound by cryptographic hash to compiler
//! version, runtime ABI, target triple, optimization/LTO/debug flags, embedded
//! C99 runtime sources, and host `clang` identity. Any mismatch or corruption
//! is refused cleanly so builds fall back to compiling embedded C99 sources.

use std::path::Path;
use std::process::Command;
use std::{env, fs, process};

#[cfg(feature = "wasm-backends")]
use flick_core::project::store;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::cache::verified;
use crate::{fetch, toolchain};

#[cfg(test)]
#[path = "runtime_archive_tests.rs"]
mod tests;

const ARCHIVE_KIND: &str = "native-runtime-archive-v1";
#[cfg(any(feature = "wasm-backends", test))]
const ARCHIVE_LIMIT: usize = 32 << 20;
const SEED_DIR: &str = "runtime";
const AR_MAGIC: &[u8; 8] = b"!<arch>\n";

/// Resource input ID prefix recognized by `backends/native` (`steps.rs` / `wasm_steps.rs`).
#[cfg(feature = "wasm-backends")]
pub(crate) const RUNTIME_ARCHIVE_INPUT_PREFIX: &str = "runtime-archive/";

/// Embedded C99 runtime headers shared across all native and wasm32 archives.
const RUNTIME_HEADERS: &[(&str, &str)] = &[
    (
        "runtime/include/flick_native.h",
        include_str!("../../../backends/native/runtime/include/flick_native.h"),
    ),
    (
        "runtime/include/flick_native_cps.h",
        include_str!("../../../backends/native/runtime/include/flick_native_cps.h"),
    ),
    (
        "runtime/include/flick_native_boundary.h",
        include_str!("../../../backends/native/runtime/include/flick_native_boundary.h"),
    ),
    (
        "runtime/include/flick_native_posix.h",
        include_str!("../../../backends/native/runtime/include/flick_native_posix.h"),
    ),
    (
        "runtime/include/flick_wasm_cabi.h",
        include_str!("../../../backends/native/runtime/include/flick_wasm_cabi.h"),
    ),
    (
        "runtime/include/flick_native_collections.h",
        include_str!("../../../backends/native/runtime/include/flick_native_collections.h"),
    ),
    (
        "runtime/include/collections_hamt_internal.h",
        include_str!("../../../backends/native/runtime/include/collections_hamt_internal.h"),
    ),
    (
        "runtime/include/flick_native_arena.h",
        include_str!("../../../backends/native/runtime/include/flick_native_arena.h"),
    ),
    (
        "runtime/include/flick_native_par.h",
        include_str!("../../../backends/native/runtime/include/flick_native_par.h"),
    ),
    (
        "runtime/include/flick_par_internal.h",
        include_str!("../../../backends/native/runtime/include/flick_par_internal.h"),
    ),
];

/// Native host C99 runtime units packed as separate `.o` members in `libflick_rt.a`
/// so the linker extracts only referenced slices.
const NATIVE_RUNTIME_UNITS: &[(&str, &str)] = &[
    (
        "runtime/src/rc.c",
        include_str!("../../../backends/native/runtime/src/rc.c"),
    ),
    (
        "runtime/src/string_utf16.c",
        include_str!("../../../backends/native/runtime/src/string_utf16.c"),
    ),
    (
        "runtime/src/array.c",
        include_str!("../../../backends/native/runtime/src/array.c"),
    ),
    (
        "runtime/src/bytes.c",
        include_str!("../../../backends/native/runtime/src/bytes.c"),
    ),
    (
        "runtime/src/cps_frame.c",
        include_str!("../../../backends/native/runtime/src/cps_frame.c"),
    ),
    (
        "runtime/src/effects.c",
        include_str!("../../../backends/native/runtime/src/effects.c"),
    ),
    (
        "runtime/src/arena.c",
        include_str!("../../../backends/native/runtime/src/arena.c"),
    ),
    (
        "runtime/src/numeric.c",
        include_str!("../../../backends/native/runtime/src/numeric.c"),
    ),
    (
        "runtime/src/boundary.c",
        include_str!("../../../backends/native/runtime/src/boundary.c"),
    ),
    (
        "runtime/src/host_posix.c",
        include_str!("../../../backends/native/runtime/src/host_posix.c"),
    ),
    (
        "runtime/src/collections_common.c",
        include_str!("../../../backends/native/runtime/src/collections_common.c"),
    ),
    (
        "runtime/src/collections.c",
        include_str!("../../../backends/native/runtime/src/collections.c"),
    ),
    (
        "runtime/src/collections_hamt_remove.c",
        include_str!("../../../backends/native/runtime/src/collections_hamt_remove.c"),
    ),
    (
        "runtime/src/collections_trie.c",
        include_str!("../../../backends/native/runtime/src/collections_trie.c"),
    ),
    (
        "runtime/src/collections_hashring.c",
        include_str!("../../../backends/native/runtime/src/collections_hashring.c"),
    ),
    (
        "runtime/src/bump_arena.c",
        include_str!("../../../backends/native/runtime/src/bump_arena.c"),
    ),
    (
        "runtime/src/par_scope.c",
        include_str!("../../../backends/native/runtime/src/par_scope.c"),
    ),
    (
        "runtime/src/par_stream.c",
        include_str!("../../../backends/native/runtime/src/par_stream.c"),
    ),
];

/// Freestanding `wasm32` C99 runtime units (zero libc/WASI imports).
const WASM32_RUNTIME_UNITS: &[(&str, &str)] = &[
    (
        "runtime/src/rc.c",
        include_str!("../../../backends/native/runtime/src/rc.c"),
    ),
    (
        "runtime/src/string_utf16.c",
        include_str!("../../../backends/native/runtime/src/string_utf16.c"),
    ),
    (
        "runtime/src/array.c",
        include_str!("../../../backends/native/runtime/src/array.c"),
    ),
    (
        "runtime/src/bytes.c",
        include_str!("../../../backends/native/runtime/src/bytes.c"),
    ),
    (
        "runtime/src/cps_frame.c",
        include_str!("../../../backends/native/runtime/src/cps_frame.c"),
    ),
    (
        "runtime/src/numeric.c",
        include_str!("../../../backends/native/runtime/src/numeric.c"),
    ),
    (
        "runtime/src/boundary.c",
        include_str!("../../../backends/native/runtime/src/boundary.c"),
    ),
    (
        "runtime/src/wasm_cabi.c",
        include_str!("../../../backends/native/runtime/src/wasm_cabi.c"),
    ),
    (
        "runtime/src/collections_common.c",
        include_str!("../../../backends/native/runtime/src/collections_common.c"),
    ),
    (
        "runtime/src/collections.c",
        include_str!("../../../backends/native/runtime/src/collections.c"),
    ),
    (
        "runtime/src/collections_hamt_remove.c",
        include_str!("../../../backends/native/runtime/src/collections_hamt_remove.c"),
    ),
    (
        "runtime/src/collections_trie.c",
        include_str!("../../../backends/native/runtime/src/collections_trie.c"),
    ),
    (
        "runtime/src/collections_hashring.c",
        include_str!("../../../backends/native/runtime/src/collections_hashring.c"),
    ),
    (
        "runtime/src/bump_arena.c",
        include_str!("../../../backends/native/runtime/src/bump_arena.c"),
    ),
];

/// Full binding key for one prebuilt minimal C99 runtime archive.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct RuntimeArchiveSpec {
    pub triple: String,
    pub clang_opt: String,
    pub lto: String,
    pub debug_info: String,
    pub is_wasm: bool,
    pub clang_version: String,
}

impl RuntimeArchiveSpec {
    /// Guest-verified digest shared with `backends/native/src/runtime_assets.rs`
    /// (independent of local cache directory paths).
    pub(crate) fn guest_key(&self) -> String {
        let mut h = Sha256::new();
        h.update(ARCHIVE_KIND.as_bytes());
        for field in [
            self.triple.as_str(),
            self.clang_opt.as_str(),
            self.lto.as_str(),
            self.debug_info.as_str(),
            if self.is_wasm { "wasm32" } else { "native" },
        ] {
            h.update((field.len() as u64).to_le_bytes());
            h.update(field.as_bytes());
        }
        for (path, body) in RUNTIME_HEADERS.iter().chain(if self.is_wasm {
            WASM32_RUNTIME_UNITS
        } else {
            NATIVE_RUNTIME_UNITS
        }) {
            h.update((path.len() as u64).to_le_bytes());
            h.update(path.as_bytes());
            h.update((body.len() as u64).to_le_bytes());
            h.update(body.as_bytes());
        }
        fetch::hex(&h.finalize())
    }

    /// Host cache/seed filename action key binding compiler + clang identity + guest key.
    pub(crate) fn storage_name(&self) -> String {
        let mut h = Sha256::new();
        h.update(ARCHIVE_KIND.as_bytes());
        for part in [
            toolchain::COMPILER,
            self.clang_version.as_str(),
            &self.guest_key(),
        ] {
            h.update((part.len() as u64).to_le_bytes());
            h.update(part.as_bytes());
        }
        format!("rt-{}-{}.a", self.triple, &fetch::hex(&h.finalize())[..24])
    }
}

/// Metadata recorded in `<seed>/runtime/manifest.json` for audit & install-size reporting.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct SeedRuntimeEntry {
    pub filename: String,
    pub triple: String,
    pub clang_opt: String,
    pub is_wasm: bool,
    pub bytes: usize,
    pub guest_key: String,
}

/// Verifies raw archive bytes start with standard `ar` magic.
fn valid_archive_bytes(bytes: &[u8]) -> bool {
    bytes.len() >= AR_MAGIC.len() && &bytes[..AR_MAGIC.len()] == AR_MAGIC
}

/// Loads a verified prebuilt runtime archive from user cache or release seed.
/// Returns `None` on absence, mismatch, or corruption (triggering source fallback).
#[cfg(feature = "wasm-backends")]
pub(crate) fn load_verified(spec: &RuntimeArchiveSpec) -> Option<Vec<u8>> {
    let name = spec.storage_name();
    let from_cache = store::cache_dir()
        .map(|d| d.join("runtime-archives").join(&name))
        .and_then(|p| verified::read(&p, ARCHIVE_KIND, &name, ARCHIVE_LIMIT));
    let bytes = from_cache.or_else(|| {
        fetch::seed::dirs().iter().find_map(|dir| {
            verified::read(
                &dir.join(SEED_DIR).join(&name),
                ARCHIVE_KIND,
                &name,
                ARCHIVE_LIMIT,
            )
        })
    })?;
    valid_archive_bytes(&bytes).then_some(bytes)
}

/// Detects the first-line `clang --version` string when `clang` is on PATH.
pub(crate) fn host_clang_version(clang_path: &Path) -> Option<String> {
    let out = Command::new(clang_path).arg("--version").output().ok()?;
    if !out.status.success() {
        return None;
    }
    let text = String::from_utf8_lossy(&out.stdout);
    text.lines().next().map(|s| s.trim().to_owned())
}

/// Builds a deterministic static archive `libflick_rt.a` for `spec` using
/// `clang` and `llvm-ar`.
pub(crate) fn build_archive(
    spec: &RuntimeArchiveSpec,
    clang: &Path,
    llvm_ar: &Path,
) -> Result<Vec<u8>, String> {
    let tmp = env::temp_dir().join(format!(
        "flick-rt-archive-{}-{}",
        process::id(),
        &spec.guest_key()[..12]
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).map_err(|e| format!("mkdir {}: {e}", tmp.display()))?;

    let result = build_archive_in(&tmp, spec, clang, llvm_ar);
    let _ = fs::remove_dir_all(&tmp);
    result
}

fn build_archive_in(
    work: &Path,
    spec: &RuntimeArchiveSpec,
    clang: &Path,
    llvm_ar: &Path,
) -> Result<Vec<u8>, String> {
    let units = if spec.is_wasm {
        WASM32_RUNTIME_UNITS
    } else {
        NATIVE_RUNTIME_UNITS
    };
    for (rel, content) in RUNTIME_HEADERS.iter().chain(units) {
        let dest = work.join(rel);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
        }
        fs::write(&dest, content).map_err(|e| format!("write {}: {e}", dest.display()))?;
    }

    let mut objs = Vec::with_capacity(units.len());
    for (idx, (rel, _)) in units.iter().enumerate() {
        let obj = work.join(format!("rt_{idx}.o"));
        let mut cmd = Command::new(clang);
        cmd.env("NIX_HARDENING_ENABLE", "");
        if spec.is_wasm {
            cmd.args([
                "--target=wasm32-unknown-unknown",
                "-std=c99",
                "-ffreestanding",
                "-fno-builtin",
                "-Wno-unused-command-line-argument",
                spec.clang_opt.as_str(),
            ]);
        } else {
            cmd.args([
                spec.clang_opt.as_str(),
                "-std=c99",
                "-fPIC",
                "-pthread",
                "-Wno-unused-command-line-argument",
            ]);
            match spec.debug_info.as_str() {
                "full" => {
                    cmd.arg("-g");
                }
                "line-tables" => {
                    cmd.arg("-gline-tables-only");
                }
                _ => {}
            }
            match spec.lto.as_str() {
                "thin" => {
                    cmd.arg("-flto=thin");
                }
                "full" => {
                    cmd.arg("-flto=full");
                }
                _ => {}
            }
        }
        cmd.args([
            "-I",
            &work.join("runtime/include").to_string_lossy(),
            "-c",
            &work.join(rel).to_string_lossy(),
            "-o",
            &obj.to_string_lossy(),
        ]);
        let status = cmd
            .output()
            .map_err(|e| format!("cannot invoke {}: {e}", clang.display()))?;
        if !status.status.success() {
            return Err(format!(
                "compiling `{rel}` for `{}` failed: {}",
                spec.triple,
                String::from_utf8_lossy(&status.stderr).trim()
            ));
        }
        objs.push(obj);
    }

    let archive_path = work.join("libflick_rt.a");
    let mut ar = Command::new(llvm_ar);
    ar.arg("rcsD").arg(&archive_path).args(&objs);
    let out = ar
        .output()
        .map_err(|e| format!("cannot invoke {}: {e}", llvm_ar.display()))?;
    if !out.status.success() {
        return Err(format!(
            "archiving runtime for `{}` failed: {}",
            spec.triple,
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let bytes =
        fs::read(&archive_path).map_err(|e| format!("read {}: {e}", archive_path.display()))?;
    if !valid_archive_bytes(&bytes) {
        return Err("produced archive is missing standard `!<arch>` header".into());
    }
    Ok(bytes)
}

/// Builds and seals the canonical minimal target runtime archives into `seed_dir/runtime/`
/// during `flick prepare-builtins --seed <dir>` when `clang` and `llvm-ar` are available.
pub(super) fn write_runtime_seed(seed_root: &Path) -> Result<Vec<SeedRuntimeEntry>, String> {
    let clang = Path::new("clang");
    let llvm_ar = Path::new("llvm-ar");
    let Some(clang_version) = host_clang_version(clang) else {
        return Ok(Vec::new());
    };
    if Command::new(llvm_ar)
        .arg("--version")
        .output()
        .is_err_and(|_| true)
    {
        return Ok(Vec::new());
    }

    let out_dir = seed_root.join(SEED_DIR);
    fs::create_dir_all(&out_dir).map_err(|e| format!("mkdir {}: {e}", out_dir.display()))?;

    let specs = [
        RuntimeArchiveSpec {
            triple: "x86_64-unknown-linux-gnu".into(),
            clang_opt: "-O0".into(),
            lto: "none".into(),
            debug_info: "full".into(),
            is_wasm: false,
            clang_version: clang_version.clone(),
        },
        RuntimeArchiveSpec {
            triple: "x86_64-unknown-linux-gnu".into(),
            clang_opt: "-O2".into(),
            lto: "none".into(),
            debug_info: "line-tables".into(),
            is_wasm: false,
            clang_version: clang_version.clone(),
        },
        RuntimeArchiveSpec {
            triple: "wasm32-unknown-unknown".into(),
            clang_opt: "-O0".into(),
            lto: "none".into(),
            debug_info: "none".into(),
            is_wasm: true,
            clang_version: clang_version.clone(),
        },
        RuntimeArchiveSpec {
            triple: "wasm32-unknown-unknown".into(),
            clang_opt: "-O2".into(),
            lto: "none".into(),
            debug_info: "none".into(),
            is_wasm: true,
            clang_version,
        },
    ];

    let mut manifest = Vec::new();
    for spec in &specs {
        let Ok(bytes) = build_archive(spec, clang, llvm_ar) else {
            continue;
        };
        let filename = spec.storage_name();
        let size = bytes.len();
        verified::write(&out_dir.join(&filename), ARCHIVE_KIND, &filename, bytes)
            .map_err(|e| format!("cannot write `{filename}`: {e}"))?;
        manifest.push(SeedRuntimeEntry {
            filename,
            triple: spec.triple.clone(),
            clang_opt: spec.clang_opt.clone(),
            is_wasm: spec.is_wasm,
            bytes: size,
            guest_key: spec.guest_key(),
        });
    }
    if !manifest.is_empty() {
        let json = serde_json::to_vec_pretty(&manifest)
            .map_err(|e| format!("serialize runtime manifest: {e}"))?;
        fs::write(out_dir.join("manifest.json"), json)
            .map_err(|e| format!("write runtime manifest: {e}"))?;
    }
    Ok(manifest)
}
