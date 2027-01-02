//! Verified target-specific minimal C99 runtime static archives (`#2551`).
//!
//! Prebuilds deterministic static archives (`libflick_rt.a`) per native target
//! and freestanding `wasm32` profile, bound by cryptographic hash to compiler
//! version, runtime ABI, target triple, optimization/LTO/debug flags, embedded
//! C99 runtime sources, and host `clang` identity. Any mismatch or corruption
//! is refused cleanly so builds fall back to compiling embedded C99 sources.

#[cfg(feature = "wasm-backends")]
use std::collections::HashMap;
use std::num::NonZero;
use std::path::{Path, PathBuf};
use std::process::Command;
#[cfg(feature = "wasm-backends")]
use std::sync::OnceLock;
use std::sync::{Mutex, PoisonError};
use std::{env, fs, process, thread};

#[cfg(feature = "wasm-backends")]
use flick_core::project::store;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

#[cfg(feature = "wasm-backends")]
use crate::backends::stamps;
use crate::cache::verified;
use crate::{fetch, toolchain};

#[path = "runtime_archive_files.rs"]
mod runtime_archive_files;
#[cfg(test)]
#[path = "runtime_archive_tests.rs"]
mod tests;

use runtime_archive_files::{NATIVE_RUNTIME_UNITS, RUNTIME_HEADERS, WASM32_RUNTIME_UNITS};

const ARCHIVE_KIND: &str = "native-runtime-archive-v1";
#[cfg(any(feature = "wasm-backends", test))]
const ARCHIVE_LIMIT: usize = 32 << 20;
const SEED_DIR: &str = "runtime";
const AR_MAGIC: &[u8; 8] = b"!<arch>\n";

/// Resource input ID prefix recognized by `backends/native` (`steps.rs` / `wasm_steps.rs`).
#[cfg(feature = "wasm-backends")]
pub(crate) const RUNTIME_ARCHIVE_INPUT_PREFIX: &str = "runtime-archive/";

/// A file compiled with this says nothing of the folder it is compiled in:
/// each archive has a temporary one of its own.
const NO_FOLDER: &str = "-ffile-compilation-dir=.";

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
            NO_FOLDER,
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

#[cfg(feature = "wasm-backends")]
type ArchiveMemoryCache = Mutex<HashMap<String, (Vec<u8>, String)>>;

#[cfg(feature = "wasm-backends")]
fn memory_cache() -> &'static ArchiveMemoryCache {
    static CACHE: OnceLock<ArchiveMemoryCache> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

/// Loads a verified prebuilt runtime archive and its precomputed SHA-256 digest
/// from RAM cache, user cache, or release seed.
#[cfg(feature = "wasm-backends")]
pub(crate) fn load_verified_hashed(spec: &RuntimeArchiveSpec) -> Option<(Vec<u8>, String)> {
    let name = spec.storage_name();
    if let Some(hit) = memory_cache()
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .get(&name)
        .cloned()
    {
        return Some(hit);
    }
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
    if !valid_archive_bytes(&bytes) {
        return None;
    }
    let sha = flick_backend::sha256(&bytes);
    memory_cache()
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .insert(name, (bytes.clone(), sha.clone()));
    Some((bytes, sha))
}

/// Loads a verified runtime archive and its SHA-256 digest, or builds and
/// caches it once in `XDG_CACHE_HOME/flick/runtime-archives/` when host `clang`
/// and `llvm-ar` are available for the host native target (or freestanding `wasm32`).
#[cfg(feature = "wasm-backends")]
pub(crate) fn load_or_build_verified(spec: &RuntimeArchiveSpec) -> Option<(Vec<u8>, String)> {
    static HAS_LLVM_AR: OnceLock<bool> = OnceLock::new();
    if let Some(hit) = load_verified_hashed(spec) {
        return Some(hit);
    }
    let host_native_match = (cfg!(all(target_os = "linux", target_arch = "x86_64"))
        && spec.triple == "x86_64-unknown-linux-gnu")
        || (cfg!(all(target_os = "linux", target_arch = "aarch64"))
            && spec.triple == "aarch64-unknown-linux-gnu");
    if !spec.is_wasm && !host_native_match {
        return None;
    }
    let has_ar = *HAS_LLVM_AR.get_or_init(|| resolve_on_path(Path::new("llvm-ar")).is_some());
    if !has_ar {
        return None;
    }
    let cache_dir = store::cache_dir()?.join("runtime-archives");
    let bytes = build_archive(spec, Path::new("clang"), Path::new("llvm-ar")).ok()?;
    let sha = flick_backend::sha256(&bytes);
    let name = spec.storage_name();
    let _ = fs::create_dir_all(&cache_dir);
    let _ = verified::write(&cache_dir.join(&name), ARCHIVE_KIND, &name, bytes.clone());
    memory_cache()
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .insert(name, (bytes.clone(), sha.clone()));
    Some((bytes, sha))
}

#[cfg(feature = "wasm-backends")]
fn resolve_on_path(bin: &Path) -> Option<PathBuf> {
    if bin.components().count() > 1 || bin.is_absolute() {
        return fs::canonicalize(bin).ok();
    }
    let path_var = env::var_os("PATH")?;
    for dir in env::split_paths(&path_var) {
        let cand = dir.join(bin);
        if cand.is_file()
            && let Ok(canon) = fs::canonicalize(&cand)
        {
            return Some(canon);
        }
    }
    None
}

/// Detects the first-line `clang --version` string when `clang` is on PATH,
/// caching the probe by the binary's canonical path and settled file stamp.
pub(crate) fn host_clang_version(clang_path: &Path) -> Option<String> {
    #[cfg(feature = "wasm-backends")]
    let stamp_info = resolve_on_path(clang_path).and_then(|canon| {
        let meta = fs::metadata(&canon).ok()?;
        let stamp = stamps::of(&meta)?;
        Some((canon.to_string_lossy().into_owned(), stamp))
    });
    #[cfg(feature = "wasm-backends")]
    if let Some((canon, stamp)) = &stamp_info
        && let Some(cached) = stamps::recall("clang-version", canon, stamp)
    {
        return Some(cached);
    }
    let out = Command::new(clang_path).arg("--version").output().ok()?;
    if !out.status.success() {
        return None;
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let version = text.lines().next().map(|s| s.trim().to_owned())?;
    #[cfg(feature = "wasm-backends")]
    if let Some((canon, stamp)) = &stamp_info {
        stamps::remember("clang-version", canon, stamp, &version);
    }
    Some(version)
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

fn compile_runtime_unit(
    work: &Path,
    spec: &RuntimeArchiveSpec,
    clang: &Path,
    idx: usize,
    rel: &str,
) -> Result<PathBuf, String> {
    let obj = format!("rt_{idx}.o");
    let mut cmd = Command::new(clang);
    cmd.current_dir(work).env("NIX_HARDENING_ENABLE", "");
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
    cmd.args([NO_FOLDER, "-I", "runtime/include", "-c", rel, "-o", &obj]);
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
    Ok(work.join(obj))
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

    let workers = thread::available_parallelism()
        .map_or(4, NonZero::get)
        .clamp(1, 8)
        .min(units.len().max(1));
    let mut results: Vec<Option<Result<PathBuf, String>>> =
        (0..units.len()).map(|_| None).collect();
    if workers > 1 {
        let out_lock = Mutex::new(&mut results);
        thread::scope(|scope| {
            for w in 0..workers {
                let lock = &out_lock;
                scope.spawn(move || {
                    for idx in (w..units.len()).step_by(workers) {
                        let res = compile_runtime_unit(work, spec, clang, idx, units[idx].0);
                        lock.lock().unwrap_or_else(PoisonError::into_inner)[idx] = Some(res);
                    }
                });
            }
        });
    } else {
        for (idx, (rel, _)) in units.iter().enumerate() {
            results[idx] = Some(compile_runtime_unit(work, spec, clang, idx, rel));
        }
    }
    let mut objs = Vec::with_capacity(units.len());
    for entry in results {
        objs.push(entry.expect("every runtime unit compiled")?);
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
