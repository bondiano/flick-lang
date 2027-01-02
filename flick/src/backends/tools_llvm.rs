//! Host tool adapters for the pinned LLVM/Clang/LLD native and wasm32 build pipeline (`#492`),
//! session-scoped verified tool checks, and LLVM step inspection helpers (`#2557`).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
#[cfg(test)]
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::{fs, io};

use flick_backend::{ArtifactKind, InputRef, Toolchain, ToolchainStep};
use sha2::{Digest, Sha256};

use super::super::stamps;
use super::{Adapter, Tool, no_launch_args, spawn_command};

/// Environment variables `clang` may inherit from the host so it can locate the
/// platform CRT, sysroot, and linker without granting arbitrary environment access.
const CLANG_INHERIT: &[&str] = &[
    "SDKROOT",
    "DEVELOPER_DIR",
    "LIBRARY_PATH",
    "CPATH",
    "C_INCLUDE_PATH",
    "NIX_CFLAGS_COMPILE",
    "NIX_LDFLAGS",
    "NIX_CC_WRAPPER_TARGET_HOST_x86_64_unknown_linux_gnu",
    "NIX_CC_WRAPPER_TARGET_HOST_aarch64_unknown_linux_gnu",
    "NIX_BINTOOLS_WRAPPER_TARGET_HOST_x86_64_unknown_linux_gnu",
    "NIX_BINTOOLS_WRAPPER_TARGET_HOST_aarch64_unknown_linux_gnu",
    "NIX_HARDENING_ENABLE",
    "NIX_ENFORCE_NO_NATIVE",
    "NIX_DONT_SET_RPATH",
];

pub(super) const LLVM_ADAPTERS: &[Adapter] = &[
    Adapter {
        id: "opt",
        version: &["--version"],
        version_on_stderr: false,
        parse: parse_llvm_tool_version,
        inherit: &[],
        settable: &[],
        launch_settable: &[],
        validate_launch_args: no_launch_args,
        fixed: &[],
    },
    Adapter {
        id: "llc",
        version: &["--version"],
        version_on_stderr: false,
        parse: parse_llvm_tool_version,
        inherit: &[],
        settable: &[],
        launch_settable: &[],
        validate_launch_args: no_launch_args,
        fixed: &[],
    },
    Adapter {
        id: "clang",
        version: &["--version"],
        version_on_stderr: false,
        parse: parse_clang_version,
        inherit: CLANG_INHERIT,
        // Debug (-O0) C99 builds under NixOS clang-wrapper may clear fortify
        // hardening to avoid _FORTIFY_SOURCE warnings with -Werror.
        settable: &["NIX_HARDENING_ENABLE"],
        launch_settable: &[],
        validate_launch_args: no_launch_args,
        fixed: &[],
    },
    Adapter {
        id: "wasm-ld",
        version: &["--version"],
        version_on_stderr: false,
        parse: parse_lld_version,
        inherit: &[],
        settable: &[],
        launch_settable: &[],
        validate_launch_args: no_launch_args,
        fixed: &[],
    },
    Adapter {
        id: "llvm-ar",
        version: &["--version"],
        version_on_stderr: false,
        parse: parse_llvm_tool_version,
        inherit: &[],
        settable: &[],
        launch_settable: &[],
        validate_launch_args: no_launch_args,
        fixed: &[],
    },
    Adapter {
        id: "llvm-profdata",
        version: &["--version"],
        version_on_stderr: false,
        parse: parse_llvm_tool_version,
        inherit: &[],
        settable: &[],
        launch_settable: &[],
        validate_launch_args: no_launch_args,
        fixed: &[],
    },
];

/// Parses `opt --version`, `llc --version`, and `llvm-ar --version`:
/// searches lines for `"LLVM version <x.y.z>"`.
pub(super) fn parse_llvm_tool_version(out: &str) -> Option<String> {
    out.lines().find_map(|line| {
        let (_, rest) = line.split_once("LLVM version ")?;
        extract_semver_prefix(rest)
    })
}

/// Parses `clang --version` across upstream, Ubuntu, and Apple Clang banners:
/// searches the first line for `"clang version <x.y.z>"`.
pub(super) fn parse_clang_version(out: &str) -> Option<String> {
    let first = out.lines().next()?;
    let (_, rest) = first.split_once("clang version ")?;
    extract_semver_prefix(rest)
}

/// Parses `wasm-ld --version` (e.g. `"LLD 23.1.3"` or `"LLD 23.1.3 (compatible with GNU linkers)"`).
pub(super) fn parse_lld_version(out: &str) -> Option<String> {
    out.lines().find_map(|line| {
        let rest = line.trim_start().strip_prefix("LLD ")?;
        extract_semver_prefix(rest)
    })
}

/// Extracts a leading `major.minor.patch` numeric triple, ignoring trailing distro/git suffixes.
fn extract_semver_prefix(rest: &str) -> Option<String> {
    let token = rest.split_whitespace().next()?;
    let numeric_prefix: String = token
        .chars()
        .take_while(|c| c.is_ascii_digit() || *c == '.')
        .collect();
    let mut parts = numeric_prefix.split('.');
    let major = parts.next().filter(|p| !p.is_empty())?;
    let minor = parts.next().filter(|p| !p.is_empty())?;
    let patch = parts.next().filter(|p| !p.is_empty())?;
    if parts.next().is_some() {
        return None;
    }
    Some(format!("{major}.{minor}.{patch}"))
}

/// Last verified canonical path and settled file stamp (`size:mtime_ns:inode[:ctime_ns]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct LiveStamp {
    pub(super) canonical: PathBuf,
    pub(super) stamp: String,
}

/// Structured tool verification failure so callers map missing vs mismatched pins accurately.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum RecheckError {
    Missing(String),
    Mismatch(String),
}

impl RecheckError {
    pub(crate) fn is_missing(&self) -> bool {
        matches!(self, Self::Missing(_))
    }

    pub(crate) fn into_message(self) -> String {
        match self {
            Self::Missing(msg) | Self::Mismatch(msg) => msg,
        }
    }

    pub(super) fn from_io(err: &io::Error, id: &str) -> Self {
        if err.kind() == io::ErrorKind::NotFound {
            Self::Missing(format!("cannot find `{id}`: {err}"))
        } else {
            Self::Mismatch(err.to_string())
        }
    }
}

/// Computes the settled live file stamp (`size:mtime_ns:inode` + Unix `ctime_ns`).
/// Returns `None` when the file was modified too recently to be settled.
pub(super) fn live_stamp(meta: &fs::Metadata) -> Option<String> {
    let base = stamps::of(meta)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        Some(format!("{base}:{}:{}", meta.ctime(), meta.ctime_nsec()))
    }
    #[cfg(not(unix))]
    {
        Some(base)
    }
}

pub(super) fn sha256_file(path: &Path, id: &str) -> Result<String, RecheckError> {
    let mut file = fs::File::open(path).map_err(|e| RecheckError::from_io(&e, id))?;
    let mut hash = Sha256::new();
    io::copy(&mut file, &mut hash).map_err(|e| RecheckError::from_io(&e, id))?;
    Ok(format!("{:x}", hash.finalize()))
}

pub(super) fn stamp_key(id: &str, canonical: &Path, invocation: &Path) -> String {
    format!("{id} {} {}", canonical.display(), invocation.display())
}

pub(super) fn query_version(
    invocation: &Path,
    adapter: &'static Adapter,
) -> Result<String, String> {
    let mut query = spawn_command(invocation);
    query.args(adapter.version);
    for &(name, value) in adapter.fixed {
        query.env(name, value);
    }
    let output = query.output().map_err(|e| e.to_string())?;
    let mut printed = output.stdout;
    if adapter.version_on_stderr {
        printed.extend_from_slice(&output.stderr);
    }
    (output.status.success())
        .then(|| String::from_utf8(printed).ok())
        .flatten()
        .and_then(|out| (adapter.parse)(&out))
        .ok_or_else(|| format!("cannot query the version of `{}`", adapter.id))
}

/// Session-scoped verified recheck using settled live stamps (`size:mtime_ns:inode[:ctime_ns]`)
/// with full SHA-256 verification on first use or any metadata change, failing closed before
/// spawning if the binary is missing, modified, or mismatches its pin.
pub(super) fn recheck_tool(tool: &Tool) -> Result<Tool, RecheckError> {
    let differs = || {
        RecheckError::Mismatch(format!(
            "`{}` differs from its pinned version and digest",
            tool.adapter.id
        ))
    };
    let canonical = fs::canonicalize(&tool.invocation)
        .map_err(|e| RecheckError::from_io(&e, tool.adapter.id))?;
    let meta = fs::metadata(&canonical).map_err(|e| RecheckError::from_io(&e, tool.adapter.id))?;
    let live = live_stamp(&meta);

    let mut verified = tool
        .verified
        .lock()
        .expect("tool verification lock poisoned");
    if let Some(ref stamp) = live
        && verified
            .as_ref()
            .is_some_and(|v| v.canonical == canonical && v.stamp == *stamp)
    {
        return Ok(clone_tool_state(tool, canonical, true, verified.clone()));
    }

    // Clear any prior stamp before re-verifying so failures always stay fail-closed.
    *verified = None;
    #[cfg(test)]
    tool.recheck_hashes.fetch_add(1, Ordering::Relaxed);
    let digest = sha256_file(&canonical, tool.adapter.id)?;
    if digest != tool.pin.sha256 {
        return Err(differs());
    }

    let disk_stamp = stamps::of(&meta);
    let key = stamp_key(tool.adapter.id, &canonical, &tool.invocation);
    let disk_verified = disk_stamp
        .as_deref()
        .and_then(|s| stamps::recall("tool", &key, s))
        .is_some_and(|kept| kept == format!("{}\n{}", tool.pin.sha256, tool.pin.version));
    if !(canonical == tool.path && (tool.version_verified || disk_verified)) {
        #[cfg(test)]
        tool.recheck_versions.fetch_add(1, Ordering::Relaxed);
        let version =
            query_version(&tool.invocation, tool.adapter).map_err(RecheckError::Mismatch)?;
        if version != tool.pin.version {
            return Err(differs());
        }
        if let Some(stamp) = disk_stamp {
            let value = format!("{}\n{}", tool.pin.sha256, tool.pin.version);
            stamps::remember("tool", &key, &stamp, &value);
        }
    }

    let next = live.map(|stamp| LiveStamp {
        canonical: canonical.clone(),
        stamp,
    });
    (*verified).clone_from(&next);
    Ok(clone_tool_state(tool, canonical, true, next))
}

pub(super) fn clone_session_handle(tool: &Tool) -> Tool {
    let verified = tool
        .verified
        .lock()
        .expect("tool verification lock poisoned")
        .clone();
    clone_tool_state(tool, tool.path.clone(), tool.version_verified, verified)
}

fn clone_tool_state(
    tool: &Tool,
    canonical: PathBuf,
    version_verified: bool,
    verified: Option<LiveStamp>,
) -> Tool {
    Tool {
        pin: tool.pin.clone(),
        path: canonical,
        invocation: tool.invocation.clone(),
        adapter: tool.adapter,
        version_verified,
        verified: Mutex::new(verified),
        #[cfg(test)]
        recheck_hashes: AtomicUsize::new(0),
        #[cfg(test)]
        recheck_versions: AtomicUsize::new(0),
    }
}

/// Session-scoped tool verification table shared across all worker threads of a build.
///
/// Each pinned executable is SHA-256 verified at least once on first use in the session
/// (or immediately upon any canonical-path, size, mtime, inode, or ctime change), and
/// subsequent steps in the build reuse the verified live stamp via a single `stat` check.
pub(crate) struct ToolSession {
    tools: BTreeMap<(String, String, String), Arc<Tool>>,
}

impl ToolSession {
    pub(crate) fn new(tools: &[Tool]) -> Self {
        let mut map = BTreeMap::new();
        for tool in tools {
            let key = pin_key(&tool.pin);
            map.insert(key, Arc::new(clone_session_handle(tool)));
        }
        Self { tools: map }
    }

    /// Verifies `pin` against the session cache and live filesystem metadata, failing closed
    /// before spawning if the binary is missing, changed, or mismatches its pin.
    pub(crate) fn verify(&self, pin: &Toolchain) -> Result<Tool, RecheckError> {
        let Some(tool) = self.tools.get(&pin_key(pin)) else {
            return Err(RecheckError::Missing(
                "the host resolved no such tool".to_owned(),
            ));
        };
        tool.recheck_detailed()
    }
}

fn pin_key(pin: &Toolchain) -> (String, String, String) {
    (pin.id.clone(), pin.version.clone(), pin.sha256.clone())
}

/// Whether `id` belongs to the pinned LLVM/Clang/LLD host pipeline.
pub(crate) fn is_llvm_tool(id: &str) -> bool {
    matches!(
        id,
        "opt" | "llc" | "clang" | "wasm-ld" | "llvm-ar" | "llvm-profdata"
    )
}

/// Whether a `clang` step compiles a single translation unit (`-c`) rather than linking.
pub(crate) fn is_compile_only_clang(args: &[String]) -> bool {
    args.iter().any(|a| a == "-c")
}

/// Whether linker arguments request `ThinLTO` or `FullLTO`.
pub(crate) fn is_lto_link(args: &[String]) -> bool {
    args.iter().any(|a| a.starts_with("-flto"))
}

/// Whether any argument contains a parent-directory segment (`..`), requiring execution
/// beside the output directory rather than in an isolated pool scratch workspace.
pub(crate) fn args_escape_workdir(args: &[String]) -> bool {
    args.iter().any(|a| a.contains(".."))
}

/// Extracts the maximum internal linker/ThinLTO thread count requested in `args`.
pub(crate) fn parse_linker_threads(args: &[String]) -> Option<usize> {
    let mut max_threads: Option<usize> = None;
    for arg in args {
        for prefix in [
            "-Wl,--thinlto-jobs=",
            "-Wl,--threads=",
            "--thinlto-jobs=",
            "--threads=",
            "-threads=",
        ] {
            if let Some(rest) = arg.strip_prefix(prefix)
                && let Ok(n) = rest.parse::<usize>()
                && n >= 1
            {
                max_threads = Some(max_threads.map_or(n, |cur| cur.max(n)));
            }
        }
    }
    max_threads
}

/// Rewritten arguments for fused piped `opt | llc` execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct FusedPipeArgs {
    pub(crate) opt_args: Vec<String>,
    pub(crate) llc_args: Vec<String>,
    pub(crate) bc_path: String,
}

/// Rewrites a hermetic `llvm-opt*` step to emit bitcode on stdout (`-o -`),
/// keeping the input `.ll` file path intact so diagnostics and `source_filename` stay identical.
pub(crate) fn rewrite_opt_stdout_args(step: &ToolchainStep) -> Option<Vec<String>> {
    if step.toolchain.id != "opt"
        || !(step.id == "llvm-opt" || step.id.starts_with("llvm-opt-"))
        || step.outputs.len() != 1
        || step.outputs[0].kind != ArtifactKind::Object
        || args_escape_workdir(&step.arguments)
        || step.arguments.iter().any(|a| a.starts_with("-print"))
    {
        return None;
    }
    let bc_path = step.outputs[0].path.as_str();
    let len = step.arguments.len();
    if len < 3 || step.arguments[len - 2] != "-o" || step.arguments[len - 1] != bc_path {
        return None;
    }
    if step.arguments[..len - 2].iter().any(|a| a == bc_path) {
        return None;
    }
    let mut rewritten = step.arguments.clone();
    "-".clone_into(&mut rewritten[len - 1]);
    Some(rewritten)
}

/// Rewrites a hermetic `llvm-llc*` step to read bitcode from stdin (`-`) and write
/// object bytes directly to stdout (`-o -`).
pub(crate) fn rewrite_llc_stdio_args(step: &ToolchainStep, bc_path: &str) -> Option<Vec<String>> {
    if step.toolchain.id != "llc"
        || !(step.id == "llvm-llc" || step.id.starts_with("llvm-llc-"))
        || step.inputs.len() != 1
        || step.outputs.len() != 1
        || step.outputs[0].kind != ArtifactKind::Object
        || args_escape_workdir(&step.arguments)
    {
        return None;
    }
    let obj_path = step.outputs[0].path.as_str();
    let len = step.arguments.len();
    if len < 3
        || step.arguments[len - 3] != bc_path
        || step.arguments[len - 2] != "-o"
        || step.arguments[len - 1] != obj_path
    {
        return None;
    }
    if step.arguments[..len - 3]
        .iter()
        .any(|a| a == bc_path || a == obj_path)
    {
        return None;
    }
    let mut rewritten = step.arguments.clone();
    "-".clone_into(&mut rewritten[len - 3]);
    "-".clone_into(&mut rewritten[len - 1]);
    Some(rewritten)
}

/// Detects an eligible `llvm-opt*` -> `llvm-llc*` step pair for fused piped execution.
pub(crate) fn fusable_opt_llc(opt: &ToolchainStep, llc: &ToolchainStep) -> Option<FusedPipeArgs> {
    let matching_ids = (opt.id == "llvm-opt" && llc.id == "llvm-llc")
        || matches!(
            (
                opt.id.strip_prefix("llvm-opt-"),
                llc.id.strip_prefix("llvm-llc-")
            ),
            (Some(a), Some(b)) if a == b
        );
    if !matching_ids || opt.outputs.len() != 1 || llc.outputs.len() != 1 {
        return None;
    }
    let bc_out = &opt.outputs[0];
    if llc.dependencies.len() != 1 || llc.dependencies[0] != opt.id {
        return None;
    }
    if llc.inputs.len() != 1 || llc.inputs[0] != InputRef::Artifact(bc_out.id.clone()) {
        return None;
    }
    let opt_args = rewrite_opt_stdout_args(opt)?;
    let llc_args = rewrite_llc_stdio_args(llc, &bc_out.path)?;
    Some(FusedPipeArgs {
        opt_args,
        llc_args,
        bc_path: bc_out.path.clone(),
    })
}
