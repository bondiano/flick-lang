//! Host tool adapters for the pinned LLVM/Clang/LLD native and wasm32 build pipeline (`#492`).

use super::{Adapter, no_launch_args};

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
