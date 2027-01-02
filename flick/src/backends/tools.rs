//! Host tools that build steps and launches run. A tool is found on `PATH`
//! and pinned by the digest and version of its executable; a step runs it
//! with a cleared environment that keeps only what its adapter names.

use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
#[cfg(test)]
use std::sync::atomic::{AtomicUsize, Ordering};
use std::{env, fs, io};

use flick_backend::{Launch, OptionValue, Toolchain, ToolchainStep};
use sha2::{Digest, Sha256};

use super::stamps;

#[path = "tools_llvm.rs"]
pub(super) mod llvm;

pub(crate) use llvm::{RecheckError, ToolSession};

/// What the host knows of one tool.
pub(super) struct Adapter {
    pub(super) id: &'static str,
    /// The arguments that print its version.
    pub(super) version: &'static [&'static str],
    /// Whether the version may be on stderr, after what stdout has: Lua
    /// 5.1 writes it there.
    pub(super) version_on_stderr: bool,
    pub(super) parse: fn(&str) -> Option<String>,
    /// Variables a step inherits from the environment of `flick`.
    pub(super) inherit: &'static [&'static str],
    /// Variables a step may set.
    pub(super) settable: &'static [&'static str],
    /// Variables a launch may set on this runtime.
    pub(super) launch_settable: &'static [&'static str],
    /// Runtime flags a launch may pass before its artifact.
    pub(super) validate_launch_args: fn(&[String]) -> Result<(), String>,
    /// Variables the host pins for this tool on every run, version query included.
    pub(super) fixed: &'static [(&'static str, &'static str)],
}

pub(super) fn no_launch_args(args: &[String]) -> Result<(), String> {
    match args.first() {
        Some(arg) => Err(format!("launch refuses runtime argument `{arg}`")),
        None => Ok(()),
    }
}

fn valid_node_import_specifier(spec: &str) -> bool {
    if spec.is_empty()
        || spec.starts_with(['/', '\\', '.', '-'])
        || spec.contains([':', '\\', '\0', '?', '#', '%'])
        || spec.contains("..")
        || spec.chars().any(|c| c.is_whitespace() || c.is_control())
    {
        return false;
    }
    let mut segments = spec.split('/');
    let Some(first) = segments.next() else {
        return false;
    };
    if let Some(scope) = first.strip_prefix('@') {
        if scope.is_empty() || scope.starts_with(['.', '-', '@']) {
            return false;
        }
        let Some(pkg) = segments.next() else {
            return false;
        };
        if pkg.is_empty() || pkg.starts_with(['.', '-']) {
            return false;
        }
    } else if first.is_empty() {
        return false;
    }
    segments.all(|seg| !seg.is_empty() && seg != ".")
}

fn validate_node_launch_args(args: &[String]) -> Result<(), String> {
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--enable-source-maps" => i += 1,
            "--import" => {
                let Some(spec) = args.get(i + 1) else {
                    return Err("`node` launch argument `--import` requires a specifier".into());
                };
                if !valid_node_import_specifier(spec) {
                    return Err(format!(
                        "`node` launch refuses `--import` specifier `{spec}`"
                    ));
                }
                i += 2;
            }
            other => {
                return Err(format!("`node` launch refuses runtime argument `{other}`"));
            }
        }
    }
    Ok(())
}

/// Variables every tool needs to find its home, caches and network proxy.
const COMMON: &[&str] = &[
    "PATH",
    "HOME",
    "USERPROFILE",
    "SYSTEMROOT",
    "LOCALAPPDATA",
    "APPDATA",
    "XDG_CACHE_HOME",
    "TMPDIR",
    "TEMP",
    "TMP",
    "HTTP_PROXY",
    "HTTPS_PROXY",
    "NO_PROXY",
    "SSL_CERT_FILE",
    "SSL_CERT_DIR",
];

const ADAPTERS: &[Adapter] = &[
    Adapter {
        id: "node",
        version: &["--version"],
        version_on_stderr: false,
        parse: |out| Some(out.trim().strip_prefix('v')?.to_owned()),
        inherit: &[],
        settable: &[],
        launch_settable: &["FLICK_DEVTOOLS"],
        validate_launch_args: validate_node_launch_args,
        fixed: &[],
    },
    Adapter {
        id: "wasmtime",
        version: &["--version"],
        version_on_stderr: false,
        parse: |out| {
            let version = out.strip_prefix("wasmtime ")?.split_whitespace().next()?;
            (semver::Version::parse(version).ok()?.major >= 50).then(|| version.to_owned())
        },
        inherit: &[],
        settable: &[],
        launch_settable: &[],
        validate_launch_args: no_launch_args,
        fixed: &[],
    },
    Adapter {
        id: "go",
        // `go --version` is no flag of `go`
        version: &["version"],
        version_on_stderr: false,
        parse: parse_go_version,
        inherit: &[
            "GOPATH",
            "GOCACHE",
            "GOMODCACHE",
            "GOPROXY",
            "GONOSUMDB",
            "GONOPROXY",
            "GOPRIVATE",
            "GOINSECURE",
        ],
        settable: &["GOFLAGS", "GOTOOLCHAIN", "CGO_ENABLED"],
        launch_settable: &[],
        validate_launch_args: no_launch_args,
        fixed: &[],
    },
    Adapter {
        id: "pnpm",
        version: &["--version"],
        version_on_stderr: false,
        parse: |out| {
            let version = out.trim();
            (!version.is_empty()).then(|| version.to_owned())
        },
        inherit: &[
            "PNPM_HOME",
            "NPM_CONFIG_REGISTRY",
            "NPM_CONFIG_STORE_DIR",
            "npm_config_registry",
            "npm_config_store_dir",
            "COREPACK_HOME",
            "NO_COLOR",
            "FORCE_COLOR",
        ],
        settable: &[],
        launch_settable: &[],
        validate_launch_args: no_launch_args,
        // Flick owns the version gate; even `pnpm --version` must not bootstrap or pin pnpm.
        fixed: &[
            ("npm_config_manage_package_manager_versions", "false"),
            ("PNPM_CONFIG_PM_ON_FAIL", "ignore"),
            ("COREPACK_ENABLE_PROJECT_SPEC", "0"),
            ("COREPACK_ENABLE_AUTO_PIN", "0"),
            ("COREPACK_ENABLE_NETWORK", "0"),
            ("COREPACK_DEFAULT_TO_LATEST", "0"),
        ],
    },
    // the interpreters `flick test` runs a Lua test build on
    Adapter {
        id: "lua",
        // `Lua 5.1.5  Copyright (C) 1994-2012 Lua.org, PUC-Rio`, on stderr
        version: &["-v"],
        version_on_stderr: true,
        parse: |out| semver_after(out, "Lua "),
        inherit: &[],
        settable: &[],
        launch_settable: &[],
        validate_launch_args: no_launch_args,
        fixed: &[],
    },
    Adapter {
        id: "luajit",
        // `LuaJIT 2.1.1785763465 -- Copyright (C) 2005-2026 Mike Pall.`
        version: &["-v"],
        version_on_stderr: false,
        parse: |out| semver_after(out, "LuaJIT "),
        inherit: &[],
        settable: &[],
        launch_settable: &[],
        validate_launch_args: no_launch_args,
        fixed: &[],
    },
];

/// Parses `go version` output into a `SemVer` string, preserving any `-X:...`
/// `GOEXPERIMENT` suffix as build metadata (`+X....`).
fn parse_go_version(out: &str) -> Option<String> {
    let raw = out.split_whitespace().nth(2)?.strip_prefix("go")?;
    let (base, experiment) = match raw.split_once("-X:") {
        Some((base, exp)) => (base, Some(exp)),
        None => (raw, None),
    };
    // Go before 1.21 names a first release `go1.20`
    let base = if base.matches('.').count() == 1 {
        format!("{base}.0")
    } else {
        base.to_owned()
    };
    match experiment {
        Some(exp) if !exp.is_empty() => {
            let exp = exp.replace([':', ','], ".");
            Some(format!("{base}+X.{exp}"))
        }
        _ => Some(base),
    }
}

/// The version `x.y.z` that follows `prefix` at the start of `out`.
fn semver_after(out: &str, prefix: &str) -> Option<String> {
    let version = out
        .trim_start()
        .strip_prefix(prefix)?
        .split_whitespace()
        .next()?;
    let parts: Vec<&str> = version.split('.').collect();
    (parts.len() == 3
        && parts
            .iter()
            .all(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit())))
    .then(|| version.to_owned())
}

fn all_adapters() -> impl Iterator<Item = &'static Adapter> {
    ADAPTERS.iter().chain(llvm::LLVM_ADAPTERS.iter())
}

fn adapter_by_id(id: &str) -> Option<&'static Adapter> {
    all_adapters().find(|a| a.id == id)
}

/// What the steps of the tool `id` take from the user's environment besides
/// where to find things: a step gives other outputs when it changes.
pub(crate) fn inherited(id: &str) -> Vec<(&'static str, Vec<u8>)> {
    let names = adapter_by_id(id).map_or(&[][..], |adapter| adapter.inherit);
    let set = |&name: &&'static str| Some((name, env::var_os(name)?.into_encoded_bytes()));
    let mut inherited: Vec<_> = names.iter().filter_map(set).collect();
    if id == "go"
        && let Some(settings) = go_settings().and_then(|path| fs::read(path).ok())
    {
        inherited.push(("go env -w", settings));
    }
    inherited
}

/// The file where `go env -w` keeps its settings, as a step finds it.
fn go_settings() -> Option<PathBuf> {
    let dir = if cfg!(windows) {
        PathBuf::from(env::var_os("APPDATA")?)
    } else if cfg!(target_os = "macos") {
        PathBuf::from(env::var_os("HOME")?).join("Library/Application Support")
    } else {
        PathBuf::from(env::var_os("HOME")?).join(".config")
    };
    Some(dir.join("go").join("env"))
}

pub(crate) struct Tool {
    pub pin: Toolchain,
    path: PathBuf,
    invocation: PathBuf,
    adapter: &'static Adapter,
    version_verified: bool,
    verified: Mutex<Option<llvm::LiveStamp>>,
    #[cfg(test)]
    recheck_hashes: AtomicUsize,
    #[cfg(test)]
    recheck_versions: AtomicUsize,
}

fn invocation_path(path: &Path, canonical: &Path) -> PathBuf {
    if path.file_name() == canonical.file_name() {
        return canonical.to_path_buf();
    }
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        env::current_dir().map_or_else(|_| path.to_path_buf(), |cwd| cwd.join(path))
    }
}

fn spawn_command(invocation: &Path) -> Command {
    Command::new(invocation)
}

impl Tool {
    /// The tool `id` first on `PATH`; with `expected`, only that exact pin.
    /// Its digest and version are taken from the store while `stat` says
    /// the executable is unchanged (see `stamps`).
    pub(crate) fn find(id: &str, expected: Option<&Toolchain>) -> Result<Self, String> {
        let paths = env::var_os("PATH").unwrap_or_default();
        Self::on_path(id, &paths, expected)
    }

    fn on_path(id: &str, paths: &OsStr, expected: Option<&Toolchain>) -> Result<Self, String> {
        let adapter = adapter_by_id(id)
            .ok_or_else(|| format!("the host has no adapter for the tool `{id}`"))?;
        let names: Vec<String> = if cfg!(windows) {
            vec![format!("{id}.exe"), format!("{id}.cmd")]
        } else {
            vec![id.to_owned()]
        };
        let path = env::split_paths(paths)
            .flat_map(|dir| names.iter().map(move |name| dir.join(name)))
            .find(|path| executable(path))
            .ok_or_else(|| format!("cannot find `{id}` on PATH"))?;
        Self::stamped(&path, adapter, expected)
    }

    /// [`Self::at`], remembered in the store under the executable's stamp.
    fn stamped(
        path: &Path,
        adapter: &'static Adapter,
        expected: Option<&Toolchain>,
    ) -> Result<Self, String> {
        let canonical = fs::canonicalize(path).map_err(|e| e.to_string())?;
        let invocation = invocation_path(path, &canonical);
        let key = format!(
            "{} {} {}",
            adapter.id,
            canonical.display(),
            invocation.display()
        );
        let stamp = fs::metadata(&canonical).ok().as_ref().and_then(stamps::of);
        let kept = (stamp.as_deref())
            .and_then(|stamp| stamps::recall("tool", &key, stamp))
            .and_then(|kept| {
                let (sha256, version) = kept.split_once('\n')?;
                Some(Toolchain {
                    id: adapter.id.into(),
                    version: version.to_owned(),
                    sha256: sha256.to_owned(),
                })
            });
        if let Some(pin) = kept {
            if expected.is_some_and(|expected| expected != &pin) {
                return Err(format!(
                    "`{}` differs from its pinned version and digest",
                    adapter.id
                ));
            }
            return Ok(Self {
                pin,
                path: canonical,
                invocation,
                adapter,
                version_verified: false,
                verified: Mutex::new(None),
                #[cfg(test)]
                recheck_hashes: AtomicUsize::new(0),
                #[cfg(test)]
                recheck_versions: AtomicUsize::new(0),
            });
        }
        let tool = Self::at(path, adapter, expected)?;
        if let Some(stamp) = stamp {
            let value = format!("{}\n{}", tool.pin.sha256, tool.pin.version);
            stamps::remember("tool", &key, &stamp, &value);
        }
        Ok(tool)
    }

    /// A candidate with another digest is refused before it ever runs.
    fn at(
        path: &Path,
        adapter: &'static Adapter,
        expected: Option<&Toolchain>,
    ) -> Result<Self, String> {
        let differs = || {
            format!(
                "`{}` differs from its pinned version and digest",
                adapter.id
            )
        };
        let canonical = fs::canonicalize(path).map_err(|e| e.to_string())?;
        let invocation = invocation_path(path, &canonical);
        let mut hash = Sha256::new();
        io::copy(
            &mut fs::File::open(&canonical).map_err(|e| e.to_string())?,
            &mut hash,
        )
        .map_err(|e| e.to_string())?;
        let digest = format!("{:x}", hash.finalize());
        if expected.is_some_and(|pin| pin.id != adapter.id || pin.sha256 != digest) {
            return Err(differs());
        }
        let version = llvm::query_version(&invocation, adapter)?;
        let verified = fs::metadata(&canonical)
            .ok()
            .as_ref()
            .and_then(llvm::live_stamp)
            .map(|stamp| llvm::LiveStamp {
                canonical: canonical.clone(),
                stamp,
            });
        let tool = Self {
            pin: Toolchain {
                id: adapter.id.into(),
                version,
                sha256: digest,
            },
            path: canonical,
            invocation,
            adapter,
            version_verified: true,
            verified: Mutex::new(verified),
            #[cfg(test)]
            recheck_hashes: AtomicUsize::new(0),
            #[cfg(test)]
            recheck_versions: AtomicUsize::new(0),
        };
        if expected.is_some_and(|expected| expected != &tool.pin) {
            return Err(differs());
        }
        Ok(tool)
    }

    /// The same tool, if its executable is unchanged since it was found.
    pub(crate) fn recheck(&self) -> Result<Self, String> {
        self.recheck_detailed().map_err(RecheckError::into_message)
    }

    /// Session-scoped verified recheck; fails closed on missing, changed, or mismatched binaries.
    pub(crate) fn recheck_detailed(&self) -> Result<Self, RecheckError> {
        llvm::recheck_tool(self)
    }

    #[cfg(test)]
    pub(crate) fn recheck_counts(&self) -> (usize, usize) {
        (
            self.recheck_hashes.load(Ordering::Relaxed),
            self.recheck_versions.load(Ordering::Relaxed),
        )
    }

    #[cfg(test)]
    pub(crate) fn at_path(id: &str, path: &Path) -> Result<Self, String> {
        let adapter = adapter_by_id(id).expect("an adapter");
        Self::at(path, adapter, None)
    }

    pub(crate) fn command(&self) -> Command {
        spawn_command(&self.invocation)
    }

    /// The tool as a build step runs it: in `dir`, with only the variables
    /// of its adapter.
    pub(crate) fn step(&self, dir: &Path) -> Command {
        let mut command = self.command();
        command.current_dir(dir).env_clear();
        for name in COMMON.iter().chain(self.adapter.inherit) {
            if let Some(value) = env::var_os(name) {
                command.env(name, value);
            }
        }
        for &(name, value) in self.adapter.fixed {
            command.env(name, value);
        }
        command
    }

    /// The tool as a client entry runner runs it: in `dir`, inheriting the
    /// caller's environment while keeping the adapter's fixed variables.
    pub(crate) fn client_command(&self, dir: &Path) -> Command {
        let mut command = self.command();
        command.current_dir(dir);
        for &(name, value) in self.adapter.fixed {
            command.env(name, value);
        }
        command
    }
}

/// The variables the steps of any tool may set.
pub(crate) fn settable() -> Vec<String> {
    all_adapters()
        .flat_map(|a| a.settable)
        .map(|&name| name.to_owned())
        .collect()
}

/// A step sets only the variables of its own tool's adapter.
pub(crate) fn authorize(step: &ToolchainStep) -> Result<(), String> {
    let adapter = adapter_by_id(&step.toolchain.id).ok_or_else(|| {
        format!(
            "the host has no adapter for the tool `{}`",
            step.toolchain.id
        )
    })?;
    match (step.environment.iter()).find(|v| !adapter.settable.contains(&v.key.as_str())) {
        Some(v) => Err(format!(
            "step `{}` sets `{}`, which `{}` does not take",
            step.id, v.key, adapter.id
        )),
        None => Ok(()),
    }
}

/// A launch passes only runtime arguments and environment variables approved
/// by its runtime's host adapter.
pub(crate) fn authorize_launch(launch: &Launch) -> Result<(), String> {
    authorize_launch_parts(
        launch.runtime.as_ref(),
        &launch.runtime_arguments,
        &launch.environment,
    )
}

pub(crate) fn authorize_launch_parts(
    runtime: Option<&Toolchain>,
    runtime_arguments: &[String],
    environment: &[OptionValue],
) -> Result<(), String> {
    let Some(runtime) = runtime else {
        if !runtime_arguments.is_empty() {
            return Err("launch without a runtime cannot pass runtime arguments".into());
        }
        if let Some(var) = environment.first() {
            return Err(format!(
                "launch without a runtime cannot set environment variable `{}`",
                var.key
            ));
        }
        return Ok(());
    };
    let adapter = adapter_by_id(&runtime.id)
        .ok_or_else(|| format!("the host has no adapter for the tool `{}`", runtime.id))?;
    (adapter.validate_launch_args)(runtime_arguments)?;
    match (environment.iter()).find(|v| !adapter.launch_settable.contains(&v.key.as_str())) {
        Some(v) => Err(format!(
            "launch sets `{}`, which `{}` does not take",
            v.key, adapter.id
        )),
        None => Ok(()),
    }
}

fn executable(path: &Path) -> bool {
    if !path.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use rustix::fs::{Access, AtFlags, CWD, accessat};
        accessat(CWD, path, Access::EXEC_OK, AtFlags::EACCESS).is_ok()
    }
    #[cfg(not(unix))]
    {
        true
    }
}

#[cfg(all(test, unix))]
#[path = "tools_tests.rs"]
pub(super) mod tests;

#[cfg(all(test, unix))]
#[path = "tools_llvm_tests.rs"]
mod llvm_tests;
