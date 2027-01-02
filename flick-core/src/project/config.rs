//! `flick.toml`: the schema version, `[project]`, `[package]`, `[build]`,
//! `[target.<name>]`, `[target.<name>.dependencies]`, `[sql]`, `[lint]`,
//! `[dependencies]`, `[workspace]` and `[scripts]`. Unknown keys are errors so
//! that a typo never silently means a default.

#[cfg(feature = "native-project")]
use std::collections::BTreeMap;
use std::collections::BTreeSet;
#[cfg(feature = "native-project")]
use std::num::NonZeroU64;

use crate::codegen::Labels;
use crate::diagnostics::Code;
use crate::implicit_packages::STD;
pub use crate::manifest::TargetDependency;
pub use crate::plugin::reach::Grants;
use crate::source::Span;
use crate::types::{self, Thresholds};

mod backend;
pub use backend::BackendEnvironment;
#[cfg(feature = "native-project")]
pub use backend::BackendPackage;

#[cfg(feature = "native-project")]
mod dependency;
#[cfg(feature = "native-project")]
mod deps;
#[cfg(feature = "native-project")]
mod lint;
#[cfg(feature = "native-project")]
pub mod memory;
#[cfg(feature = "native-project")]
mod parse;
#[cfg(feature = "native-project")]
mod parse_targets;
#[cfg(feature = "native-project")]
mod workspace;
#[cfg(feature = "native-project")]
pub use lint::written as written_lint;
#[cfg(feature = "native-project")]
pub use parse::{SCHEMA_VERSION, parse, parse_manifest};

/// A whole `flick.toml`: a project, a workspace of member projects, or both,
/// and the scripts it names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Manifest {
    pub project: Option<Config>,
    /// `[workspace] members`: the directories of the member projects,
    /// relative to the manifest.
    pub members: Option<Vec<String>>,
    /// `[[workspace.plugins]]`: what every member gets, in order.
    pub plugins: Vec<WorkspacePlugin>,
    /// `[scripts]`, by name.
    pub scripts: Vec<Script>,
}

/// A plugin of `[[workspace.plugins]]`: each member of the workspace but its
/// package depends on `package`, from `source` relative to the workspace's
/// root, and grants its plugin `grants` on top of its own.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkspacePlugin {
    pub package: String,
    pub source: Source,
    pub grants: Grants,
    pub span: Span,
}

/// A script of `[scripts]`: shell commands run in order, where `@name` runs
/// another script of the same manifest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Script {
    pub name: String,
    pub steps: Vec<String>,
}

/// A Flick library this project compiles from its sources, under
/// `[dependencies]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dependency {
    pub name: String,
    pub source: Source,
    pub span: Span,
}

impl Dependency {
    /// The library's directory relative to the manifest, for a path
    /// dependency.
    pub fn path(&self) -> Option<&str> {
        match &self.source {
            Source::Path(path) => Some(path),
            _ => None,
        }
    }
}

/// The repository whose `std-v*` tags publish the official packages.
pub const OFFICIAL_REPOSITORY: &str = "https://github.com/bondiano/flick-lang";

/// The release `version` of the official package `name`: the packages of a
/// release share its `std-v` tag, each in its directory of `packages/`.
pub fn official_source(name: &str, version: &str) -> Source {
    Source::Git {
        url: OFFICIAL_REPOSITORY.to_owned(),
        tag: format!("std-v{version}"),
        subdir: Some(format!("packages/{name}")),
    }
}

/// Where the sources of a dependency come from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Source {
    /// `{ path = "…" }`: a directory, relative to the manifest.
    Path(String),
    /// `{ git = "…", tag = "…", subdir = "…" }`: a tag of a repository, the
    /// library at `subdir` of it.
    Git {
        url: String,
        tag: String,
        subdir: Option<String>,
    },
    /// `{ url = "…", sha256 = "…" }`: a gzipped tarball of the library.
    Url { url: String, sha256: String },
}

impl Source {
    /// How `flick.lock` names the source, without what pins it.
    pub fn key(&self) -> String {
        match self {
            Source::Path(path) => format!("path+{path}"),
            Source::Git { url, tag, subdir } => {
                let subdir = subdir
                    .as_ref()
                    .map_or(String::new(), |s| format!("&subdir={s}"));
                format!("git+{url}?tag={tag}{subdir}")
            }
            Source::Url { url, .. } => format!("url+{url}"),
        }
    }

    /// The directory of the library inside its fetched sources.
    pub fn subdir(&self) -> Option<&str> {
        match self {
            Source::Git { subdir, .. } => subdir.as_deref(),
            _ => None,
        }
    }
}

/// `[package]`: the name and version a library is published under, and the
/// versions of Flick that compile it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Package {
    pub name: String,
    pub version: String,
    /// `flick = "…"`: a semver requirement on the compiler.
    pub flick: Option<String>,
    /// `roles = 1`: the version of the roles an official package's modules
    /// declare, which the compiler builds it in only with its own.
    pub roles: Option<u32>,
    /// `plugin = "…"`: the WebAssembly component of the plugin the library
    /// provides, relative to its directory.
    pub plugin: Option<String>,
    /// A Flick authoring project relative to this package, used by install.
    pub plugin_source: Option<String>,
    /// Optional SHA-256 of the component published by this package.
    pub plugin_sha256: Option<String>,
    /// `vm-plugin = "…"`: the directory, relative to the package, of the
    /// VM plugin component it ships for the VM to link at run time:
    /// `component.wasm` and its pin `vm-plugin.json`.
    pub vm_plugin: Option<String>,
    /// `load = ["proto"]`: the extensions of the files its plugin turns into
    /// modules, without the dot.
    pub load: Vec<String>,
    /// `hooks = ["emit", "ir"]`: the stages of a build its plugin takes part
    /// in besides blocks.
    pub hooks: Vec<String>,
    /// `watch = ["Jobs.Pending.queue", "*.parse"]`: the names whose places of
    /// call its plugin checks, each `Module.name` or `*.name` for the name
    /// of any module; a service, `Module.Service`, whose signatures it is
    /// told of; or a tag: `@maker`, for the values it reaches, or `@cell`.
    pub watch: Vec<String>,
    /// `when = "<cond>"`: environment tag condition required to use any module
    /// of this package.
    pub when: Option<(String, Span)>,
    /// `abi = { "flick.javascript-ffi" = "^0.1.0" }` (or `[package.abi]`):
    /// semver requirements on backend value-ABI versions this package targets.
    #[cfg(feature = "native-project")]
    pub abi: BTreeMap<String, (String, Span)>,
    pub span: Span,
}

/// `[host]`: a host package that provides an environment `<backend>/<name>`
/// and publishes environment tags for `when` conditions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostConfig {
    pub name: String,
    pub backend: String,
    /// Optional `requires = "<cond>"` evaluated against the backend's active tags.
    pub requires: Option<(String, Span)>,
    /// Additional environment tags contributed when this host is selected.
    pub tags: Vec<(String, Span)>,
    /// Fully qualified constructors the selected host cannot materialize.
    pub unsupported_constructors: BTreeSet<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Config {
    pub kind: Kind,
    pub source_dir: String,
    pub test_dir: String,
    /// The directory of proof modules, which only `flick prove` reads.
    pub proof_dir: String,
    /// The entry points of an app, by name: `entries`, or `entry` as the
    /// one named `main`. Each produces a target launcher.
    pub entries: Vec<Entry>,
    /// `[dependencies]`, by name.
    pub dependencies: Vec<Dependency>,
    /// `prelude = false` on `std` in `[dependencies]` sets it false: the
    /// modules do not import `Std.Prelude`.
    pub std_prelude: bool,
    /// `[target.<name>.dependencies]`, by target and name.
    pub target_dependencies: Vec<TargetDependency>,
    /// `[package]`, which a library others fetch has.
    pub package: Option<Package>,
    /// `[host]`, when this library provides a host environment for a backend.
    pub host: Option<HostConfig>,
    pub build: Build,
    /// `[target.<name>]`: backend-declared options by target short name.
    #[cfg(feature = "native-project")]
    pub targets: BTreeMap<String, BTreeMap<String, TargetOption>>,
    /// `[target.<name>.memory]` and `[target.<name>.limits]`, by target.
    #[cfg(feature = "native-project")]
    pub memory: BTreeMap<String, memory::TargetMemory>,
    /// `[sql] dialect`: the dialect of the database `sql` blocks are for.
    pub sql_dialect: &'static str,
    /// `[lint] allow`: warnings that are not reported.
    pub allow: Vec<Code>,
    /// Parameter limits of individual top-level functions, keyed by fully qualified name.
    pub max_params_by_function: Vec<(String, u32)>,
    /// `[lint] no-let-assert`: every `let assert` is an error.
    pub no_let_assert: bool,
    /// `[lint] unused-proof-premises`: warn about unused premises of checked proofs.
    pub unused_proof_premises: bool,
    /// `[lint] max-function-lines`, `max-nesting`, `max-complexity`,
    /// `max-params`.
    pub thresholds: Thresholds,
    /// `[plugins.<package>]`: what the plugin of each package may reach.
    #[cfg(feature = "native-project")]
    pub plugins: BTreeMap<String, Grants>,
    /// `[tools]`: the host tools that the steps of a backend or a plugin may
    /// run, by its id or package.
    #[cfg(feature = "native-project")]
    pub tools: BTreeMap<String, Vec<String>>,
    /// `[test]`: what the tests read beside their code.
    #[cfg(feature = "native-project")]
    pub test: TestConfig,
}

/// `[test]`: with it `flick test` may show the result of a run that passed
/// instead of running tests that read files or the environment.
#[cfg(feature = "native-project")]
#[derive(Debug, Clone, Default, PartialEq, Eq, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TestConfig {
    /// The files and directories the tests read, from the project's root.
    pub inputs: Option<Vec<String>>,
    /// The variables the tests read; a run gets no others of the user's.
    pub env: Option<Vec<String>>,
}

/// An entry point of an app: its name and the module whose `main` it runs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    pub name: String,
    pub module: String,
    /// The span of the module's name in `flick.toml`.
    pub span: Span,
    /// The module whose `run` starts the entry and whose `Main` is the type
    /// of its `main`, with the span of its name: the entry's `runner`, else
    /// the project's; without one, a pure `main` is called and an effect is
    /// run by the target's default runtime.
    pub runner: Option<(String, Span)>,
    /// `target = "client"`: the entry runs on a client target, so nothing it
    /// reaches needs `Server`.
    pub client: bool,
}

/// The name of the entry `entry = "…"` defines.
pub const MAIN_ENTRY: &str = "main";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "native-project", derive(serde::Deserialize))]
#[cfg_attr(feature = "native-project", serde(rename_all = "lowercase"))]
pub enum Kind {
    App,
    Lib,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Build {
    pub out_dir: String,
    pub profile: Profile,
    /// Default target backend name.
    #[cfg(feature = "native-project")]
    pub target: Option<String>,
    /// Source span of `[build] target`.
    #[cfg(feature = "native-project")]
    pub target_span: Option<Span>,
    /// An exact backend package pin.
    #[cfg(feature = "native-project")]
    pub backend: Option<BackendPackage>,
    /// Wasmtime fuel per backend generation call. Omission uses the host default.
    #[cfg(feature = "native-project")]
    pub backend_fuel: Option<NonZeroU64>,
    /// Backend plus host/platform; absent means the selected backend's default.
    pub environment: Option<BackendEnvironment>,
    /// Source span of `[build] environment`.
    pub environment_span: Option<Span>,
    /// Instance resolution budget per definition.
    pub solver_steps: u32,
    pub solver_depth: u32,
    /// What a release build labels `Module.name` for debugging tools.
    pub labels: Labels,
}

/// A backend option value read from `[target.<name>]` in `flick.toml`.
#[cfg(feature = "native-project")]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetValue {
    Bool(bool),
    String(String),
    List(Vec<(String, Span)>),
    /// A TOML value whose type cannot represent a backend option yet, kept
    /// with its type name so the selected backend's validator reports `P058`.
    Unsupported(String),
}

/// One key/value entry inside `[target.<name>]`, with source spans for both
/// the key (unknown option) and the value (invalid type or choice).
#[cfg(feature = "native-project")]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetOption {
    pub value: TargetValue,
    pub key_span: Span,
    pub value_span: Span,
}

const DEFAULT_NO_LET_ASSERT: bool = true;

/// What checking a module reads of a project's configuration: the key of
/// modules kept between runs holds this of it and nothing else, so no other
/// setting, and no place of one in `flick.toml`, checks them again.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Checked<'a> {
    pub max_params_by_function: &'a [(String, u32)],
    pub limits: types::Limits,
    pub no_let_assert: bool,
    pub thresholds: types::Thresholds,
}

impl Default for Checked<'_> {
    /// What a file outside every project is checked with.
    fn default() -> Self {
        Checked {
            max_params_by_function: &[],
            limits: types::Limits::default(),
            no_let_assert: DEFAULT_NO_LET_ASSERT,
            thresholds: types::Thresholds::default(),
        }
    }
}

impl Config {
    /// Whether the modules of this project import `Std.Prelude`: it declares
    /// `std`, from any source, and does not turn its prelude off.
    pub fn imports_std_prelude(&self) -> bool {
        self.std_prelude && self.dependencies.iter().any(|d| d.name == STD)
    }

    pub fn checked(&self) -> Checked<'_> {
        Checked {
            max_params_by_function: &self.max_params_by_function,
            limits: types::Limits {
                steps: self.build.solver_steps,
                depth: self.build.solver_depth,
            },
            no_let_assert: self.no_let_assert,
            thresholds: self.thresholds,
        }
    }

    /// The project's default target short name: `[build.backend]` short name,
    /// else `[build] target`, else `[build] environment` backend prefix, else
    /// `"js"`.
    #[cfg(feature = "native-project")]
    pub fn default_target(&self) -> &str {
        if let Some(backend) = &self.build.backend {
            return backend.id.rsplit('/').next().unwrap_or(&backend.id);
        }
        if let Some(target) = &self.build.target {
            return target.as_str();
        }
        if let Some(environment) = &self.build.environment {
            return environment.backend.as_str();
        }
        "js"
    }

    /// A string option declared under `[target.<target>]`, if present.
    #[cfg(feature = "native-project")]
    pub fn target_option(&self, target: &str, key: &str) -> Option<&str> {
        match &self.targets.get(target)?.get(key)?.value {
            TargetValue::String(s) => Some(s.as_str()),
            _ => None,
        }
    }

    /// Whether `flick.toml` explicitly selects a target, backend, environment,
    /// or target option table (so `flick check` and IDE runs perform
    /// reachable-use environment preflight).
    pub fn has_selected_target(&self) -> bool {
        #[cfg(feature = "native-project")]
        {
            self.build.environment.is_some()
                || self.build.target.is_some()
                || self.build.backend.is_some()
                || !self.targets.is_empty()
        }
        #[cfg(not(feature = "native-project"))]
        {
            self.build.environment.is_some()
        }
    }
}

impl Default for Config {
    fn default() -> Self {
        Config {
            kind: Kind::Lib,
            source_dir: "src".into(),
            test_dir: "test".into(),
            proof_dir: "proofs".into(),
            entries: Vec::new(),
            dependencies: Vec::new(),
            std_prelude: true,
            target_dependencies: Vec::new(),
            package: None,
            host: None,
            build: Build::default(),
            #[cfg(feature = "native-project")]
            targets: BTreeMap::new(),
            #[cfg(feature = "native-project")]
            memory: BTreeMap::new(),
            sql_dialect: "",
            allow: Vec::new(),
            max_params_by_function: Vec::new(),
            no_let_assert: DEFAULT_NO_LET_ASSERT,
            unused_proof_premises: false,
            thresholds: Thresholds::default(),
            #[cfg(feature = "native-project")]
            plugins: BTreeMap::new(),
            #[cfg(feature = "native-project")]
            tools: BTreeMap::new(),
            #[cfg(feature = "native-project")]
            test: TestConfig::default(),
        }
    }
}

impl Default for Build {
    fn default() -> Self {
        Build {
            out_dir: "dist".into(),
            profile: Profile::Debug,
            #[cfg(feature = "native-project")]
            target: None,
            #[cfg(feature = "native-project")]
            target_span: None,
            #[cfg(feature = "native-project")]
            backend: None,
            #[cfg(feature = "native-project")]
            backend_fuel: None,
            environment: None,
            environment_span: None,
            solver_steps: types::Limits::default().steps,
            solver_depth: types::Limits::default().depth,
            labels: Labels::default(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "native-project", derive(serde::Deserialize))]
#[cfg_attr(feature = "native-project", serde(rename_all = "lowercase"))]
pub enum Profile {
    Debug,
    Dev,
    Fast,
    Release,
    Max,
}

impl Profile {
    /// Canonical CLI/manifest spelling for this build profile.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Debug => "debug",
            Self::Dev => "dev",
            Self::Fast => "fast",
            Self::Release => "release",
            Self::Max => "max",
        }
    }

    /// Whether the Flick IR optimizer runs for this profile.
    #[must_use]
    pub const fn optimizes_flick_ir(self) -> bool {
        matches!(self, Self::Fast | Self::Release | Self::Max)
    }
}

#[cfg(all(test, feature = "native-project"))]
#[path = "config_tests.rs"]
mod tests;
