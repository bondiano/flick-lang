//! Project model: `flick.toml`,
//! source and test roots, the module ↔ path mapping and installed packages.
//! File access goes through [`Host`], so the core stays free of I/O.

pub(crate) mod abi;
pub(crate) mod builtins;
#[cfg(feature = "native-project")]
pub mod cache;
#[cfg(all(feature = "contracts", feature = "native-project"))]
pub mod comparison;
pub mod config;
#[cfg(feature = "native-project")]
pub(crate) mod deep_json;
pub mod environment;
#[cfg(feature = "native-project")]
mod inherit;
mod kept_interface;
mod load;
#[cfg(feature = "native-project")]
pub mod lock;
#[cfg(feature = "machines")]
mod machine_claims;
#[cfg(all(feature = "machines", feature = "ide"))]
mod machine_drawing;
#[cfg(all(
    feature = "machines",
    feature = "native-project",
    feature = "contracts"
))]
pub mod machine_induction;
#[cfg(all(feature = "machines", feature = "ide"))]
mod machine_review;
#[cfg(all(feature = "machines", feature = "ide"))]
mod machine_run;
#[cfg(feature = "machines")]
mod machine_sim;
#[cfg(feature = "machines")]
mod machine_source;
#[cfg(feature = "machines")]
mod machine_system;
#[cfg(feature = "machines")]
mod machines;
#[cfg(feature = "native-project")]
pub mod memory;
mod module_ir;
#[cfg(feature = "native-project")]
mod package_manifests;
#[cfg(feature = "native-project")]
mod packages;
#[cfg(feature = "native-project")]
mod program_manifest;
#[cfg(feature = "native-project")]
pub mod store;
#[cfg(feature = "native-project")]
pub mod target;
#[cfg(not(slim))]
pub(crate) mod target_preflight;
#[cfg(all(test, not(slim)))]
mod target_preflight_tests;
#[cfg(feature = "native-project")]
pub mod trust;
#[cfg(feature = "native-project")]
pub mod workspace;

use std::collections::BTreeMap;
#[cfg(feature = "native-project")]
use std::env;
use std::path::{Component, Path, PathBuf, is_separator};
use std::sync::Arc;

use fln_literals::is_valid_con;

use crate::types::Type;

#[cfg(feature = "native-project")]
pub use crate::query::{Gave, Values};
pub use config::Config;
#[cfg(not(slim))]
pub use environment::official_backends;
pub use environment::{BackendAxis, BackendTags, ResolvedEnvironment, TargetOverride};
pub use kept_interface::KeptInterface;
pub(crate) use load::check_file;
#[cfg(feature = "contracts")]
pub(crate) use load::prove_file;
#[cfg(feature = "ide")]
pub use load::{
    Analysis, Analyzed, SourceTree, analysis_fingerprint, analyze, analyze_rt,
    analyze_rt_editor_with, analyze_rt_with, analyze_with, check_for_fixes,
};
#[cfg(feature = "native-project")]
pub use load::{
    Asked, CheckReport, Dependencies, InterfaceChange, ModuleStore, PACKAGE_GRAPH, QueryCount,
    Question, Renewed, SidecarMetadataMode, SidecarOptions, dependencies, graphs_of,
};
pub use load::{
    CachedModule, Compilation, Compiled, FormatPlugins, Fresh, MainKind, ModuleCache, PackageCache,
    check, check_for, check_with, compile, compile_for, compile_with, host_services, main_kind,
    stages_by_class,
};
#[cfg(feature = "contracts")]
pub use load::{Definitions, definitions, prove, prove_for, prove_with};
#[cfg(feature = "machines")]
pub use machine_claims::{Again, KnownSpec, Stale};
#[cfg(all(feature = "machines", feature = "ide"))]
pub use machine_drawing::{Drawing, Drawings, drawings};
#[cfg(all(feature = "machines", feature = "ide"))]
pub use machine_review::{Named, Opened, Review, Standing};
#[cfg(all(feature = "machines", feature = "ide"))]
pub use machine_run::{Led, Replayed, replayed};
#[cfg(feature = "machines")]
pub use machine_sim::{MachineSim, NotSimulated};
#[cfg(feature = "machines")]
pub use machine_source::{MachineSource, Position, Range, RuleRange};
#[cfg(feature = "machines")]
pub use machine_system::{Described, Domain, Input, Kind, Model, Source, SystemDescription};
#[cfg(feature = "machines")]
pub use machines::{
    Descriptions, FoundMachine, FoundSpec, FoundSystem, Marked, machines,
    published as published_machine,
};
pub use module_ir::ModuleIr;
#[cfg(feature = "native-project")]
pub(crate) use module_ir::{decode_all, encode_all};
#[cfg(feature = "native-project")]
pub use package_manifests::package_manifests;
#[cfg(feature = "native-project")]
pub(crate) use packages::host_std;
#[cfg(feature = "native-project")]
pub use packages::{library_dir, library_plugin, project_name};
#[cfg(feature = "native-project")]
pub use program_manifest::program_manifest;

/// Value schemes changed by live replacements, by defining module and name.
/// Phrases checked between two replacements share the same snapshot.
pub(crate) type ReplSchemes = Arc<BTreeMap<String, BTreeMap<String, Type>>>;

/// The libraries of `project` whose plugins take part in `hook`, as
/// `hooks = ["emit"]` says, each with its component, in the order of the
/// dependencies; what is wrong with them is for `flick check` to say.
#[cfg(feature = "native-project")]
pub fn hooked_plugins(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: &Project,
    hook: &str,
) -> Vec<(String, Option<PathBuf>)> {
    packages::Packages::load(host, sources, project, &mut Vec::new()).hooked(hook)
}

/// The libraries of `project` that ship a VM plugin, each with the
/// directory of its component and pin, in the order of the dependencies.
#[cfg(feature = "native-project")]
pub fn vm_plugins(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: &Project,
) -> Vec<(String, PathBuf)> {
    packages::Packages::load(host, sources, project, &mut Vec::new()).vm_plugins()
}
use std::io;

#[cfg(test)]
mod tests;
#[cfg(test)]
pub(crate) use tests::check_allowing_let_assert;

#[cfg(any(feature = "native-project", not(slim)))]
use crate::diagnostics::Diagnostic;
#[cfg(feature = "native-project")]
use crate::diagnostics::{Severity, codes};
use crate::plugin::Expander;
use crate::plugin::reach::Outside;
use crate::source::FileId;
#[cfg(any(feature = "native-project", not(slim)))]
use crate::source::SourceMap;
use crate::types;

#[cfg(feature = "native-project")]
pub use crate::manifest::CONFIG_FILE;

/// How a host whose [`Host::packages`] selects official packages presents that
/// selection in place of a `flick.toml` manifest.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PackageSelection {
    /// A browser playground or browser REPL with an interactive package picker:
    /// the selection stands for the manifest, including `Std.Prelude`.
    Picker,
    /// A CLI REPL outside a project, where adding packages requires a project
    /// manifest.
    CliRepl,
}

/// File access for the project model; paths are absolute.
pub trait Host {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>>;
    /// The path as diagnostics show it.
    fn display(&self, path: &Path) -> String;
    /// The plugin of the package `package`, which a module imports, or why
    /// there is none; `component` is the WebAssembly component the package
    /// names for it.
    fn plugin(&self, package: &str, component: Option<&Path>) -> Result<Arc<dyn Expander>, String> {
        let _ = component;
        Err(format!("no dependency provides plugin \"{package}\""))
    }
    /// What a plugin gave for the call `key` in an earlier run.
    fn cached(&self, key: &[u8]) -> Option<Vec<u8>> {
        let _ = key;
        None
    }
    /// Keeps what a plugin gave for the call `key` for later runs.
    fn save(&self, key: &[u8], value: &[u8]) {
        let _ = (key, value);
    }
    /// The world outside the compiler a plugin reaches as a project grants
    /// it; none reaches nothing.
    fn outside(&self) -> Option<Arc<dyn Outside>> {
        None
    }
    /// The official packages every module sees, whatever manifests declare:
    /// a host's own selection, as the playground's picker or a REPL's outside
    /// a project. `None`: a project's modules see what its manifest declares,
    /// the others the host graph.
    fn packages(&self) -> Option<&[&'static str]> {
        None
    }
    /// How this host presents [`Self::packages`] when it stands in for a
    /// manifest; `None` when [`Self::packages`] only supplies visibility.
    fn package_selection(&self) -> Option<PackageSelection> {
        None
    }
    /// Extra external plugin candidates `(package, component_path)` supplied
    /// directly by the host (e.g. Wasm plugins loaded in the browser
    /// playground without an on-disk `flick.toml`).
    fn plugin_candidates(&self) -> Vec<(String, Option<PathBuf>)> {
        Vec::new()
    }
    /// Virtual source package roots `(package, root_dir)` supplied directly by
    /// the host without an on-disk `flick.toml`.
    fn virtual_package_sources(&self) -> Vec<(String, PathBuf)> {
        Vec::new()
    }
    /// Whether a host-supplied virtual source package may declare `flick:`
    /// runtime bindings (trusted official packages such as `ui`).
    fn virtual_package_trusted(&self, package: &str) -> bool {
        let _ = package;
        false
    }
    /// The directory that stands for a declared `std`, so that its modules
    /// built into the run and those loaded as a package come from one
    /// source: `FLICK_STD_PATH`, which a checkout's own builds set.
    #[cfg(feature = "native-project")]
    fn std_override(&self) -> Option<PathBuf> {
        env::var_os("FLICK_STD_PATH")
            .filter(|dir| !dir.is_empty())
            .map(PathBuf::from)
    }
    /// The trusted directory of an official non-implicit source package (such
    /// as `ui`), resolved from `FLICK_STD_PATH`, a compiler checkout, or the
    /// verified seeded official package store without requiring `flick.lock`.
    #[cfg(feature = "native-project")]
    fn official_package_override(
        &self,
        name: &str,
        source: &config::Source,
    ) -> Option<(PathBuf, bool)> {
        let _ = (name, source);
        None
    }
    /// What the backend of `project` reports of its ecosystem's packages;
    /// a host without backends reports none.
    #[cfg(feature = "native-project")]
    fn foreign(&self, project: &Project) -> Foreign {
        let _ = project;
        Foreign::default()
    }
    /// What the backend of `project` finds wrong with what the closure asks
    /// of its ecosystem; a host without backends finds nothing.
    #[cfg(feature = "native-project")]
    fn verify(&self, project: &Project, wanted: &[target::Wanted]) -> Vec<Diagnostic> {
        let _ = (project, wanted);
        Vec::new()
    }
    /// Whether `project` checks with effect stages derived by class; defaults
    /// to `true` when no backend descriptor is loaded.
    #[cfg(feature = "native-project")]
    fn stages_by_class(&self, project: &Project) -> bool {
        let _ = project;
        true
    }
    /// Whether `project`'s selected backend handles the gated service
    /// `service` at the root of `environment`; `None` when no backend
    /// descriptor is loaded.
    #[cfg(not(slim))]
    fn handles_service(
        &self,
        project: &Project,
        environment: &config::BackendEnvironment,
        service: &str,
    ) -> Option<bool> {
        let _ = (project, environment, service);
        None
    }
    /// Extra backend descriptors known to the host for `project` (such as a
    /// pinned `[build.backend]` component or cached descriptors), without
    /// hitting the network.
    fn backend_tags(&self, project: &Project) -> Vec<BackendTags> {
        let _ = project;
        Vec::new()
    }
    /// Whether this host is permitted to load backend components to inspect
    /// custom `[build.backend]` descriptors. False for frontend-only commands
    /// such as `flick inspect --emit iface`.
    fn loads_backends(&self) -> bool {
        true
    }
    /// Runs the selected backend's `check-target` validation during `flick check`
    /// and IDE analysis when a target/environment is selected.
    #[cfg(not(slim))]
    fn check_target(
        &self,
        project: &Project,
        compilation: &Compilation,
        sources: &mut SourceMap,
        environment: &ResolvedEnvironment,
        stages_by_class: bool,
    ) -> Vec<Diagnostic> {
        let _ = (project, compilation, sources, environment, stages_by_class);
        Vec::new()
    }
    /// Whether [`Host::check_target`] has something to check of a program for
    /// `backend`. Without it a check reads no code of modules that stand.
    #[cfg(feature = "native-project")]
    fn checks_programs(&self, backend: &str) -> bool {
        let _ = backend;
        true
    }
}

/// What a backend reports of its ecosystem's packages: the project's own
/// name and version there, declared dependency names, and the packages it
/// declares, with the directories of the Flick modules those that ship them
/// hold.
#[cfg(feature = "native-project")]
#[derive(Debug, Clone, Default)]
pub struct Foreign {
    pub name: Option<String>,
    pub version: Option<String>,
    pub declared: Vec<String>,
    pub packages: Vec<ForeignPackage>,
    /// What is wrong with them, as the backend reports it.
    pub diagnostics: Vec<Diagnostic>,
}

/// A package a project's ecosystem declares: not installed without a
/// version, and shipping Flick modules from `source_dir`.
#[cfg(feature = "native-project")]
#[derive(Debug, Clone)]
pub struct ForeignPackage {
    pub name: String,
    pub version: Option<String>,
    pub source_dir: Option<PathBuf>,
}

#[derive(Debug)]
pub struct Project {
    /// Directory of `flick.toml`.
    pub root: PathBuf,
    pub config: Config,
    pub config_file: FileId,
    /// The manifest of the workspace the project is a member of, whose
    /// `[[workspace.plugins]]` it got.
    pub workspace: Option<PathBuf>,
}

impl Project {
    pub fn source_root(&self) -> PathBuf {
        normalize(&self.root.join(&self.config.source_dir))
    }

    pub fn test_root(&self) -> PathBuf {
        normalize(&self.root.join(&self.config.test_dir))
    }

    pub fn proof_root(&self) -> PathBuf {
        normalize(&self.root.join(&self.config.proof_dir))
    }
}

#[cfg(feature = "native-project")]
/// Finds and parses the project: `explicit` is a directory or a config file
/// (`--project`); otherwise the nearest `flick.toml` from `cwd` upwards.
/// `Ok(None)`: no project and none was asked for.
pub fn discover(
    host: &dyn Host,
    sources: &mut SourceMap,
    cwd: &Path,
    explicit: Option<&Path>,
) -> Result<Option<Project>, Diagnostic> {
    let candidates: Vec<PathBuf> = match explicit {
        Some(path) => {
            let path = normalize(&cwd.join(path));
            if path.extension().is_some_and(|e| e == "toml") {
                vec![path]
            } else {
                vec![path.join(CONFIG_FILE)]
            }
        }
        None => cwd.ancestors().map(|dir| dir.join(CONFIG_FILE)).collect(),
    };
    for path in &candidates {
        let Ok(bytes) = host.read(path) else { continue };
        let (file, utf8) = sources.add_bytes(host.display(path), bytes);
        if let Some(diagnostic) = utf8 {
            return Err(diagnostic);
        }
        let mut config = config::parse(&sources.get(file).text, file)?;
        let root = path.parent().map_or_default(Path::to_path_buf);
        let workspace = inherit::around(host, sources, &root)?;
        if let Some((manifest, plugins)) = &workspace {
            let at = manifest.parent().unwrap_or(Path::new("/"));
            inherit::inherit(&mut config, &root, at, plugins)?;
        }
        return Ok(Some(Project {
            root,
            config,
            config_file: file,
            workspace: workspace.map(|(manifest, _)| manifest),
        }));
    }
    match explicit {
        Some(path) => Err(no_project(format!(
            "no `{CONFIG_FILE}` at `{}`",
            path.display()
        ))),
        None => Ok(None),
    }
}

#[cfg(feature = "native-project")]
pub fn no_project(message: String) -> Diagnostic {
    Diagnostic::new(codes::P008, Severity::Error, message).with_fix(|| {
        (
            "run inside a project, select one with `--project <path>`, or pass files",
            Vec::new(),
        )
    })
}

/// Resolves `.` and `..` without touching the file system.
pub fn normalize(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for component in path.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir
                if matches!(out.components().next_back(), Some(Component::Normal(_))) =>
            {
                out.pop();
            }
            other => out.push(other),
        }
    }
    out
}

pub use flick_backend_support::suites::{COMPANION, companion_of, suite_name};

/// Whether a run reads test companions: only a project on disk, which
/// `flick test` runs and `flick fmt` formats, has them, and the browser
/// compiler leaves them out.
pub const COMPANIONS: bool = cfg!(feature = "native-project");

/// The file name a test companion ends with.
const COMPANION_FILE: &str = ".test.fl";

/// The path of a test companion without its `.test.fl`: `src/Users` of
/// `src/Users.test.fl`, never of a bare `src/.test.fl`, which no module has.
fn companion_stem(path: &Path) -> Option<&str> {
    let stem = path.to_str()?.strip_suffix(COMPANION_FILE)?;
    (!stem.is_empty() && !stem.ends_with(is_separator)).then_some(stem)
}

/// Whether `path` is a test companion, `Users.test.fl`, by its name.
pub fn is_companion(path: &Path) -> bool {
    companion_stem(path).is_some()
}

/// The module file of the test companion `path`: `Users.fl` of
/// `Users.test.fl`.
pub fn companion_module(path: &Path) -> Option<PathBuf> {
    companion_stem(path).map(|stem| PathBuf::from(format!("{stem}.fl")))
}

/// `App/Users.fl` → `App.Users`; `None` unless every part is a capitalized name.
pub fn module_name(relative: &Path) -> Option<String> {
    let stem = relative.with_extension("");
    let parts: Option<Vec<&str>> = stem
        .components()
        .map(|c| match c {
            Component::Normal(part) => part.to_str().filter(|p| is_valid_con(p)),
            _ => None,
        })
        .collect();
    let parts = parts?;
    (relative.extension().is_some_and(|e| e == "fl") && !parts.is_empty()).then(|| parts.join("."))
}

/// `App.Users` → `App/Users.fl`, of a module's path or its id.
pub fn module_path(name: &str) -> PathBuf {
    let mut path: PathBuf = types::written(name).split('.').collect();
    path.set_extension("fl");
    path
}

pub use fln_literals::is_valid_module_name as is_module_name;
