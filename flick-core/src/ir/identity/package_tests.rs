//! Package manifests: their frame and two digests, the foreign libraries
//! they pin, checkouts that differ only in where they are, and packages read
//! back offline from a directory store.

mod checkouts;
pub(super) mod codec;
mod foreign;
mod golden;
mod lineages;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::{env, fs, io, process};

use flick_ir::Program;

use super::{
    ContentStore, FactHash, ManifestHash, PackageBuild, PackageError, PackageIdentity,
    PackageOrigins, SemanticSidecar, StoreHost,
};
use crate::diagnostics::Severity;
use crate::project::lock::{LOCK_FILE, Lock};
use crate::project::{
    Compilation, Host, Project, SidecarOptions, compile, discover, package_manifests,
};
use crate::source::SourceMap;

pub(super) struct TempDir(pub(super) PathBuf);

impl TempDir {
    pub(super) fn new(label: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = env::temp_dir().join(format!("flick-package-{label}-{}-{n}", process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("a temporary directory");
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(super) struct DiskHost;

impl Host for DiskHost {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        fs::read(path)
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

pub(super) fn write_files(base: &Path, files: &[(&str, &str)]) {
    for (path, text) in files {
        let path = base.join(path);
        fs::create_dir_all(path.parent().expect("a parent")).expect("a directory");
        fs::write(&path, text).expect("a fixture file");
    }
}

pub(super) fn manifest(name: &str, version: &str, dependencies: &str) -> String {
    format!(
        "schema-version = 1\n[project]\nkind = \"lib\"\n\
         [package]\nname = \"{name}\"\nversion = \"{version}\"\n\
         [dependencies]\n{dependencies}"
    )
}

/// `base` 1.0.0, which `lib` 2.0.0 imports, which the project `app` imports,
/// each a path dependency of the next.
pub(super) fn graph(lib_dir: &str, base_body: &str) -> Vec<(String, String)> {
    let depth = lib_dir.matches('/').count() + 1;
    let up = "../".repeat(depth);
    vec![
        ("base/flick.toml".into(), manifest("base", "1.0.0", "")),
        (
            "base/src/Base.fl".into(),
            format!("module Base exposing (base)\n\nbase : Int\nlet base = {base_body}\n"),
        ),
        (
            format!("{lib_dir}/flick.toml"),
            manifest(
                "lib",
                "2.0.0",
                &format!("base = {{ path = \"{up}base\" }}\n"),
            ),
        ),
        (
            format!("{lib_dir}/src/Lib.fl"),
            "module Lib exposing (answer)\n\nimport Base exposing (base)\n\n\
             answer : Int\nlet answer = base + 2\n"
                .into(),
        ),
        (
            "app/flick.toml".into(),
            manifest(
                "app",
                "0.1.0",
                &format!("lib = {{ path = \"../{lib_dir}\" }}\n"),
            ),
        ),
        (
            "app/src/App.fl".into(),
            "module App exposing (main)\n\nimport Lib exposing (answer)\n\n\
             main : Int\nlet main = answer\n"
                .into(),
        ),
    ]
}

pub(super) fn write_graph(base: &Path, files: &[(String, String)]) {
    let files: Vec<(&str, &str)> = files
        .iter()
        .map(|(p, t)| (p.as_str(), t.as_str()))
        .collect();
    write_files(base, &files);
}

/// The package manifests of the project in `app`, its `src/App.fl` compiled
/// with every module it reaches.
pub(super) fn build_project(app: &Path) -> Vec<PackageBuild> {
    try_build_project(app).expect("package manifests")
}

pub(super) fn try_build_project(app: &Path) -> Result<Vec<PackageBuild>, PackageError> {
    let mut compiled = compile_project(app);
    package_manifests(
        &DiskHost,
        &mut compiled.sources,
        &compiled.project,
        &compiled.compilation,
        &compiled.program,
        &compiled.sidecar,
    )
}

/// A project compiled and materialized, as a manifest builder reads it.
pub(super) struct CompiledProject {
    pub(super) sources: SourceMap,
    pub(super) project: Project,
    pub(super) compilation: Compilation,
    pub(super) program: Program,
    pub(super) sidecar: SemanticSidecar,
}

/// The project in `app`, its `src/App.fl` compiled with every module it reaches.
pub(super) fn compile_project(app: &Path) -> CompiledProject {
    let host = DiskHost;
    let mut sources = SourceMap::default();
    let project = discover(&host, &mut sources, app, None)
        .expect("a valid manifest")
        .expect("a project");
    let lock = fs::read_to_string(app.join(LOCK_FILE)).ok().map(|text| {
        let file = sources.add(app.join(LOCK_FILE).display().to_string(), &text);
        Lock::parse(&text, file).expect("a valid lock")
    });
    let roots = [app.join("src/App.fl")];
    let (diagnostics, compilation) = compile(&host, &mut sources, Some(&project), &roots);
    let errors: Vec<_> = (diagnostics.iter())
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errors.is_empty(), "compile errors: {errors:#?}");
    let origins: PackageOrigins = Compilation::package_origins_for_project(&project, lock.as_ref())
        .expect("logical package origins")
        .with_builtins();
    let options = SidecarOptions::new().with_checkout_root(app);
    let (program, sidecar) = compilation
        .materialize_program_with_sidecar("flick test", &sources, &origins, &options)
        .expect("a sidecar");
    CompiledProject {
        sources,
        project,
        compilation,
        program,
        sidecar,
    }
}

/// Each package's identity, snapshot and root, by name.
pub(super) fn pins(
    builds: &[PackageBuild],
) -> BTreeMap<String, (PackageIdentity, ManifestHash, FactHash)> {
    builds
        .iter()
        .map(|build| {
            let manifest = &build.manifest;
            let pin = (
                manifest.identity.clone(),
                manifest.hash().expect("a snapshot"),
                manifest.root().expect("a root"),
            );
            (manifest.identity.name.clone(), pin)
        })
        .collect()
}

/// Publishes every build with its objects to `store`.
pub(super) fn publish<H: StoreHost>(store: &ContentStore<H>, builds: &[PackageBuild]) {
    for build in builds {
        store
            .put(&build.manifest.object().expect("an object"))
            .expect("a put");
        for object in &build.objects {
            store.put(object).expect("a put");
        }
    }
}
