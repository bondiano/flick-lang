//! A package with a machine is saved like any other: a later run takes it
//! without its sources, unless the plugin that gave its code changed.

use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use flick_core::plugin::Expander;
use flick_core::project::{
    self, CachedModule, Compilation, Host, PackageCache, compile_with, machines,
};
use flick_core::source::SourceMap;

use crate::machines::Files;

const DOOR: &str = "module Door exposing (Event(..), Phase(..), State, initial, model)

import Machine exposing (plugin machine)

machine Door {
  initial Closed
  state Closed | Open
  event Turn
  on Closed + Turn -> Open
  on Open + Turn -> Closed
  otherwise reject
}
";

const MAIN: &str = "module App.Main exposing (start)

import Door

start : Door.State
let start = Door.initial
";

pub type Saved = BTreeMap<String, Vec<CachedModule>>;

/// The files of a project, its packages from disk and `component` as the
/// component of each plugin.
struct Plugged {
    files: Files,
    component: &'static str,
}

impl Host for Plugged {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path.extension().is_some_and(|e| e == "wasm") {
            return Ok(self.component.into());
        }
        let bytes = self.files.read(path)?;
        if !path.ends_with("machine/flick.toml") {
            return Ok(bytes);
        }
        // its pin names the component on disk
        let lines = str::from_utf8(&bytes).expect("a manifest").lines();
        let unpinned: Vec<&str> = lines.filter(|l| !l.starts_with("plugin-sha256")).collect();
        Ok(unpinned.join("\n").into())
    }

    fn display(&self, path: &Path) -> String {
        self.files.display(path)
    }

    fn plugin(&self, package: &str, path: Option<&Path>) -> Result<Arc<dyn Expander>, String> {
        self.files.plugin(package, path)
    }

    fn std_override(&self) -> Option<PathBuf> {
        self.files.std_override()
    }
}

/// What a run with the packages of `saved` gives to save, or what it
/// finds wrong; `sources` of the package may be gone.
fn run(sources: bool, component: &'static str, saved: &Saved) -> Result<Saved, String> {
    let door = sources.then_some(DOOR);
    let (compilation, fresh) = packaged(("Door", door), &[("Main", MAIN)], component, saved)?;
    assert_eq!(machines(&compilation.modules).len(), 1);
    Ok(fresh)
}

/// The same for a package of one module and the modules of an `App`.
pub fn packaged(
    (package, source): (&str, Option<&str>),
    app: &[(&str, &str)],
    component: &'static str,
    saved: &Saved,
) -> Result<(Compilation, Saved), String> {
    let version = env!("CARGO_PKG_VERSION");
    let official = format!("[dependencies]\nstd = \"{version}\"\nmachine = \"{version}\"\n");
    let library = "schema-version = 1\n[project]\nkind = \"lib\"\n";
    let dir = package.to_lowercase();
    let mut files = vec![
        (
            "/project/flick.toml".to_owned(),
            format!("{library}{official}{dir} = {{ path = \"../{dir}\" }}\n"),
        ),
        (format!("/{dir}/flick.toml"), format!("{library}{official}")),
    ];
    let module = |name: &str| format!("/project/src/App/{name}.fl");
    files.extend((app.iter()).map(|(name, text)| (module(name), (*text).to_owned())));
    if let Some(source) = source {
        files.push((format!("/{dir}/src/{package}.fl"), source.to_owned()));
    }
    let host = Plugged {
        files: Files(files.into_iter().map(|(p, t)| (p.into(), t)).collect()),
        component,
    };
    let mut map = SourceMap::default();
    let project = project::discover(&host, &mut map, Path::new("/project"), None)
        .expect("a valid manifest")
        .expect("a project");
    let cache = PackageCache {
        salt: "one",
        identity: &|_, dir, _| Some(dir.display().to_string()),
        saved: &|key| saved.get(key).cloned(),
    };
    let roots: Vec<_> = (app.iter()).map(|(name, _)| module(name).into()).collect();
    let (diagnostics, compilation, fresh) = compile_with(
        &host,
        &mut map,
        Some(&project),
        &roots,
        Some(&cache),
        None,
        None,
    );
    if !diagnostics.is_empty() {
        let shown = diagnostics
            .iter()
            .map(|d| format!("{}: {}", d.code, d.message));
        return Err(shown.collect::<Vec<_>>().join("\n"));
    }
    let fresh = fresh.into_iter().map(|f| (f.key, f.modules)).collect();
    Ok((compilation, fresh))
}

#[test]
fn a_package_with_a_machine_needs_no_sources_once_saved() {
    let saved = run(true, "one", &Saved::new()).expect("a clean run");
    assert!(saved.values().flatten().any(|m| m.name == "Door"));
    let again = run(false, "one", &saved).expect("the saved package");
    assert!(again.is_empty());
    let changed = run(false, "two", &saved).err();
    assert_eq!(
        changed.as_deref(),
        Some("FLICK-R003: unknown module `Door`")
    );
}
