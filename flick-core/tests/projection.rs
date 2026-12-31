//! The executable build and the editor projection come from one analysis:
//! for every e2e program, the modules the build compiles and those the
//! projection is made from have one fingerprint, which the projection
//! states in its first line.

#![cfg(feature = "ide")]

use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use flick_core::diagnostics::Severity;
use flick_core::implicit_packages::IMPLICIT_PACKAGES;
use flick_core::plugin::{Expander, Native};
use flick_core::project::{self, Host, analysis_fingerprint};
use flick_core::projection;
use flick_core::source::SourceMap;
use flick_core::types::builtins;
use flick_plugin_machine::MachinePlugin;
use flick_test_support::{files as fixture_files, par_map};

#[path = "../../tests/fixture.rs"]
mod fixture;

/// The official packages that are not built in, each with a plugin.
const SOURCE_PACKAGES: [&str; 2] = ["ui", "machine"];

struct Files;

impl Host for Files {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        fs::read(path)
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }

    // Keep the stage rules of standalone files for this corpus.
    #[cfg(feature = "native-project")]
    fn stages_by_class(&self, _: &project::Project) -> bool {
        false
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(IMPLICIT_PACKAGES)
    }

    fn plugin(
        &self,
        package: &str,
        _component: Option<&Path>,
    ) -> Result<Arc<dyn Expander>, String> {
        match package {
            "ui" => Ok(Arc::new(Native::new("ui", flick_plugin_ui::UiPlugin))),
            "machine" => Ok(Arc::new(Native::new("machine", MachinePlugin))),
            _ => Err(format!("no dependency provides plugin \"{package}\"")),
        }
    }

    fn plugin_candidates(&self) -> Vec<(String, Option<PathBuf>)> {
        SOURCE_PACKAGES.map(|p| (p.to_owned(), None)).to_vec()
    }

    fn virtual_package_sources(&self) -> Vec<(String, PathBuf)> {
        let packages = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages");
        SOURCE_PACKAGES
            .map(|p| (p.to_owned(), packages.join(p).join("src")))
            .to_vec()
    }

    fn virtual_package_trusted(&self, package: &str) -> bool {
        SOURCE_PACKAGES.contains(&package)
    }
}

#[test]
fn projection_and_executable_share_the_analysis() {
    let mut paths = Vec::new();
    paths.extend(fixture_files(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/run"),
        "fl",
    ));
    assert!(paths.len() > 10);
    let _ = builtins();
    par_map(&paths, |path| {
        let roots = [path.clone()];
        let mut sources = SourceMap::default();
        let project = fixture::project(path, &mut sources);
        let analysis = project::analyze(&Files, &mut sources, project.as_ref(), &roots);
        // warnings are fine: programs may leave names unused or `echo` values
        assert!(
            analysis
                .diagnostics
                .iter()
                .all(|d| d.severity == Severity::Warning),
            "{}: {:?}",
            path.display(),
            analysis.diagnostics
        );
        let mut build_sources = SourceMap::default();
        let project = fixture::project(path, &mut build_sources);
        let (_, compilation) =
            project::compile(&Files, &mut build_sources, project.as_ref(), &roots);
        let fingerprint =
            analysis_fingerprint(&analysis.compilation).expect("publishable fingerprint");
        assert_eq!(
            analysis_fingerprint(&compilation).expect("publishable fingerprint"),
            fingerprint,
            "{}",
            path.display()
        );
        let lookup = |m: &str| {
            analysis
                .module(m)
                .map(|a| a.interface.as_ref().clone())
                .or_else(|| builtins().iter().find(|i| i.module == m).cloned())
        };
        for module in &analysis.modules {
            let text = &sources.get(module.file).text;
            let projected =
                projection::project(module, text, &fingerprint, &lookup, &|_| None, &|m| {
                    projection::relative(&module.name, m)
                });
            assert!(
                projected
                    .text
                    .starts_with(&format!("// flick-analysis {fingerprint}\n"))
            );
        }
    });
}
