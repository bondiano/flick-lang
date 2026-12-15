//! Test project settings for hosts without manifest discovery.
use std::path::Path;

use flick_core::project::config::{Dependency, Kind, Source};
use flick_core::project::{self, Config, Project};
use flick_core::source::{SourceMap, Span};

/// Mirror the opt-ins in the corpus manifests in hosts without a TOML
/// reader. Only std supplies a prelude, other packages come from the host.
pub fn project(path: &Path, sources: &mut SourceMap) -> Option<Project> {
    let tests = project::normalize(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests"));
    let path = project::normalize(path);
    let (root, kind, manifest) = if path.starts_with(tests.join("run")) {
        (tests.join("run"), Kind::Lib, include_str!("run/flick.toml"))
    } else if path.starts_with(tests.join("language")) {
        (
            tests.join("language"),
            Kind::App,
            include_str!("language/flick.toml"),
        )
    } else {
        return None;
    };
    let config_file = sources.add(root.join("flick.toml").display().to_string(), manifest);
    Some(Project {
        root,
        config: Config {
            kind,
            no_let_assert: false,
            sql_dialect: "postgresql",
            dependencies: vec![Dependency {
                name: "std".to_owned(),
                source: Source::Path("../../packages/std".to_owned()),
                span: Span::new(config_file, 0, 0),
            }],
            ..Config::default()
        },
        config_file,
        workspace: None,
    })
}
