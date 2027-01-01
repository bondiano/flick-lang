#[cfg(feature = "ide")]
use std::collections::BTreeMap;
#[cfg(feature = "ide")]
use std::io::{self, ErrorKind};
#[cfg(feature = "ide")]
use std::path::{Path, PathBuf};
#[cfg(feature = "ide")]
use std::sync::Arc;

#[cfg(feature = "ide")]
use super::checking::Shown;
use super::checking::levels;
#[cfg(feature = "ide")]
use super::{Mode, ModuleCache, analyze, analyze_with, run};
#[cfg(all(feature = "ide", not(slim)))]
use crate::build::target_preflight;
#[cfg(feature = "ide")]
use crate::iface::{Interface, Namespace};
#[cfg(feature = "ide")]
use crate::implicit_packages::IMPLICIT_PACKAGES;
#[cfg(all(feature = "ide", not(slim)))]
use crate::project::config::BackendEnvironment;
#[cfg(all(feature = "ide", feature = "native-project"))]
use crate::project::config::TestConfig;
#[cfg(feature = "ide")]
use crate::project::config::{Build, Config, Kind};
#[cfg(feature = "ide")]
use crate::project::config::{Dependency, Source};
#[cfg(feature = "ide")]
use crate::project::{Host, ModuleIr, Project};
#[cfg(feature = "ide")]
use crate::source::SourceMap;
#[cfg(feature = "ide")]
use crate::types::Thresholds;
#[cfg(feature = "ide")]
use crate::types::Typing;
#[cfg(feature = "ide")]
use crate::{ir, types};

#[cfg(feature = "ide")]
struct Memory(BTreeMap<PathBuf, String>);

#[cfg(feature = "ide")]
impl Host for Memory {
    // its programs name official packages no manifest declares
    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(IMPLICIT_PACKAGES)
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.0
            .get(path)
            .map(|text| text.clone().into_bytes())
            .ok_or_else(|| ErrorKind::NotFound.into())
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }

    #[cfg(feature = "native-project")]
    fn stages_by_class(&self, project: &Project) -> bool {
        !matches!(
            project
                .config
                .targets
                .get("js")
                .and_then(|t| t.get("runtime"))
                .map(|o| &o.value),
            Some(TargetValue::String(v)) if v == "effect"
        )
    }

    #[cfg(not(slim))]
    fn handles_service(
        &self,
        _project: &Project,
        environment: &BackendEnvironment,
        service: &str,
    ) -> Option<bool> {
        Some(target_preflight::handles(environment, service))
    }
}

#[cfg(feature = "ide")]
const USE: &str =
    "module A.Use exposing (y)\nimport A.Base exposing (x)\ny : Float\nlet y = x + 1\n";

#[cfg(feature = "ide")]
include!("checking_tests_replay.rs");
#[cfg(feature = "ide")]
include!("checking_tests_reads.rs");
#[cfg(all(feature = "ide", feature = "native-project"))]
include!("checking_tests_stored.rs");
#[cfg(feature = "ide")]
include!("checking_tests_reasons.rs");
#[cfg(feature = "ide")]
include!("checking_tests_visibility.rs");
#[cfg(all(feature = "ide", feature = "native-project"))]
include!("checking_tests_companions.rs");
include!("checking_tests_relocate.rs");
#[cfg(feature = "ide")]
include!("checking_tests_broken.rs");
include!("checking_tests_contracts.rs");
#[cfg(all(feature = "ide", feature = "native-project"))]
include!("checking_tests_packages.rs");
#[cfg(all(feature = "ide", feature = "native-project"))]
include!("checking_tests_type_lets.rs");
#[cfg(feature = "ide")]
mod checking_tests_provider_roles {
    include!("checking_tests_provider_roles.rs");
}
#[cfg(feature = "ide")]
#[test]
fn private_builtin_cannot_be_imported_or_named_without_an_import() {
    use crate::diagnostics::codes;

    for (use_text, expected) in [
        (
            "module A.Use exposing (x)\nimport List.Core\nx : Int\nlet x = 1\n",
            codes::R017,
        ),
        (
            "module A.Use exposing (x)\nx : List Int\nlet x = List.Core.sort_by compare [1, 2]\n",
            codes::R017,
        ),
    ] {
        let host = Memory(BTreeMap::from([(
            PathBuf::from("/p/src/A/Use.fl"),
            use_text.into(),
        )]));
        let mut sources = SourceMap::default();
        let project = library(&mut sources);
        let analysis = analyze(
            &host,
            &mut sources,
            Some(&project),
            &[PathBuf::from("/p/src/A/Use.fl")],
        );
        assert!(
            analysis.diagnostics.iter().any(|d| d.code == expected),
            "{use_text}: {:?}",
            analysis.diagnostics
        );
    }
}

#[test]
fn standalone_check_rejects_a_private_builtin_import() {
    use crate::diagnostics::codes;
    use crate::source::SourceMap;

    let mut sources = SourceMap::default();
    let file = sources.add("Probe.fl", "module Probe\nimport List.Core\n");
    let diagnostics = crate::check(&sources, file);
    assert!(
        diagnostics.iter().any(|d| d.code == codes::R017),
        "{diagnostics:?}"
    );
}

#[cfg(feature = "ide")]
fn library(sources: &mut SourceMap) -> Project {
    Project {
        root: PathBuf::from("/p"),
        config_file: sources.add("flick.toml", ""),
        workspace: None,
        config: Config {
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
            sql_dialect: Default::default(),
            allow: Vec::new(),
            max_params_by_function: Vec::new(),
            no_let_assert: false,
            unused_proof_premises: false,
            thresholds: Thresholds::default(),
            #[cfg(feature = "native-project")]
            plugins: BTreeMap::new(),
            #[cfg(feature = "native-project")]
            tools: BTreeMap::new(),
            #[cfg(feature = "native-project")]
            test: TestConfig::default(),
        },
    }
}

#[cfg(feature = "ide")]
/// Each module's typing and the diagnostics, as `code message`.
fn analyzed(
    host: &Memory,
    cache: Option<&mut ModuleCache>,
) -> (BTreeMap<String, Arc<Typing>>, Vec<String>) {
    let mut sources = SourceMap::default();
    let project = library(&mut sources);
    let roots = [PathBuf::from("/p/src/A/Use.fl")];
    let analysis = match cache {
        Some(cache) => analyze_with(host, &mut sources, Some(&project), &roots, cache),
        None => analyze(host, &mut sources, Some(&project), &roots),
    };
    let typings = analysis
        .modules
        .iter()
        .map(|m| (m.name.clone(), Arc::clone(&m.typing)))
        .collect();
    let diagnostics = analysis
        .diagnostics
        .iter()
        .map(|d| format!("{} {}", d.code, d.message))
        .collect();
    (typings, diagnostics)
}

#[test]
fn levels_follow_imports_and_reject_cycles() {
    // 0 imports 1 and 2, 2 imports 1
    assert_eq!(
        levels(&[vec![1, 2], vec![], vec![1]]),
        Some(vec![vec![1], vec![2], vec![0]])
    );
    assert_eq!(levels(&[vec![1], vec![0]]), None);
}

#[cfg(feature = "ide")]
#[test]
fn an_edit_that_keeps_the_interface_rechecks_only_its_module() {
    let mut cache = ModuleCache::default();
    let (first, _) = analyzed(
        &host("module A.Base exposing (x)\nx : Float\nlet x = 1\n"),
        Some(&mut cache),
    );
    let (again, _) = analyzed(
        &host("module A.Base exposing (x)\nx : Float\nlet x = 1\n"),
        Some(&mut cache),
    );
    assert!(Arc::ptr_eq(&first["A.Base"], &again["A.Base"]));
    assert!(Arc::ptr_eq(&first["A.Use"], &again["A.Use"]));

    // a longer body moves nothing importers check
    let edited = host("module A.Base exposing (x)\n\nx : Float\nlet x = 1 + 2\n");
    let (warm, diagnostics) = analyzed(&edited, Some(&mut cache));
    assert!(!Arc::ptr_eq(&again["A.Base"], &warm["A.Base"]));
    assert!(Arc::ptr_eq(&again["A.Use"], &warm["A.Use"]));
    assert_eq!(diagnostics, analyzed(&edited, None).1);
}

#[cfg(feature = "ide")]
#[test]
fn a_changed_interface_rechecks_its_importers() {
    let mut cache = ModuleCache::default();
    let (first, _) = analyzed(
        &host("module A.Base exposing (x)\nx : Float\nlet x = 1\n"),
        Some(&mut cache),
    );
    let edited = host("module A.Base exposing (x)\nx : String\nlet x = \"one\"\n");
    let (warm, diagnostics) = analyzed(&edited, Some(&mut cache));
    assert!(!Arc::ptr_eq(&first["A.Use"], &warm["A.Use"]));
    assert!(!diagnostics.is_empty(), "`x + 1` no longer checks");
    assert_eq!(diagnostics, analyzed(&edited, None).1);
}

#[cfg(feature = "ide")]
#[test]
fn changing_programmatic_config_invalidates_cached_checking() {
    use crate::diagnostics::{Severity, codes};

    let host = host(
        "module A.Base exposing (x)\nx : List Int -> Int\nlet x items =\n  let assert [first, ..._] = items as \"no items\"\n  first\n",
    );
    let roots = [PathBuf::from("/p/src/A/Base.fl")];
    let mut cache = ModuleCache::default();
    let mut sources = SourceMap::default();
    let mut project = library(&mut sources);
    let first = analyze_with(&host, &mut sources, Some(&project), &roots, &mut cache);
    assert!(
        first
            .diagnostics
            .iter()
            .all(|d| d.severity != Severity::Error),
        "{:?}",
        first.diagnostics
    );

    let mut sources = SourceMap::default();
    assert_eq!(sources.add("flick.toml", ""), project.config_file);
    project.config.no_let_assert = true;
    let changed = analyze_with(&host, &mut sources, Some(&project), &roots, &mut cache);
    assert!(
        changed.diagnostics.iter().any(|d| d.code == codes::T027),
        "{:?}",
        changed.diagnostics
    );
    assert!(!Arc::ptr_eq(
        &first.modules[0].typing,
        &changed.modules[0].typing
    ));
}

#[cfg(feature = "ide")]
#[test]
fn an_inline_module_with_a_refined_type_compiles() {
    let text = "module A.Use exposing (port)\n\
                module Ports exposing (Port, default_port) =\n  \
                refined type Port = Int where fun n -> n > 0\n  \
                default_port : Port\n  let default_port = Port.prove 8080\n\
                port : Ports.Port\nlet port = Ports.default_port\n";
    let host = Memory(BTreeMap::from([("/p/src/A/Use.fl".into(), text.into())]));
    let mut sources = SourceMap::default();
    let project = library(&mut sources);
    let roots = [PathBuf::from("/p/src/A/Use.fl")];
    let output = run(
        &host,
        &mut sources,
        Some(&project),
        &roots,
        Mode::Compile,
        None,
        None,
    );
    assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
}

#[test]
fn standalone_check_of_inline_modules_rejects_a_private_builtin_import() {
    use crate::diagnostics::codes;
    use crate::source::SourceMap;

    let mut sources = SourceMap::default();
    let text = "module Probe exposing (page)\nimport List.Core\n\
                module Inner exposing (one) =\n  one : Int\n  let one = 1\n\
                page : Int\nlet page = Inner.one\n";
    let file = sources.add("Probe.fl", text);
    let diagnostics = crate::check(&sources, file);
    assert!(
        diagnostics.iter().any(|d| d.code == codes::R017),
        "{diagnostics:?}"
    );
}

include!("checking_tests_review.rs");
include!("checking_tests_review_boundaries.rs");

include!("checking_tests_ported_review.rs");
include!("checking_tests_ported_followup.rs");
include!("checking_tests_final_contracts.rs");
#[cfg(all(feature = "ide", feature = "native-project"))]
include!("checking_tests_ported_package.rs");

#[cfg(feature = "ide")]
include!("checking_tests_support.rs");

#[cfg(all(feature = "contracts", feature = "ide", feature = "native-project"))]
#[path = "checking_tests_evidence.rs"]
mod evidence;

#[cfg(all(feature = "ide", feature = "native-project"))]
#[path = "checking_tests_histories.rs"]
mod histories;

#[cfg(all(feature = "ide", feature = "native-project"))]
#[path = "checking_tests_clean_runs.rs"]
mod clean_runs;

#[cfg(all(feature = "ide", feature = "native-project"))]
#[path = "checking_tests_line_edits.rs"]
mod line_edits;

#[cfg(all(feature = "ide", feature = "native-project"))]
#[path = "checking_tests_names.rs"]
mod names;

#[cfg(all(feature = "ide", feature = "native-project"))]
#[path = "checking_tests_clear.rs"]
mod clear;
#[cfg(all(feature = "ide", feature = "native-project"))]
#[path = "checking_tests_deps.rs"]
mod deps;
#[cfg(all(feature = "ide", feature = "native-project"))]
#[path = "checking_tests_kept_code.rs"]
mod kept_code;
#[cfg(all(feature = "ide", feature = "native-project"))]
#[path = "checking_tests_package_order.rs"]
mod package_order;
#[cfg(all(feature = "ide", feature = "native-project"))]
#[path = "checking_tests_report.rs"]
mod report;
#[cfg(all(feature = "ide", feature = "native-project"))]
#[path = "checking_tests_restart.rs"]
mod restart;

#[cfg(all(feature = "ide", feature = "native-project"))]
#[path = "checking_tests_std.rs"]
mod std_prelude;

#[cfg(all(feature = "ide", feature = "native-project"))]
#[path = "checking_tests_unwritten.rs"]
mod unwritten;

#[cfg(all(feature = "ide", feature = "native-project"))]
#[path = "checking_tests_declared.rs"]
mod declared;

#[cfg(feature = "ide")]
include!("checking_tests_quantified_compat.rs");
