//! A build has its modules in one order and of one package, whether it
//! checked its packages or took them from an earlier run.

use super::super::{CachedModule, Output, PackageCache};
use super::*;
use crate::source::Span;

/// Builds `/p/src/A/Use.fl` of a project that depends on the package `/lib`.
fn build(files: &[(&str, &str)], saved: &dyn Fn(&str) -> Option<Vec<CachedModule>>) -> Output {
    let manifest = (
        "/lib/flick.toml",
        "schema-version = 1\n[project]\nkind = \"lib\"\n",
    );
    let host = Memory(
        (files.iter().chain([&manifest]))
            .map(|(path, text)| (PathBuf::from(path), (*text).to_owned()))
            .collect(),
    );
    let mut sources = SourceMap::default();
    let mut project = library(&mut sources);
    project.config.dependencies.push(Dependency {
        name: "lib".into(),
        source: Source::Path("../lib".into()),
        span: Span::new(project.config_file, 0, 0),
    });
    let packages = PackageCache {
        salt: "order",
        identity: &|_, _, _| Some("one".to_owned()),
        saved,
    };
    run(
        &host,
        &mut sources,
        Some(&project),
        &[PathBuf::from("/p/src/A/Use.fl")],
        Mode::Compile,
        None,
        Some(&packages),
    )
}

/// The packages of a build, as a host saves them.
fn save(output: Output) -> BTreeMap<String, Vec<u8>> {
    (output.fresh.into_iter())
        .map(|p| (p.key, serde_json::to_vec(&p.modules).expect("a package")))
        .collect()
}

#[test]
fn a_template_of_a_package_is_of_that_package() {
    let files = [
        (
            "/lib/src/Lib/Kinds.fl",
            "module Lib.Kinds exposing (Input, Output)\ntype module Input =\n  seed : Int\ntype module Output =\n  answer : Int\n",
        ),
        (
            "/lib/src/Lib/Make.fl",
            "module Lib.Make(K : Lib.Kinds.Input) : Lib.Kinds.Output\nanswer : Int\nlet answer = K.seed + 1\n",
        ),
        (
            "/p/src/A/Seed.fl",
            "module A.Seed exposing (seed)\nseed : Int\nlet seed = 4\n",
        ),
        (
            "/p/src/A/Use.fl",
            "module A.Use exposing (use)\nmodule Made = Lib.Make(A.Seed)\nuse : Int\nlet use = Made.answer\n",
        ),
    ];
    let owned = |output: &Output| {
        assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
        let modules = &output.compilation.modules;
        assert!(modules.iter().any(|m| m.name == "Lib.Make"));
        for m in modules {
            assert_eq!(m.ir.package(), m.package.as_deref(), "{}", m.name);
        }
    };
    let cold = build(&files, &|_| None);
    owned(&cold);
    let packages = save(cold);
    owned(&build(&files, &|key| {
        serde_json::from_slice(packages.get(key)?).ok()
    }));
}

#[test]
fn modules_have_one_order_with_and_without_saved_packages() {
    let files = [
        (
            "/lib/src/Lib/Top.fl",
            "module Lib.Top exposing (top)\nimport Lib.Mid exposing (mid)\nimport Lib.Alpha exposing (alpha)\ntop : Int\nlet top = mid + alpha\n",
        ),
        (
            "/lib/src/Lib/Mid.fl",
            "module Lib.Mid exposing (mid)\nimport Lib.Zed exposing (zed)\nmid : Int\nlet mid = zed\n",
        ),
        (
            "/lib/src/Lib/Zed.fl",
            "module Lib.Zed exposing (zed)\nzed : Int\nlet zed = 1\n",
        ),
        (
            "/lib/src/Lib/Alpha.fl",
            "module Lib.Alpha exposing (alpha)\nalpha : Int\nlet alpha = 2\n",
        ),
        (
            "/p/src/A/Use.fl",
            "module A.Use exposing (use)\nimport Lib.Top exposing (top)\nimport A.Late exposing (late)\nuse : Int\nlet use = top + late\n",
        ),
        (
            "/p/src/A/Late.fl",
            "module A.Late exposing (late)\nlate : Int\nlet late = 3\n",
        ),
    ];
    let names = |output: &Output| -> Vec<String> {
        (output.compilation.modules.iter())
            .map(|m| m.name.clone())
            .collect()
    };
    let cold = build(&files, &|_| None);
    assert!(cold.diagnostics.is_empty(), "{:?}", cold.diagnostics);
    let order = names(&cold);
    let packages = save(cold);
    let warm = build(&files, &|key| {
        serde_json::from_slice(packages.get(key)?).ok()
    });
    assert!(warm.fresh.is_empty(), "the package was checked again");
    assert_eq!(names(&warm), order);
    let expected = [
        "A.Use",
        "A.Late",
        "Lib.Alpha",
        "Lib.Mid",
        "Lib.Top",
        "Lib.Zed",
    ];
    assert_eq!(order, expected);
}
