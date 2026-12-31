//! A build has its modules in one order, whether it checked its packages or
//! took them from an earlier run.

use super::super::{CachedModule, Output, PackageCache};
use super::*;
use crate::source::Span;

#[test]
fn modules_have_one_order_with_and_without_saved_packages() {
    let file = |path: &str, text: &str| (PathBuf::from(path), text.to_owned());
    let host = Memory(BTreeMap::from([
        file(
            "/lib/flick.toml",
            "schema-version = 1\n[project]\nkind = \"lib\"\n",
        ),
        file(
            "/lib/src/Lib/Top.fl",
            "module Lib.Top exposing (top)\nimport Lib.Mid exposing (mid)\nimport Lib.Alpha exposing (alpha)\ntop : Int\nlet top = mid + alpha\n",
        ),
        file(
            "/lib/src/Lib/Mid.fl",
            "module Lib.Mid exposing (mid)\nimport Lib.Zed exposing (zed)\nmid : Int\nlet mid = zed\n",
        ),
        file(
            "/lib/src/Lib/Zed.fl",
            "module Lib.Zed exposing (zed)\nzed : Int\nlet zed = 1\n",
        ),
        file(
            "/lib/src/Lib/Alpha.fl",
            "module Lib.Alpha exposing (alpha)\nalpha : Int\nlet alpha = 2\n",
        ),
        file(
            "/p/src/A/Use.fl",
            "module A.Use exposing (use)\nimport Lib.Top exposing (top)\nimport A.Late exposing (late)\nuse : Int\nlet use = top + late\n",
        ),
        file(
            "/p/src/A/Late.fl",
            "module A.Late exposing (late)\nlate : Int\nlet late = 3\n",
        ),
    ]));
    let build = |saved: &dyn Fn(&str) -> Option<Vec<CachedModule>>| {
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
    };
    let names = |output: &Output| -> Vec<String> {
        (output.compilation.modules.iter())
            .map(|m| m.name.clone())
            .collect()
    };
    let cold = build(&|_| None);
    assert!(cold.diagnostics.is_empty(), "{:?}", cold.diagnostics);
    let order = names(&cold);
    let packages: BTreeMap<String, Vec<u8>> = (cold.fresh.into_iter())
        .map(|p| (p.key, serde_json::to_vec(&p.modules).expect("a package")))
        .collect();
    let warm = build(&|key| serde_json::from_slice(packages.get(key)?).ok());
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
