//! A saved package tells the plugins of a run nothing, so one whose blocks
//! publish names for other modules is read from its sources each time.

use std::collections::BTreeMap;

use super::{host, library, roots, show};
use crate::project::load::{CachedModule, PackageCache, compile_with};
use crate::source::SourceMap;

#[test]
fn a_package_that_publishes_names_is_read_again() {
    let host = host(
        "module App.Main exposing (..)

import Other exposing (greeting)
import Pairs exposing (plugin heard)

told : String
let told = heard greeting

echo : String
let echo = greeting
",
    );
    host.write(
        "/other/flick.toml",
        "schema-version = 1\n[project]\nkind = \"lib\"\n[dependencies]\npairs = { path = \"../pairs\" }\n",
    );
    host.write(
        "/other/src/Other.fl",
        "module Other exposing (..)\n\nimport Pairs exposing (plugin note)\n\nnote greeting \"hello\"\n",
    );
    let run = |saved: &BTreeMap<String, Vec<CachedModule>>| {
        let mut sources = SourceMap::default();
        let project = library(&mut sources);
        let cache = PackageCache {
            salt: "one",
            identity: &|_, dir, _| Some(dir.display().to_string()),
            saved: &|key| saved.get(key).cloned(),
        };
        let (diagnostics, _, fresh) = compile_with(
            &host,
            &mut sources,
            Some(&project),
            &roots(),
            Some(&cache),
            None,
            None,
        );
        let shown: Vec<String> = diagnostics.iter().map(|d| show(&sources, d)).collect();
        assert!(shown.is_empty(), "{shown:?}");
        (fresh.into_iter().map(|f| (f.key, f.modules))).collect::<BTreeMap<_, _>>()
    };
    let saved = run(&BTreeMap::new());
    let names: Vec<&str> = (saved.values().flatten())
        .map(|m| m.name.as_str())
        .collect();
    assert_eq!(names, ["Pairs"]);
    run(&saved);
}
