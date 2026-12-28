//! Compiler `ModuleCache` reuse and invalidation under `@inline` hint-only
//! and imported body-only edits (#2094).

use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};

use flick_backend_support::EffectBridge;

use super::{find_artifact, project_of};
use crate::build::{self, Extras, Settings};
use crate::codegen::Labels;
use crate::diagnostics::Severity;
use crate::implicit_packages::IMPLICIT_PACKAGES;
use crate::project::{self, Host, ModuleCache};
use crate::source::{FileId, SourceMap};

struct MemHost(BTreeMap<PathBuf, Vec<u8>>);

impl Host for MemHost {
    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(IMPLICIT_PACKAGES)
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.0
            .get(path)
            .cloned()
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, path.display().to_string()))
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

fn emit_release_js_with_cache(
    lib_src: &str,
    app_src: &str,
    cache: Option<&mut ModuleCache>,
) -> String {
    let mut map = BTreeMap::new();
    map.insert(PathBuf::from("src/Lib.fl"), lib_src.as_bytes().to_vec());
    map.insert(PathBuf::from("src/Main.fl"), app_src.as_bytes().to_vec());
    let host = MemHost(map);
    let mut sources = SourceMap::default();
    let project = project_of(&mut sources);
    let roots = [PathBuf::from("src/Main.fl")];
    let (diags, compilation, _) = project::compile_for(
        &host,
        &mut sources,
        Some(&project),
        &roots,
        None,
        None,
        cache,
    );
    let errs: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errs.is_empty(), "compile errors: {errs:#?}");

    let entries = [("main".to_owned(), "Main".to_owned())];
    let source_path = |f: FileId| format!("file:{}", f.index());
    let source_dir = |_: &str| Some(PathBuf::from("src"));
    let settings = Settings {
        package: None,
        entries: &entries,
        typescript: false,
        release: true,
        extras: Extras {
            dts: false,
            promise_facade: false,
            rt: false,
            schema_aot: false,
            labels: Labels::None,
        },
        source_path: &source_path,
        source_dir: &source_dir,
        out_dir: Path::new("dist"),
        root: None,
        backend: build::Backend::Rt,
        effect_bridge: EffectBridge::Absent,
        ui: None,
        runners: &[],
        environment: None,
    };
    let (js_out, js_diags) = build::emit(&compilation, &sources, &settings);
    assert!(js_diags.is_empty(), "js diagnostics: {js_diags:#?}");
    find_artifact(&js_out, "Main.js").to_owned()
}

#[test]
fn module_cache_matches_cold_release_across_hint_and_body_edits() {
    let app = "\
module Main exposing (other, known)

import Lib

other : Int -> Int
let other x = Lib.inc x

known : Int
let known = Lib.inc 41
";
    let steps = [
        (
            "module Lib exposing (inc)\n\ninc : Int -> Int\nlet inc = (+ 1)\n",
            false,
            "42",
        ),
        (
            "module Lib exposing (inc)\n\n@inline always\ninc : Int -> Int\nlet inc = (+ 1)\n",
            true,
            "42",
        ),
        (
            "module Lib exposing (inc)\n\n@inline never\ninc : Int -> Int\nlet inc = (+ 1)\n",
            false,
            "42",
        ),
        (
            "module Lib exposing (inc)\n\ninc : Int -> Int\nlet inc = (+ 1)\n",
            false,
            "42",
        ),
        (
            "module Lib exposing (inc)\n\n@inline\ninc : Int -> Int\nlet inc = (+ 2)\n",
            true,
            "43",
        ),
        (
            "module Lib exposing (inc)\n\n@inline never\ninc : Int -> Int\nlet inc = (+ 2)\n",
            false,
            "43",
        ),
    ];

    let mut warm_cache = ModuleCache::default();
    warm_cache.keep_ir(true);
    for (idx, (lib, expect_inlined, expect_known)) in steps.into_iter().enumerate() {
        let warm = emit_release_js_with_cache(lib, app, Some(&mut warm_cache));
        let cold = emit_release_js_with_cache(lib, app, None);
        assert_eq!(warm, cold, "step {idx}: warm ModuleCache vs cold build");
        assert_eq!(
            !warm.contains("Lib.inc("),
            expect_inlined,
            "step {idx} inline shape:\n{warm}"
        );
        assert!(
            warm.contains(&format!("export const known = {expect_known};")),
            "step {idx} folded constant:\n{warm}"
        );
    }
}

#[test]
fn optimize_only_edits_change_the_cached_callers_policy() {
    let lib = "module Lib exposing (mix)\n\n@inline\nmix : Int -> Int\nlet mix x = x * 3 + x * 5 + x * 7\n";
    let mut warm_cache = ModuleCache::default();
    warm_cache.keep_ir(true);
    for mode in ["speed", "size", "none", "speed"] {
        let app = format!(
            "module Main exposing (result)\n\nimport Lib\n\n@optimize({mode})\nresult : Int -> Int\nlet result x = Lib.mix x + 1\n"
        );
        let warm = emit_release_js_with_cache(lib, &app, Some(&mut warm_cache));
        let cold = emit_release_js_with_cache(lib, &app, None);
        assert_eq!(warm, cold, "{mode}");
        assert_eq!(warm.contains("Lib.mix("), mode != "speed", "{mode}: {warm}");
    }
}

/// Only the callee's mode changes. The dynamic call has no cross-module
/// `@inline` hint, so it stays in every mode. A projection and a call on
/// a constant can still disappear unless the callee requests `none`.
#[test]
fn optimize_provider_edits_invalidate_projections_and_constant_evaluation() {
    let app = "module Main exposing (result, known)

import Lib

@optimize(speed)
result : Int -> Int
let result n = Lib.inc n + Lib.score { score = n }

known : Int
let known = Lib.inc 41
";
    let mut cache = ModuleCache::default();
    cache.keep_ir(true);
    for mode in ["speed", "none", "size", "none", "speed"] {
        let lib = format!(
            "module Lib exposing (inc, score)

@optimize({mode})
inc : Int -> Int
let inc n = n + 1

@optimize({mode})
score : {{ score : Int }} -> Int
let score row = row.score
"
        );
        let js = emit_release_js_with_cache(&lib, app, Some(&mut cache));
        assert_eq!(js, emit_release_js_with_cache(&lib, app, None), "{mode}");
        let keep = mode == "none";
        assert!(js.contains("Lib.inc(n)"), "{mode}: {js}");
        assert_eq!(js.contains("Lib.inc(41)"), keep, "{mode}: {js}");
        assert_eq!(js.contains("Lib.score("), keep, "{mode}: {js}");
        assert_eq!(
            js.contains("export const known = 42;"),
            !keep,
            "{mode}: {js}"
        );
    }
}
