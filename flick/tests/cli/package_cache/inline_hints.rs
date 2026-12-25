use std::fs;

use flick_core::iface;
use flick_ir::{Expr, ExprKind, InlineHint, ItemKind, Module, OptimizeMode, Program};

use super::{fetched, flick_output};

const GEO: &str = "module Geo exposing (Point, origin, shifted, scaled, by)

import Geo.Shift exposing (by)

type alias Point = { x : Float; y : Float }

origin : Point
let origin = { x = 0.0; y = 0.0 }

@inline
@optimize(speed)
shifted : Point -> Point
let shifted p = { x = by p.x; y = p.y }

@inline always
@optimize(size)
scaled : Float -> Point -> Point
let scaled k p = { x = k * p.x; y = twice p.y }

@inline never
twice : Float -> Float
let twice y = y + y
";

const SHIFT: &str = "module Geo.Shift exposing (by)

@inline never
@optimize(none)
by : Float -> Float
let by x = x + 1.0
";

const MAIN: &str = "module App.Main exposing (main, start)

import Host
import Platform
import Geo exposing (origin, shifted, scaled, by)

start : Float
let start = by (scaled 2.0 (shifted origin)).x

main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line (show start)
";

fn hint_of(module: &Module, name: &str) -> Option<InlineHint> {
    let found = module.items.iter().find_map(|item| match &item.kind {
        ItemKind::Value {
            name: n, inline, ..
        } if n == name => Some(*inline),
        _ => None,
    });
    found.unwrap_or_else(|| panic!("no value `{name}` in {}", module.name))
}

fn calls(e: &Expr, out: &mut Vec<(String, String)>) {
    if let ExprKind::Global { module, name, .. } = &e.kind {
        out.push((module.clone(), name.clone()));
    }
    e.each_child(&mut |c| calls(c, out));
}

/// A library's `@inline` and `@optimize` hints reach the program the backend gets and the
/// interfaces a build writes, alike when the library is checked from its
/// sources and when it is taken from the saved modules, and a call through
/// a re-export names the function where it is defined.
#[test]
fn hints_of_a_library_survive_its_saved_modules_and_its_re_exports() {
    let (root, geo) = fetched("package-cache-inline-hints");
    fs::write(&geo, GEO).expect("package source");
    let sources = geo.parent().expect("package sources").to_path_buf();
    fs::write(sources.join("Geo/Shift.fl"), SHIFT).expect("package source");
    fs::write(root.join("app/src/App/Main.fl"), MAIN).expect("application");
    for stage in ["sources", "saved"] {
        if stage == "saved" {
            // the saved modules alone: had the run read the sources, it would fail
            fs::remove_dir_all(&sources).expect("remove the package sources");
        }
        let args = ["build", "--offline", "--target", "js", "--emit-ir=json"];
        let (status, stderr) =
            flick_output(&root, "cache", &[&args[..], &["--out-dir", stage]].concat());
        assert_eq!(status, Some(0), "{stage}: {stderr}");
        let dist = root.join("app").join(stage);
        let text = fs::read_to_string(dist.join("program.ir.json")).expect("the IR");
        let program = Program::from_json(&text).expect("a program of this version");
        let module = |name: &str| {
            let found = program.modules.iter().find(|m| m.name == name);
            found.unwrap_or_else(|| panic!("{stage}: no module `{name}`"))
        };
        let geo_ir = module("Geo");
        assert_eq!(hint_of(geo_ir, "origin"), None, "{stage}");
        assert_eq!(
            hint_of(geo_ir, "shifted"),
            Some(InlineHint::Prefer),
            "{stage}"
        );
        assert_eq!(
            hint_of(geo_ir, "scaled"),
            Some(InlineHint::Always),
            "{stage}"
        );
        assert_eq!(hint_of(geo_ir, "twice"), Some(InlineHint::Never), "{stage}");
        assert_eq!(
            hint_of(module("Geo.Shift"), "by"),
            Some(InlineHint::Never),
            "{stage}"
        );
        for (owner, name, mode) in [
            ("Geo", "shifted", OptimizeMode::Speed),
            ("Geo", "scaled", OptimizeMode::Size),
            ("Geo.Shift", "by", OptimizeMode::None),
        ] {
            let item = module(owner)
                .items
                .iter()
                .find(|item| matches!(&item.kind, ItemKind::Value { name: n, .. } if n == name))
                .expect("function in cached IR");
            assert_eq!(item.optimize_mode(), Some(mode), "{stage}: {owner}.{name}");
        }
        let mut called = Vec::new();
        for item in &module("App.Main").items {
            item.each_body(&mut |body| calls(body, &mut called));
        }
        let by = ("Geo.Shift".to_owned(), "by".to_owned());
        assert!(called.contains(&by), "{stage}: {called:?}");
        assert!(
            !called.iter().any(|(m, n)| m == "Geo" && n == "by"),
            "{stage}: {called:?}"
        );

        let summaries = |name: &str| {
            let path = dist.join(format!("{}.iface", name.replace('.', "/")));
            let text = fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            let read = iface::read(&text, name).expect("a valid interface");
            read.abi.expect("summaries").values
        };
        let geo_iface = summaries("Geo");
        let hint = |name: &str| geo_iface.iter().find(|s| s.name == name).map(|s| s.inline);
        assert_eq!(hint("shifted"), Some(Some(InlineHint::Prefer)), "{stage}");
        assert_eq!(hint("scaled"), Some(Some(InlineHint::Always)), "{stage}");
        assert_eq!(hint("origin"), Some(None), "{stage}");
        // neither the private helper nor the re-export is summarized here
        assert_eq!(hint("twice"), None, "{stage}");
        assert_eq!(hint("by"), None, "{stage}");
        let shift = summaries("Geo.Shift");
        assert_eq!(shift.len(), 1, "{stage}: {shift:?}");
        assert_eq!(shift[0].inline, Some(InlineHint::Never), "{stage}");
        assert_eq!(shift[0].optimize, Some(OptimizeMode::None), "{stage}");
    }
}
