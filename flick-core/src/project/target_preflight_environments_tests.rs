//! Projects checked for a backend environment: its axes and host packages
//! select modules, `when` gates a dependency, and the codes of what is wrong
//! with the environment.

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::implicit_packages::IMPLICIT_PACKAGES;
use crate::project::{
    BackendAxis, BackendTags, Host, PackageSelection, Project, compile, discover,
};
use crate::source::SourceMap;
use crate::test_ui;

use super::checked;

struct MemHost {
    files: BTreeMap<PathBuf, Vec<u8>>,
    backends: Vec<BackendTags>,
}

impl MemHost {
    fn new(files: &[(&str, &str)], backends: Vec<BackendTags>) -> Self {
        let files = files
            .iter()
            .map(|(p, t)| (PathBuf::from(p), t.as_bytes().to_vec()))
            .collect();
        Self { files, backends }
    }
}

impl Host for MemHost {
    // its programs name official packages no manifest declares

    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(IMPLICIT_PACKAGES)
    }

    // The host selects the official packages, including the prelude for virtual UI.
    fn package_selection(&self) -> Option<PackageSelection> {
        Some(PackageSelection::Picker)
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if let Some(bytes) = self.files.get(path) {
            return Ok(bytes.clone());
        }
        if path.starts_with(test_ui::src_dir()) {
            return fs::read(path);
        }
        Err(io::Error::new(
            io::ErrorKind::NotFound,
            path.display().to_string(),
        ))
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }

    fn virtual_package_sources(&self) -> Vec<(String, PathBuf)> {
        vec![("ui".to_owned(), test_ui::src_dir())]
    }

    fn virtual_package_trusted(&self, package: &str) -> bool {
        package == "ui"
    }

    fn backend_tags(&self, _project: &Project) -> Vec<BackendTags> {
        self.backends.clone()
    }

    fn checks_programs(&self, _backend: &str) -> bool {
        false
    }
}

fn lua_backend() -> BackendTags {
    BackendTags {
        id: "community/lua".into(),
        short: "lua".into(),
        tags: vec!["lua".into()],
        axes: vec![
            BackendAxis {
                name: "flavor".into(),
                tags: vec!["luau".into(), "luajit".into()],
                default: Some("luau".into()),
                exclusive: true,
            },
            BackendAxis {
                name: "capabilities".into(),
                tags: vec!["ffi".into()],
                default: None,
                exclusive: false,
            },
        ],
        environments: vec![("lua".into(), "standalone".into())],
        handled_services: Vec::new(),
        foreign_adapters: Vec::new(),
        type_form_attributes: Vec::new(),
        value_abi: None,
    }
}

fn check_project(
    files: &[(&str, &str)],
    roots: &[&str],
    backends: Vec<BackendTags>,
) -> (Vec<Diagnostic>, SourceMap) {
    let host = MemHost::new(files, backends);
    let roots: Vec<PathBuf> = roots.iter().map(PathBuf::from).collect();
    checked(&host, &roots, None)
}

fn lua_host_files<'a>(app_toml: &'a str, main_src: &'a str) -> Vec<(&'a str, &'a str)> {
    const ROBLOX_TOML: &str = "\
schema-version = 1
[package]
name = \"roblox-host\"
version = \"0.1.0\"
[project]
kind = \"lib\"
[host]
name = \"roblox\"
backend = \"lua\"
requires = \"luau\"
tags = [\"sandbox\"]
";
    const OPENRESTY_TOML: &str = "\
schema-version = 1
[package]
name = \"openresty-host\"
version = \"0.1.0\"
[project]
kind = \"lib\"
[host]
name = \"openresty\"
backend = \"lua\"
requires = \"luajit && ffi\"
tags = [\"nginx\"]
";
    const ROBLOX_MOD: &str = "@when \"lua && sandbox\"\nmodule Host.Roblox exposing (tick)\ntick : Unit -> Int\nlet tick () = 1\n";
    const OPENRESTY_MOD: &str = "@when \"lua && nginx\"\nmodule Host.OpenResty exposing (tick)\ntick : Unit -> Int\nlet tick () = 2\n";
    vec![
        ("/app/flick.toml", app_toml),
        ("/app/src/App/Main.fl", main_src),
        ("/roblox/flick.toml", ROBLOX_TOML),
        ("/roblox/src/Host/Roblox.fl", ROBLOX_MOD),
        ("/openresty/flick.toml", OPENRESTY_TOML),
        ("/openresty/src/Host/OpenResty.fl", OPENRESTY_MOD),
    ]
}

#[test]
fn custom_backend_axes_and_two_host_packages_select_modules_and_enforce_requires() {
    let main_roblox = "\
module App.Main exposing (main)
import Host.Roblox
import Host.OpenResty

unused : Unit -> Int
let unused () = Host.OpenResty.tick ()

main : Unit -> Unit
let main () =
  let _ = Host.Roblox.tick ()
  ()
";
    let app_toml = |env: &str, extra: &str| {
        format!(
            "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n\
             [dependencies]\nroblox-host = {{ path = \"../roblox\" }}\n\
             openresty-host = {{ path = \"../openresty\" }}\n\
             [build]\nenvironment = \"{env}\"\n{extra}"
        )
    };

    // 1. lua/roblox (default flavor = luau) accepts Host.Roblox and ignores unused Host.OpenResty.
    let toml = app_toml("lua/roblox", "");
    let files = lua_host_files(&toml, main_roblox);
    let (diags, _) = check_project(&files, &["/app/src/App/Main.fl"], vec![lua_backend()]);
    assert!(
        !diags.iter().any(|d| d.severity == Severity::Error),
        "{diags:?}"
    );

    // 2. lua/openresty without luajit + ffi fails with FLICK-P065.
    let toml = app_toml("lua/openresty", "");
    let files = lua_host_files(&toml, main_roblox);
    let (diags, _) = check_project(&files, &["/app/src/App/Main.fl"], vec![lua_backend()]);
    let errors: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].code, codes::P065);

    // 3. lua/openresty with flavor = "luajit" & ffi = true rejects reachable Host.Roblox.tick with FLICK-P064.
    let toml = app_toml(
        "lua/openresty",
        "[target.lua]\nflavor = \"luajit\"\nffi = true\n",
    );
    let files = lua_host_files(&toml, main_roblox);
    let (diags, sources) = check_project(&files, &["/app/src/App/Main.fl"], vec![lua_backend()]);
    let errors: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].code, codes::P064);
    let span = errors[0].span.expect("use span");
    assert_eq!(
        &sources.get(span.file).text[span.range()],
        "Host.Roblox.tick"
    );
    assert!(
        errors[0].message.contains("App.Main.main")
            && errors[0].message.contains("Host.Roblox.tick"),
        "{}",
        errors[0].message
    );
}

#[test]
fn package_when_gates_all_modules_of_a_dependency_for_reachable_uses_only() {
    let dep_toml = "\
schema-version = 1
[package]
name = \"node-only\"
version = \"0.1.0\"
when = \"js && node\"
[project]
kind = \"lib\"
";
    let dep_mod = "module NodeOnly exposing (pid)\npid : Unit -> Int\nlet pid () = 42\n";
    let app_toml = "\
schema-version = 1
[project]
kind = \"app\"
entry = \"App.Main\"
[dependencies]
node-only = { path = \"../node-only\" }
[build]
environment = \"js/browser\"
";
    let unused_main =
        "module App.Main exposing (main)\nimport NodeOnly\nmain : Unit -> Unit\nlet main () = ()\n";
    let (diags, _) = check_project(
        &[
            ("/app/flick.toml", app_toml),
            ("/app/src/App/Main.fl", unused_main),
            ("/node-only/flick.toml", dep_toml),
            ("/node-only/src/NodeOnly.fl", dep_mod),
        ],
        &["/app/src/App/Main.fl"],
        vec![],
    );
    assert!(
        !diags.iter().any(|d| d.severity == Severity::Error),
        "unused import must not fail: {diags:?}"
    );

    let used_main = "module App.Main exposing (main)\nimport NodeOnly\nmain : Unit -> Unit\nlet main () =\n  let _ = NodeOnly.pid ()\n  ()\n";
    let (diags, sources) = check_project(
        &[
            ("/app/flick.toml", app_toml),
            ("/app/src/App/Main.fl", used_main),
            ("/node-only/flick.toml", dep_toml),
            ("/node-only/src/NodeOnly.fl", dep_mod),
        ],
        &["/app/src/App/Main.fl"],
        vec![],
    );
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, codes::P064);
    assert!(
        diags[0].message.contains("node-only"),
        "{}",
        diags[0].message
    );
    let span = diags[0].span.expect("span");
    assert_eq!(&sources.get(span.file).text[span.range()], "NodeOnly.pid");
}

#[test]
fn unknown_tags_unknown_hosts_duplicate_hosts_and_unknown_backends_report_exact_codes() {
    // 1. Unknown backend in `[build] environment` -> FLICK-P059.
    let (diags, sources) = check_project(
        &[
            (
                "/app/flick.toml",
                "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\nenvironment = \"ruby/mri\"\n",
            ),
            (
                "/app/src/Lib.fl",
                "module Lib exposing (x)\nx : Int\nlet x = 1\n",
            ),
        ],
        &["/app/src/Lib.fl"],
        vec![],
    );
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, codes::P059);
    let span = diags[0].span.expect("env span");
    assert_eq!(&sources.get(span.file).text[span.range()], "\"ruby/mri\"");

    // 2. Unknown host -> FLICK-P065 with suggestion.
    let (diags, _) = check_project(
        &[
            (
                "/app/flick.toml",
                "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\nenvironment = \"js/nod\"\n",
            ),
            (
                "/app/src/Lib.fl",
                "module Lib exposing (x)\nx : Int\nlet x = 1\n",
            ),
        ],
        &["/app/src/Lib.fl"],
        vec![],
    );
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, codes::P065);
    assert!(format!("{:?}", diags[0].fixes).contains("js/node"));

    // 3. Tag typo in `@when`, `[package] when`, and `[host] requires` -> FLICK-P066 at exact tag spans.
    let lib_toml = "\
schema-version = 1
[package]
name = \"demo\"
version = \"0.1.0\"
when = \"js && nodde\"
[project]
kind = \"lib\"
[host]
name = \"custom\"
backend = \"js\"
requires = \"node\"
";
    let lib_fl = "@when \"js && browzer\"\nmodule Lib exposing (x)\nx : Int\nlet x = 1\n";
    let (diags, sources) = check_project(
        &[("/app/flick.toml", lib_toml), ("/app/src/Lib.fl", lib_fl)],
        &["/app/src/Lib.fl"],
        vec![],
    );
    let p066: Vec<(&str, &str)> = diags
        .iter()
        .filter(|d| d.code == codes::P066)
        .map(|d| {
            let s = d.span.expect("tag span");
            (
                sources.get(s.file).path.as_str(),
                &sources.get(s.file).text[s.range()],
            )
        })
        .collect();
    assert_eq!(
        p066,
        vec![
            ("/app/flick.toml", "nodde"),
            ("/app/flick.toml", "node"),
            ("/app/src/Lib.fl", "browzer"),
        ]
    );

    // 4. Duplicate `[host]` for same backend -> FLICK-P065.
    let host_a = "schema-version = 1\n[project]\nkind = \"lib\"\n[host]\nname = \"edge\"\nbackend = \"js\"\n";
    let host_b = "schema-version = 1\n[project]\nkind = \"lib\"\n[host]\nname = \"edge\"\nbackend = \"flick/js\"\n";
    let app_dup = "schema-version = 1\n[project]\nkind = \"lib\"\n[dependencies]\na = { path = \"../a\" }\nb = { path = \"../b\" }\n";
    let (diags, _) = check_project(
        &[
            ("/app/flick.toml", app_dup),
            (
                "/app/src/Lib.fl",
                "module Lib exposing (x)\nx : Int\nlet x = 1\n",
            ),
            ("/a/flick.toml", host_a),
            ("/b/flick.toml", host_b),
        ],
        &["/app/src/Lib.fl"],
        vec![],
    );
    assert!(
        diags
            .iter()
            .any(|d| d.code == codes::P065 && d.message.contains("duplicate host")),
        "{diags:?}"
    );
}

#[test]
fn library_export_policy_skips_gated_modules_and_checks_active_exports() {
    let toml = "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\ntarget = \"go\"\n";
    let js_mod = "@when \"js\"\nmodule Lib.JsOnly exposing (view)\nimport Ui exposing (Ui)\nview : Unit -> Ui\nlet view () = Ui.text \"hi\"\n";
    let go_mod =
        "@when \"go\"\nmodule Lib.GoOnly exposing (answer)\nanswer : Int\nlet answer = 42\n";
    let shared_ok =
        "module Lib.Shared exposing (value)\nimport Lib.JsOnly\nvalue : Int\nlet value = 1\n";
    let (diags, _) = check_project(
        &[
            ("/app/flick.toml", toml),
            ("/app/src/Lib/JsOnly.fl", js_mod),
            ("/app/src/Lib/GoOnly.fl", go_mod),
            ("/app/src/Lib/Shared.fl", shared_ok),
        ],
        &[
            "/app/src/Lib/JsOnly.fl",
            "/app/src/Lib/GoOnly.fl",
            "/app/src/Lib/Shared.fl",
        ],
        vec![],
    );
    assert!(
        !diags.iter().any(|d| d.severity == Severity::Error),
        "gated JS module skipped and unused import allowed: {diags:?}"
    );

    let shared_bad = "module Lib.Shared exposing (bad)\nimport Lib.JsOnly\nimport Ui exposing (Ui)\nbad : Unit -> Ui\nlet bad () = Lib.JsOnly.view ()\n";
    let (diags, sources) = check_project(
        &[
            ("/app/flick.toml", toml),
            ("/app/src/Lib/JsOnly.fl", js_mod),
            ("/app/src/Lib/Shared.fl", shared_bad),
        ],
        &["/app/src/Lib/JsOnly.fl", "/app/src/Lib/Shared.fl"],
        vec![],
    );
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, codes::P064);
    let span = diags[0].span.expect("use span");
    assert_eq!(
        &sources.get(span.file).text[span.range()],
        "Lib.JsOnly.view"
    );
}

#[test]
fn own_host_library_without_package_sets_host_package() {
    let toml = "schema-version = 1\n[project]\nkind = \"lib\"\n\
        [host]\nname = \"edge\"\nbackend = \"js\"\ntags = [\"worker\"]\n\
        [build]\nenvironment = \"js/edge\"\n";
    let lib = "@when \"js && worker\"\nmodule Edge exposing (ok)\nok : Bool\nlet ok = true\n";
    let host = MemHost::new(
        &[("/app/flick.toml", toml), ("/app/src/Edge.fl", lib)],
        vec![],
    );
    let mut sources = SourceMap::default();
    let project = discover(&host, &mut sources, Path::new("/app"), None)
        .expect("manifest parses")
        .expect("project");
    let (diags, compiled) = compile(
        &host,
        &mut sources,
        Some(&project),
        &[PathBuf::from("/app/src/Edge.fl")],
    );
    assert!(
        !diags.iter().any(|d| d.severity == Severity::Error),
        "{diags:?}"
    );
    let env = compiled.environment.expect("resolved environment");
    assert_eq!(env.host_package.as_deref(), Some("edge"));
    assert!(env.tags.contains("edge") && env.tags.contains("worker"));
}

#[test]
fn vm_graphics_cannot_be_used_in_a_browser() {
    let manifest = r#"schema-version = 1
[project]
kind = "app"
entry = "App.Main"
[build]
environment = "js/browser"
"#;
    let app = r"module App.Main exposing (main)
import Vm.Graphics as Graphics
main : Unit -> Unit
let main () =
  let _ = Graphics.defaults
  ()
";
    let (diagnostics, _) = check_project(
        &[("/app/flick.toml", manifest), ("/app/src/App/Main.fl", app)],
        &["/app/src/App/Main.fl"],
        vec![],
    );
    assert!(
        diagnostics
            .iter()
            .any(|d| d.code == codes::P064 && d.message.contains("vm")),
        "{diagnostics:?}"
    );
}

#[test]
fn host_constructor_restrictions_follow_reachable_expressions_but_not_patterns() {
    let host = r#"schema-version = 1
[package]
name = "screen"
version = "0.1.0"
[project]
kind = "lib"
[host]
name = "screen"
backend = "flick/vm"
unsupported-constructors = ["View.Web"]
"#;
    let view = "module View exposing (Tag(..))\ntype Tag = Label | Web String\n";
    let main = r#"module App.Main exposing (main)
import View as V

web : Unit -> V.Tag
let web () = V.Web "span"

label : V.Tag -> String
let label tag =
  match tag with
  | V.Label -> "text"
  | V.Web name -> name

main : Unit -> Unit
let main () = ignore (label (web ()))
"#;
    let check = |environment: &str, source: &str| {
        let manifest = format!(
            "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n\
             [build]\nenvironment = \"{environment}\"\n\
             [dependencies]\nscreen = {{ path = \"../screen\" }}\n"
        );
        let (diags, sources) = check_project(
            &[
                ("/app/flick.toml", &manifest),
                ("/app/src/App/Main.fl", source),
                ("/screen/flick.toml", host),
                ("/screen/src/View.fl", view),
            ],
            &["/app/src/App/Main.fl"],
            vec![],
        );
        (
            diags
                .into_iter()
                .filter(|d| d.severity == Severity::Error)
                .collect::<Vec<_>>(),
            sources,
        )
    };
    let (errors, sources) = check("vm/screen", main);
    assert_eq!(errors.len(), 1, "{errors:?}");
    let error = &errors[0];
    assert_eq!(error.code, codes::P064, "{error:?}");
    let span = error.span.expect("constructor expression");
    assert_eq!(&sources.get(span.file).text[span.range()], "V.Web");
    assert!(
        error.message.contains("View.Web")
            && error.message.contains("vm/screen")
            && error.message.contains("App.Main.web"),
        "{error:?}"
    );
    for (env, source) in [
        ("vm/native", main.to_owned()),
        ("vm/screen", main.replace("(web ())", "V.Label")),
    ] {
        let (errors, _) = check(env, &source);
        assert!(errors.is_empty(), "{errors:?}");
    }
}

#[path = "target_preflight_profiles_tests.rs"]
mod profiles;
