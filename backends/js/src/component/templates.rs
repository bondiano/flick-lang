//! Project templates contributed by the official JavaScript backend (`flick/js`).

use std::fmt::Write as _;

use flick_backend::command::{self, File, Plan, TemplateDescriptor, TemplateRequest};

const RUNTIME: &str = "0.5.0";
const PNPM: &str = "12.16.1";
const REACT: &str = "19.3.1";
const VITE: &str = "8.3.5";
const ADAPTER_MANIFEST: &str = include_str!("../../../../packages/effect-ts/package.json");
const STD_MANIFEST: &str = include_str!("../../../../packages/std/flick.toml");

fn adapter_version() -> String {
    let manifest: serde_json::Value =
        serde_json::from_str(ADAPTER_MANIFEST).expect("adapter manifest");
    manifest["version"]
        .as_str()
        .expect("adapter version")
        .to_owned()
}

/// Default version of the official `std` package family, read from
/// `packages/std/flick.toml` so template dependencies stay decoupled from the
/// compiler version.
fn std_version() -> &'static str {
    let mut in_package = false;
    for line in STD_MANIFEST.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with('[') {
            in_package = trimmed == "[package]";
        } else if in_package
            && let Some(rest) = trimmed.strip_prefix("version")
            && let Some(rest) = rest.trim_start().strip_prefix('=')
            && let Some(quoted) = rest.trim().strip_prefix('"')
            && let Some(version) = quoted.strip_suffix('"')
        {
            return version;
        }
    }
    panic!("packages/std/flick.toml has no [package] version")
}

const FULLSTACK_ENTRIES: &str = "kind = \"app\"\nrunner = \"Runner.Node\"\nentries = { server = \"App.Server\", web = { module = \"App.Web\", runner = \"Runner.Browser\", target = \"client\" } }\n";

const FULLSTACK: [(&str, &str); 8] = [
    (
        "src/App/Todo.fl",
        include_str!("templates/fullstack/Todo.fl"),
    ),
    (
        "src/App/Store.fl",
        include_str!("templates/fullstack/Store.fl"),
    ),
    ("src/App/Api.fl", include_str!("templates/fullstack/Api.fl")),
    (
        "src/App/Server.fl",
        include_str!("templates/fullstack/Server.fl"),
    ),
    ("src/App/Web.fl", include_str!("templates/fullstack/Web.fl")),
    ("src/main.js", include_str!("templates/fullstack/main.js")),
    ("index.html", include_str!("templates/fullstack/index.html")),
    (
        "vite.config.mjs",
        include_str!("templates/fullstack/vite.config.mjs"),
    ),
];

const PLUGIN: [(&str, &str); 6] = [
    ("src/Tagged.fl", include_str!("templates/plugin/Tagged.fl")),
    (
        "rust-toolchain.toml",
        include_str!("../../../../rust-toolchain.toml"),
    ),
    (
        "plugin/Cargo.toml",
        include_str!("templates/plugin/Cargo.toml.template"),
    ),
    ("plugin/src/lib.rs", include_str!("templates/plugin/lib.rs")),
    ("explain/T001.md", include_str!("templates/plugin/T001.md")),
    ("explain/T002.md", include_str!("templates/plugin/T002.md")),
];

const PLUGIN_PACKAGE: &str = "[package]\nname = \"NAME\"\nversion = \"0.1.0\"\nplugin = \"plugin.wasm\"\n\n[scripts]\nplugin = [\n  \"cargo build --manifest-path plugin/Cargo.toml --features guest --target wasm32-wasip2 --release\",\n  \"cp plugin/target/wasm32-wasip2/release/CRATE.wasm plugin.wasm\",\n]\n\n";

const AGENTS: &str = include_str!("templates/AGENTS.md.template");

/// The scripts of the canonical workflow: `flick run fix`, `lint`, `test`
/// and `ci`, which agents, hooks and CI run alike.
const SCRIPTS: &str = include_str!("templates/scripts.toml");

/// Workflow scripts for the Prelude-only library template (zero dependencies,
/// so no `Test` package).
const PRELUDE_SCRIPTS: &str = "fix = \"flick fmt\"\nlint = [\"flick fmt --check\", \"flick check --warnings-as-errors\"]\nci = [\"@lint\"]\n";

/// The strict short-function policy every project starts with.
const LINT: &str = "\n[lint]\nshort-functions = \"require\"\n";

const PLUGIN_AGENTS: &str = "- `flick run plugin` rebuilds `plugin.wasm` after a change in `plugin/`;\n  the compiler runs the component, not the Rust sources.\n";

const MAIN: &str = "module App.Main exposing (main)

import App.Greeting exposing (greet)
import Host

run : Unit ->{Host.Arguments, Host.Console} Unit
let run () =
  let name = Host.Arguments.args () |> List.head |> Option.with_default \"world\"
  Host.Console.stdout_line (greet name)

main : Unit ->{IO; AppError} Unit
let main () = provide (Layer.merge Host.arguments Host.console) { run () }
";

const CLI_MAIN: &str = "module App.Main exposing (main)

import App
import App.Greeting exposing (greet)
import Cli
import Host
import Platform

command : Cli.Command {Host.Console} none
let command = cli \"NAME\" {
  description \"Prints a greeting\"
  /// Print in capitals
  flag loud : Bool
  /// Who to greet
  arg name : String = \"world\"
  handle fun { loud; name } ->
    let text = greet name
    Platform.stdout_line (if loud then String.to_upper text else text)
}

main : Unit ->{Host.Arguments, Host.Console, Host.Environment, Async; AppError} Unit
let main () =
  try Cli.run_version \"0.1.0\" command (Platform.args ()) with
  | Cli.CliError message -> App.fail message
";

const GREETING: &str = "module Lib.Greeting exposing (greet)

/// A greeting for `name`.
greet : String -> String
let greet name = \"Hello, \" ++ name ++ \"!\"
";

const TEST: &str = "module Lib.GreetingTest

import Lib.Greeting exposing (greet)
import Test exposing (expect, to)

suite \"greet\" {
  test \"greets by name\" {
    expect (greet \"Ada\") |> to.equal \"Hello, Ada!\"
  }
}
";

pub(super) fn descriptors() -> Vec<TemplateDescriptor> {
    [
        ("app", "Application with `main`"),
        ("cli", "Command-line application with a `cli` block"),
        (
            "fullstack",
            "Server and browser page sharing `server fn` calls with Vite",
        ),
        ("lib", "Library package"),
        (
            "plugin",
            "Library with a compiler plugin crate in `plugin/`",
        ),
        (
            "prelude",
            "Minimal Prelude-only library with zero dependencies",
        ),
    ]
    .into_iter()
    .map(|(name, summary)| TemplateDescriptor {
        name: name.into(),
        summary: summary.into(),
    })
    .collect()
}

fn package_json(name: &str, compiler: &str, template: &str) -> String {
    let app = !matches!(template, "lib" | "plugin" | "prelude");
    let needs_effect = matches!(template, "cli" | "fullstack");
    let mut package = serde_json::json!({
        "name": name,
        "version": "0.1.0",
        "private": app,
        "type": "module",
        "packageManager": format!("pnpm@{PNPM}"),
        "dependencies": { "@flick-lang/runtime": RUNTIME },
        "flick": { "compiler": compiler },
    });
    if needs_effect {
        package["dependencies"]["@flick-lang/effect-ts"] = adapter_version().into();
    }
    if template == "fullstack" {
        let dependencies = &mut package["dependencies"];
        dependencies["react"] = REACT.into();
        dependencies["react-dom"] = REACT.into();
        package["devDependencies"] =
            serde_json::json!({ "@flick-lang/astro": RUNTIME, "vite": VITE });
    }
    format!("{package:#}\n")
}

/// `[dependencies]` of a template's manifest: `std` of the default `std`
/// release, and the official packages its modules import. Prelude-only
/// templates (`plugin`, `prelude`) declare no dependencies.
fn dependencies(template: &str, std_version: &str) -> String {
    let packages: &[&str] = match template {
        "cli" => &["std", "cli"],
        "fullstack" => &["std", "ui", "http", "void-http", "void-rpc", "void-browser"],
        "plugin" | "prelude" => &[],
        _ => &["std"],
    };
    if packages.is_empty() {
        return String::new();
    }
    let mut table = String::from("[dependencies]\n");
    for package in packages {
        let _ = writeln!(table, "{package} = \"{std_version}\"");
    }
    table.push('\n');
    table
}

pub(super) fn scaffold(request: &TemplateRequest) -> Result<Plan, Vec<command::Diagnostic>> {
    let template = request.template.as_str();
    if !matches!(
        template,
        "app" | "cli" | "fullstack" | "lib" | "plugin" | "prelude"
    ) {
        return Err(command::unknown_template(template, &descriptors()));
    }
    let name = request.name.as_str();
    let compiler = request.compiler.as_str();
    let app = !matches!(template, "lib" | "plugin" | "prelude");
    let project = match template {
        "lib" | "plugin" | "prelude" => "kind = \"lib\"\n",
        "fullstack" => FULLSTACK_ENTRIES,
        _ => "kind = \"app\"\nentry = \"App.Main\"\n",
    };
    let package_header = if template == "plugin" {
        let crate_name = format!("{name}_plugin").replace('-', "_");
        // the plugin's own script joins the workflow's in one table
        PLUGIN_PACKAGE
            .replace("NAME", name)
            .replace("CRATE", &crate_name)
            .replace("]\n\n", &format!("]\n{SCRIPTS}\n"))
    } else {
        String::new()
    };
    let scripts = match template {
        "plugin" => String::new(),
        "prelude" => format!("\n[scripts]\n{PRELUDE_SCRIPTS}"),
        _ => format!("\n[scripts]\n{SCRIPTS}"),
    };
    let dependencies = dependencies(template, std_version());
    let mut config = format!(
        "schema-version = 1\n\n{package_header}[project]\n{project}source-dir = \"src\"\ntest-dir = \"test\"\n\n{dependencies}[build]\nout-dir = \"dist\"\nprofile = \"debug\"\ntarget = \"js\"\n"
    );
    if matches!(template, "cli" | "fullstack") {
        config.push_str("\n[target.js]\nruntime = \"effect\"\n");
    }
    if template == "fullstack" {
        config.push_str("\n[tools]\n\"flick/js\" = [\"pnpm\", \"node\"]\n");
    } else {
        config.push_str("\n[tools]\n\"flick/js\" = [\"pnpm\"]\n");
    }
    config.push_str(&scripts);
    config.push_str(LINT);
    let mut files = vec![
        ("flick.toml", config),
        ("package.json", package_json(name, compiler, template)),
        (
            ".gitignore",
            "node_modules/\ndist/\n.flick/*\n!.flick/plugin-snapshots/\n".to_owned(),
        ),
        ("AGENTS.md", AGENTS.to_owned()),
    ];
    if template == "plugin" {
        files[2].1.push_str("plugin/target/\n");
        files[3].1.push_str(PLUGIN_AGENTS);
        files.extend(PLUGIN.iter().map(|(path, text)| {
            (
                *path,
                text.replace("NAME", name).replace("COMPILER", compiler),
            )
        }));
    } else if template == "fullstack" {
        files.extend(
            FULLSTACK
                .iter()
                .map(|(path, text)| (*path, text.replace("NAME", name))),
        );
    } else if app {
        let main = if template == "cli" {
            CLI_MAIN.replace("NAME", name)
        } else {
            MAIN.to_owned()
        };
        files.push(("src/App/Main.fl", main));
        files.push((
            "src/App/Greeting.fl",
            GREETING.replace("Lib.Greeting", "App.Greeting"),
        ));
        files.push((
            "test/App/GreetingTest.fl",
            TEST.replace("Lib.Greeting", "App.Greeting"),
        ));
    } else if template == "prelude" {
        files.push(("src/Lib/Greeting.fl", GREETING.to_owned()));
    } else {
        files.push(("src/Lib/Greeting.fl", GREETING.to_owned()));
        files.push(("test/Lib/GreetingTest.fl", TEST.to_owned()));
    }

    let mut plan = Plan::empty();
    plan.files = files
        .into_iter()
        .map(|(path, contents)| File {
            path: path.into(),
            bytes: contents.into_bytes(),
            executable: false,
        })
        .collect();
    let mut stdout = if template == "prelude" {
        format!(
            "Next: flick check (zero Flick package dependencies; run `flick install` for pnpm {PNPM} when building JS)\n"
        )
    } else {
        format!(
            "Next: flick install (it needs pnpm {PNPM}, the version this project pins; `flick doctor` checks the toolchain)\n"
        )
    };
    if template == "plugin" {
        stdout.push_str("Then: flick run plugin, which builds the plugin's component\n");
    }
    plan.stdout = stdout.into_bytes();
    Ok(plan)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn official_dependencies_pin_std_manifest_not_compiler_arg() {
        let request = TemplateRequest {
            name: "demo".into(),
            template: "lib".into(),
            compiler: "9.9.9".into(),
            init: false,
        };
        let plan = scaffold(&request).expect("lib plan");
        let manifest = str::from_utf8(
            &plan
                .files
                .iter()
                .find(|f| f.path == "flick.toml")
                .expect("manifest")
                .bytes,
        )
        .expect("utf8");
        assert!(manifest.contains(&format!("std = \"{}\"", std_version())));
        assert!(!manifest.contains("std = \"9.9.9\""));
    }

    #[test]
    fn plugin_and_prelude_declare_no_dependencies() {
        for template in ["plugin", "prelude"] {
            let request = TemplateRequest {
                name: "demo".into(),
                template: template.into(),
                compiler: "0.5.0".into(),
                init: false,
            };
            let plan = scaffold(&request).expect("plan");
            let manifest = str::from_utf8(
                &plan
                    .files
                    .iter()
                    .find(|f| f.path == "flick.toml")
                    .expect("manifest")
                    .bytes,
            )
            .expect("utf8");
            assert!(
                !manifest.contains("[dependencies]"),
                "{template}: {manifest}"
            );
        }
    }
}
