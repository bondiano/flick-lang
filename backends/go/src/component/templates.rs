//! Project templates contributed by the official Go backend (`flick/go`).

use std::fmt::Write as _;

use flick_backend::command::{self, File, Plan, TemplateDescriptor, TemplateRequest};

const STD_MANIFEST: &str = include_str!("../../../../packages/std/flick.toml");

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

const AGENTS: &str = include_str!("templates/AGENTS.md.template");

/// The scripts of the canonical workflow: `flick run fix`, `lint`, `test`
/// and `ci`, which agents, hooks and CI run alike.
const SCRIPTS: &str = include_str!("../../../js/src/component/templates/scripts.toml");

/// Workflow scripts for the Prelude-only library template (zero dependencies,
/// so no `Test` package).
const PRELUDE_SCRIPTS: &str = "fix = \"flick fmt\"\nlint = [\"flick fmt --check\", \"flick check --warnings-as-errors\"]\nci = [\"@lint\"]\n";

/// The strict short-function policy every project starts with.
const LINT: &str = "\n[lint]\nshort-functions = \"require\"\n";

const PLUGIN_AGENTS: &str = "- `flick run plugin` rebuilds `plugin.wasm` after a change in `plugin/`;\n  the compiler runs the component, not the Rust sources.\n";

const PLUGIN: [(&str, &str); 6] = [
    (
        "src/Tagged.fl",
        include_str!("../../../js/src/component/templates/plugin/Tagged.fl"),
    ),
    (
        "rust-toolchain.toml",
        include_str!("../../../../rust-toolchain.toml"),
    ),
    (
        "plugin/Cargo.toml",
        include_str!("../../../js/src/component/templates/plugin/Cargo.toml.template"),
    ),
    (
        "plugin/src/lib.rs",
        include_str!("../../../js/src/component/templates/plugin/lib.rs"),
    ),
    (
        "explain/T001.md",
        include_str!("../../../js/src/component/templates/plugin/T001.md"),
    ),
    (
        "explain/T002.md",
        include_str!("../../../js/src/component/templates/plugin/T002.md"),
    ),
];

const PLUGIN_PACKAGE: &str = "[package]\nname = \"NAME\"\nversion = \"0.1.0\"\nplugin = \"plugin.wasm\"\n\n[scripts]\nplugin = [\n  \"cargo build --manifest-path plugin/Cargo.toml --features guest --target wasm32-wasip2 --release\",\n  \"cp plugin/target/wasm32-wasip2/release/CRATE.wasm plugin.wasm\",\n]\n\n";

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
        ("app", "Application with `main` compiled as a Go executable"),
        (
            "cli",
            "Command-line application with a `cli` block compiled as a Go executable",
        ),
        ("lib", "Library targeting Go"),
        (
            "plugin",
            "Library with a compiler plugin crate in `plugin/`",
        ),
        (
            "prelude",
            "Minimal Prelude-only library targeting Go with zero dependencies",
        ),
    ]
    .into_iter()
    .map(|(name, summary)| TemplateDescriptor {
        name: name.into(),
        summary: summary.into(),
    })
    .collect()
}

/// `[dependencies]` of a template's manifest: `std` of the default `std`
/// release, and the official packages its modules import. Prelude-only
/// templates (`plugin`, `prelude`) declare no dependencies.
fn dependencies(template: &str, std_version: &str) -> String {
    let packages: &[&str] = match template {
        "cli" => &["std", "cli"],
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
    if !matches!(template, "app" | "cli" | "lib" | "plugin" | "prelude") {
        return Err(command::unknown_template(template, &descriptors()));
    }
    let name = request.name.as_str();
    let compiler = request.compiler.as_str();
    let app = matches!(template, "app" | "cli");
    let project = if app {
        "kind = \"app\"\nentry = \"App.Main\"\n"
    } else {
        "kind = \"lib\"\n"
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
    let config = format!(
        "schema-version = 1\n\n{package_header}[project]\n{project}source-dir = \"src\"\ntest-dir = \"test\"\n\n{dependencies}[build]\nout-dir = \"dist\"\nprofile = \"debug\"\ntarget = \"go\"\n\n[tools]\n\"flick/go\" = [\"go\"]\n{scripts}{LINT}"
    );
    let mut files = vec![
        ("flick.toml", config),
        (
            ".gitignore",
            "dist/\n.flick/*\n!.flick/plugin-snapshots/\n".to_owned(),
        ),
        ("AGENTS.md", AGENTS.to_owned()),
    ];
    if template == "plugin" {
        files[1].1.push_str("plugin/target/\n");
        files[2].1.push_str(PLUGIN_AGENTS);
        files.extend(PLUGIN.iter().map(|(path, text)| {
            (
                *path,
                text.replace("NAME", name).replace("COMPILER", compiler),
            )
        }));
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
    let stdout = match template {
        "app" | "cli" => "Next: flick run (needs Go on PATH; `flick test` runs the tests)\n",
        "lib" => "Next: flick test (needs Go on PATH)\n",
        "plugin" => {
            "Next: flick run plugin, which builds the plugin's component (needs Go on PATH for `flick test`)\n"
        }
        "prelude" => {
            "Next: flick check (zero Flick package dependencies; `flick build` needs Go on PATH)\n"
        }
        _ => unreachable!(),
    };
    plan.stdout = stdout.as_bytes().to_vec();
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
