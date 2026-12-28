use super::*;
use crate::diagnostics::{Diagnostic, codes};
use crate::source::SourceMap;
use crate::types::{ProviderLists, RequireSignatures, ShortFunctions, Thresholds};

#[path = "config_backend_tests.rs"]
mod backend;
#[path = "config_host_tests.rs"]
mod host;
#[path = "config_target_tests.rs"]
mod targets;

fn parse_text(text: &str) -> Result<Config, Diagnostic> {
    let mut sources = SourceMap::default();
    let file = sources.add("flick.toml", text);
    parse(text, file)
}

#[test]
fn spec_example_parses_with_defaults() {
    let config = parse_text(
        "schema-version = 1\n[project]\nkind = \"app\"\nsource-dir = \"src\"\ntest-dir = \"test\"\n\
         entry = \"App.Main\"\n[build]\nout-dir = \"dist\"\nprofile = \"debug\"\n\
         labels = \"all\"\n",
    )
    .expect("valid");
    assert_eq!(config.kind, Kind::App);
    let named: Vec<_> = config
        .entries
        .iter()
        .map(|e| (e.name.as_str(), e.module.as_str()))
        .collect();
    assert_eq!(named, [("main", "App.Main")]);
    assert_eq!(config.build, Build::default());
    assert!(config.targets.is_empty());
    let lib = parse_text("schema-version = 1\n[project]\nkind = \"lib\"\n").expect("valid");
    assert_eq!(
        (
            lib.source_dir.as_str(),
            lib.test_dir.as_str(),
            lib.proof_dir.as_str()
        ),
        ("src", "test", "proofs")
    );
    assert_eq!(lib.sql_dialect, "postgresql");
    assert!(lib.no_let_assert);
    let strict =
        parse_text("schema-version = 1\n[project]\nkind = \"lib\"\n[lint]\nno-let-assert = true\n");
    assert!(strict.expect("valid").no_let_assert);
    let components = parse_text(
        "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\nlabels = \"components\"\n",
    );
    assert_eq!(components.expect("valid").build.labels, Labels::Components);
}

#[test]
fn let_assert_requires_an_explicit_opt_in() {
    assert!(Config::default().checked().no_let_assert);
    assert!(Checked::default().no_let_assert);
    let manifest = "schema-version = 1\n[project]\nkind = \"lib\"\n[lint]\nmax-params = 3\n";
    assert!(parse_text(manifest).expect("valid").checked().no_let_assert);
    let allowed = parse_text(&format!("{manifest}no-let-assert = false\n")).expect("valid");
    assert!(!allowed.checked().no_let_assert);
}

#[test]
fn several_entries_by_name() {
    let config = parse_text(
        "schema-version = 1\n[project]\nkind = \"app\"\nentries = { server = \"App.Server\", cli-2 = \"App.Cli\" }\n",
    )
    .expect("valid");
    let named: Vec<_> = config
        .entries
        .iter()
        .map(|e| (e.name.as_str(), e.module.as_str()))
        .collect();
    assert_eq!(named, [("cli-2", "App.Cli"), ("server", "App.Server")]);
}

#[test]
fn an_entry_takes_its_runner_or_the_project_s() {
    let config = parse_text(
        "schema-version = 1\n[project]\nkind = \"app\"\nrunner = \"Runner.Node\"\nentries = { web = { module = \"App.Web\", runner = \"Runner.Cloudflare\" }, cli = \"App.Cli\" }\n",
    )
    .expect("valid");
    let runners: Vec<_> = config
        .entries
        .iter()
        .map(|e| (e.module.as_str(), e.runner.as_ref().map(|r| r.0.as_str())))
        .collect();
    assert_eq!(
        runners,
        [
            ("App.Cli", Some("Runner.Node")),
            ("App.Web", Some("Runner.Cloudflare"))
        ]
    );
    let err = parse_text(
        "schema-version = 1\n[project]\nkind = \"app\"\nentries = { web = { module = \"App.Web\", host = \"x\" } }\n",
    )
    .expect_err("unknown key");
    assert!(
        err.message.starts_with("entry `web` is a module name"),
        "{}",
        err.message
    );
}

#[test]
fn an_entry_runs_on_a_server_unless_its_target_is_the_client() {
    let config = parse_text(
        "schema-version = 1\n[project]\nkind = \"app\"\nentries = { web = { module = \"App.Web\", target = \"client\" }, api = { module = \"App.Api\", target = \"server\" }, cli = \"App.Cli\" }\n",
    )
    .expect("valid");
    let clients: Vec<_> = config
        .entries
        .iter()
        .map(|e| (e.name.as_str(), e.client))
        .collect();
    assert_eq!(clients, [("api", false), ("cli", false), ("web", true)]);
    let err = parse_text(
        "schema-version = 1\n[project]\nkind = \"app\"\nentries = { web = { module = \"App.Web\", target = \"browser\" } }\n",
    )
    .expect_err("unknown target");
    assert_eq!(err.code, codes::P005);
}

#[test]
fn sql_dialect() {
    let pg = parse_text(
        "schema-version = 1\n[project]\nkind = \"lib\"\n[sql]\ndialect = \"postgresql\"\n",
    )
    .expect("valid");
    assert_eq!(pg.sql_dialect, "postgresql");
    let sqlite =
        parse_text("schema-version = 1\n[project]\nkind = \"lib\"\n[sql]\ndialect = \"sqlite\"\n")
            .expect("valid");
    assert_eq!(sqlite.sql_dialect, "sqlite");
    let err =
        parse_text("schema-version = 1\n[project]\nkind = \"lib\"\n[sql]\ndialect = \"oracle\"\n")
            .expect_err("unsupported");
    assert_eq!(
        err.message,
        "the SQL dialect `oracle` is not supported yet; supported: `postgresql`, `sqlite`"
    );
    let err = parse_text(
        "schema-version = 1\n[project]\nkind = \"lib\"\n[sql]\ndialect = \"postgres\"\n",
    )
    .expect_err("unknown");
    assert_eq!(
        err.message,
        "unknown SQL dialect `postgres`; known: `postgresql`, `mysql`, `sqlite`, `clickhouse`, `oracle`"
    );
}

#[test]
fn rejects_with_spans() {
    let cases = [
        (
            "schema-version = 1\n[project]\nkind = \"lib\"\nsrc = \"x\"\n",
            codes::P005,
            "src",
        ),
        (
            "schema-version = 1\n[project]\nkind = \"tool\"\n",
            codes::P005,
            "\"tool\"",
        ),
        (
            "schema-version = 1\n[project]\nkind = \"app\"\n",
            codes::P007,
            "",
        ),
        (
            "schema-version = 2\n[project]\nkind = \"lib\"\n",
            codes::P006,
            "2",
        ),
        (
            "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"A\"\nentries = { b = \"B\" }\n",
            codes::P005,
            "{ b = \"B\" }",
        ),
        (
            "schema-version = 1\n[project]\nkind = \"app\"\nentries = { Server = \"B\" }\n",
            codes::P005,
            "{ Server = \"B\" }",
        ),
        (
            "schema-version = 1\n[project]\nkind = \"app\"\nentries = {}\n",
            codes::P007,
            "{}",
        ),
        ("[project]\nkind = \"lib\"\n", codes::P006, ""),
        (
            "schema-version = 1\n[build]\nprofile = \"turbo\"\n[project]\nkind = \"lib\"\n",
            codes::P005,
            "\"turbo\"",
        ),
        ("schema-version = 1\n[project\n", codes::P005, ""),
        (
            "schema-version = 1\n[project]\nkind = \"lib\"\n[lint]\nallow = [\"FLICK-T999\"]\n",
            codes::P005,
            "\"FLICK-T999\"",
        ),
        (
            "schema-version = 1\n[project]\nkind = \"lib\"\n[sql]\ndialect = \"mysql\"\n",
            codes::P022,
            "\"mysql\"",
        ),
        (
            "schema-version = 1\n[project]\nkind = \"lib\"\n[sql]\ndialect = \"pg\"\n",
            codes::P023,
            "\"pg\"",
        ),
        (
            "schema-version = 1\n[project]\nkind = \"lib\"\n[sql]\nname = \"x\"\n",
            codes::P005,
            "name",
        ),
    ];
    for (text, code, spanned) in cases {
        let err = parse_text(text).expect_err(text);
        assert_eq!(err.code, code, "{text}: {}", err.message);
        if !spanned.is_empty() {
            let span = err.span.expect("has a span");
            assert_eq!(&text[span.range()], spanned, "{text}");
        }
    }
}

#[test]
fn invalid_entry_name_diagnostic_is_backend_neutral() {
    let err =
        parse_text("schema-version = 1\n[project]\nkind = \"app\"\nentries = { Server = \"B\" }\n")
            .expect_err("uppercase entry name");
    assert_eq!(err.code, codes::P005);
    assert!(
        err.message.contains("`Server` is not an entry name"),
        "{}",
        err.message
    );
    assert!(
        !err.message.contains(".js") && !err.message.contains("flick-"),
        "entry-name diagnostic must stay backend-neutral: {}",
        err.message
    );
}

#[test]
fn lint_thresholds_default_and_override() {
    let lib = |lint: &str| {
        parse_text(&format!(
            "schema-version = 1\n[project]\nkind = \"lib\"\n[lint]\n{lint}"
        ))
    };
    let defaults = lib("").expect("valid").thresholds;
    assert_eq!(defaults, Thresholds::default());
    assert_eq!(defaults.params, 4);
    let set = lib("max-function-lines = 30\nmax-nesting = 3\nmax-complexity = 7\nmax-params = 6\n");
    assert_eq!(
        set.expect("valid").thresholds,
        Thresholds {
            function_lines: 30,
            nesting: 3,
            complexity: 7,
            params: 6,
            short_functions: ShortFunctions::Require,
            provider_lists: ProviderLists::Require,
            require_signatures: RequireSignatures::Exported,
        }
    );
    assert_eq!(lib("max-params = 2").expect("valid").thresholds.params, 2);
    for invalid in ["0", "-1", "4294967296"] {
        let err = lib(&format!("max-params = {invalid}")).expect_err("not a positive u32");
        assert_eq!(err.code, codes::P005);
        assert!(
            err.message
                .contains("`[lint] max-params` is a positive integer")
        );
    }
    let named = |name: &str, limit: u64| {
        lib(&format!(
            "[lint.max-params-by-function]\n\"{name}\" = {limit}"
        ))
    };
    let config = named("My.Plugin.derive", 5).expect("named override");
    assert_eq!(config.thresholds.params, 4);
    assert_eq!(
        config.max_params_by_function,
        [("My.Plugin.derive".to_owned(), 5)]
    );
    for invalid in [
        "derive",
        "*.derive",
        ".derive",
        "Foo..derive",
        "Foo.Bar",
        "App.fun",
        "App.",
    ] {
        assert_eq!(
            named(invalid, 5).expect_err(invalid).code,
            codes::P005,
            "{invalid}"
        );
    }
    let zero = named("App.derive", 0).expect_err("zero per-function limit");
    assert_eq!(zero.code, codes::P005);
    let zero = lib("max-nesting = 0\n").expect_err("not positive");
    assert_eq!(zero.code, codes::P005);
    assert!(
        zero.message
            .contains("`[lint] max-nesting` is a positive integer")
    );
}

fn manifest(text: &str) -> Result<Manifest, Diagnostic> {
    let mut sources = SourceMap::default();
    let file = sources.add("flick.toml", text);
    parse_manifest(text, file)
}

#[test]
fn a_workspace_root_names_members_and_scripts() {
    let root = manifest(
        "schema-version = 1\n[workspace]\nmembers = [\"contract\", \"server\"]\n\
         [scripts]\nlint = [\"flick fmt --check\", \"flick check\"]\nci = [\"@lint\", \"flick test\"]\ntest = \"flick test\"\n",
    )
    .expect("valid");
    assert_eq!(root.project, None);
    assert_eq!(
        root.members,
        Some(vec!["contract".to_owned(), "server".to_owned()])
    );
    let scripts: Vec<_> = root
        .scripts
        .iter()
        .map(|s| (s.name.as_str(), s.steps.len()))
        .collect();
    assert_eq!(scripts, [("ci", 2), ("lint", 2), ("test", 1)]);
    let err =
        parse_text("schema-version = 1\n[workspace]\nmembers = []\n").expect_err("no project");
    assert_eq!(err.code, codes::P031);
}

#[test]
fn a_project_depends_on_libraries_by_path() {
    let config = parse_text(
        "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"Main\"\n[dependencies]\ncontract = { path = \"../contract\" }\n",
    )
    .expect("valid");
    let deps: Vec<_> = config
        .dependencies
        .iter()
        .map(|d| (d.name.as_str(), d.path().unwrap_or_default()))
        .collect();
    assert_eq!(deps, [("contract", "../contract")]);
}

#[test]
fn rejects_invalid_workspaces_and_scripts() {
    for (text, code) in [
        ("schema-version = 1\n", codes::P005),
        (
            "schema-version = 1\n[workspace]\nmembers = []\n[build]\ntarget = \"go\"\n",
            codes::P005,
        ),
        (
            "schema-version = 1\n[workspace]\nmembers = []\n[target.go]\ncgo = true\n",
            codes::P005,
        ),
        (
            "schema-version = 1\n[workspace]\nmembers = []\n[scripts]\nci = [\"@lint\"]\n",
            codes::P005,
        ),
        (
            "schema-version = 1\n[workspace]\nmembers = []\nexclude = []\n",
            codes::P005,
        ),
        (
            "schema-version = 1\n[workspace]\nmembers = []\n[plugins.sql]\nenv = [\"A\"]\n",
            codes::P005,
        ),
        (
            "schema-version = 1\n[project]\nkind = \"lib\"\n[dependencies]\nx = { verison = \"1\" }\n",
            codes::P005,
        ),
        // a version alone names an official package, and `x` is none
        (
            "schema-version = 1\n[project]\nkind = \"lib\"\n[dependencies]\nx = { version = \"1\" }\n",
            codes::P032,
        ),
    ] {
        let err = manifest(text).expect_err(text);
        assert_eq!(err.code, code, "{text}: {}", err.message);
    }
}

#[test]
fn a_package_can_provide_the_flick_source_and_content_pin_of_its_plugin() {
    let source = |path: &str, digest: &str| {
        format!(
            "schema-version = 1\n[package]\nname = \"pairs\"\nversion = \"1.0.0\"\nplugin = \"guest.wasm\"\nplugin-source = \"{path}\"\nplugin-sha256 = \"{digest}\"\n[project]\nkind = \"lib\"\n"
        )
    };
    let digest = "b".repeat(64);
    assert!(parse_text(&source("author", &digest)).is_ok());
    assert!(parse_text(&source("../author", &digest)).is_err());
    assert!(parse_text(&source("author", "1234")).is_err());
}

#[test]
fn a_package_names_its_plugin_inside_itself() {
    let package = |plugin: &str| {
        parse_text(&format!(
            "schema-version = 1\n[package]\nname = \"pairs\"\nversion = \"1.0.0\"\nplugin = \"{plugin}\"\n[project]\nkind = \"lib\"\n"
        ))
    };
    let config = package("plugin/pairs.wasm").expect("valid");
    let plugin = config.package.and_then(|p| p.plugin);
    assert_eq!(plugin.as_deref(), Some("plugin/pairs.wasm"));
    for outside in ["../pairs.wasm", "/tmp/pairs.wasm", "a/../../b.wasm"] {
        let refused = package(outside).expect_err(outside);
        assert_eq!(refused.code, codes::P032, "{outside}");
    }
}

#[test]
fn a_package_names_the_directory_of_its_vm_plugin_inside_itself() {
    let package = |dir: &str| {
        parse_text(&format!(
            "schema-version = 1\n[package]\nname = \"pairs\"\nversion = \"1.0.0\"\nvm-plugin = \"{dir}\"\n[project]\nkind = \"lib\"\n"
        ))
    };
    let config = package("plugin/package").expect("valid");
    let dir = config.package.and_then(|p| p.vm_plugin);
    assert_eq!(dir.as_deref(), Some("plugin/package"));
    for outside in [".", "..", "../vm", "/tmp/vm"] {
        let refused = package(outside).expect_err(outside);
        assert_eq!(refused.code, codes::P032, "{outside}");
    }
}

#[test]
fn a_package_names_the_extensions_its_plugin_loads() {
    let package = |rest: &str| {
        parse_text(&format!(
            "schema-version = 1\n[package]\nname = \"protos\"\nversion = \"1.0.0\"\n{rest}\n[project]\nkind = \"lib\"\n"
        ))
    };
    let config = package("plugin = \"protos.wasm\"\nload = [\"proto\", \"pb2\"]").expect("valid");
    assert_eq!(
        config.package.map(|p| p.load),
        Some(vec!["proto".into(), "pb2".into()])
    );
    let config = package("plugin = \"protos.wasm\"\nhooks = [\"emit\", \"ir\"]").expect("valid");
    assert_eq!(
        config.package.map(|p| p.hooks),
        Some(vec!["emit".into(), "ir".into()])
    );
    for refused in [
        "hooks = [\"emit\"]",
        "plugin = \"protos.wasm\"\nhooks = [\"render\"]",
        "load = [\"proto\"]",
        "plugin = \"protos.wasm\"\nload = [\".proto\"]",
        "plugin = \"protos.wasm\"\nload = [\"fl\"]",
        "plugin = \"protos.wasm\"\nload = [\"\"]",
    ] {
        let err = package(refused).expect_err(refused);
        assert_eq!(err.code, codes::P032, "{refused}: {}", err.message);
    }
}

#[test]
fn a_package_names_the_calls_its_plugin_watches() {
    let package = |rest: &str| {
        parse_text(&format!(
            "schema-version = 1\n[package]\nname = \"protos\"\nversion = \"1.0.0\"\n{rest}\n[project]\nkind = \"lib\"\n"
        ))
    };
    let config = package("plugin = \"protos.wasm\"\nwatch = [\"Jobs.Pending.queue\", \"*.parse\"]")
        .expect("valid");
    assert_eq!(
        config.package.map(|p| p.watch),
        Some(vec!["Jobs.Pending.queue".into(), "*.parse".into()])
    );
    // a service, by its signatures, and a tag, by the values it reaches
    let config =
        package("plugin = \"protos.wasm\"\nwatch = [\"Store.Read\", \"@maker\", \"@cell\"]")
            .expect("valid");
    assert_eq!(
        config.package.map(|p| p.watch),
        Some(vec!["Store.Read".into(), "@maker".into(), "@cell".into()])
    );
    for refused in [
        "watch = [\"Jobs.Pending.queue\"]",
        "plugin = \"protos.wasm\"\nwatch = [\"queue\"]",
        "plugin = \"protos.wasm\"\nwatch = [\"Queue\"]",
        "plugin = \"protos.wasm\"\nwatch = [\"@\"]",
        "plugin = \"protos.wasm\"\nwatch = [\"@unknown\"]",
        "plugin = \"protos.wasm\"\nwatch = [\"@Ui.maker\"]",
        "plugin = \"protos.wasm\"\nwatch = [\"ui.event.queue\"]",
        "plugin = \"protos.wasm\"\nwatch = [\"*.*\"]",
        "plugin = \"protos.wasm\"\nwatch = [\"\"]",
    ] {
        let err = package(refused).expect_err(refused);
        assert_eq!(err.code, codes::P032, "{refused}: {}", err.message);
    }
}
#[test]
fn a_project_grants_a_plugin_files_hosts_and_variables() {
    let with = |grants: &str| {
        parse_text(&format!(
            "schema-version = 1\n[project]\nkind = \"lib\"\n[plugins.sql]\n{grants}\n"
        ))
    };
    let config = with(
        "fs-read = [\"schema/\", \"db/extra.sql\"]\nnet = [\"db.example.com\", \"localhost:8080\", \"[::1]\", \"[2001:DB8::1]:443\"]\nenv = [\"SQL_TOKEN\"]",
    )
    .expect("valid");
    let sql = &config.plugins["sql"];
    assert_eq!(sql.fs_read, ["schema/", "db/extra.sql"]);
    assert_eq!(
        sql.net,
        [
            "db.example.com",
            "localhost:8080",
            "[::1]",
            "[2001:DB8::1]:443"
        ]
    );
    assert_eq!(sql.env, ["SQL_TOKEN"]);
    let empty = with("").expect("valid").plugins["sql"].clone();
    assert!(empty.span.is_some());
    assert_eq!(
        Grants {
            span: None,
            ..empty
        },
        Grants::default()
    );
    let disabled = with("disable = [\"sql\", \"Cli.Value\"]").expect("valid");
    assert_eq!(disabled.plugins["sql"].disable, ["sql", "Cli.Value"]);
    for wrong in [
        "fs-read = [\"../secrets\"]",
        "fs-read = [\"/etc/passwd\"]",
        "net = [\"https://db.example.com\"]",
        "net = [\"Db.example.com\"]",
        "net = [\"localhost:http\"]",
        "net = [\".\"]",
        "net = [\"-\"]",
        "net = [\"a..b\"]",
        "net = [\"db-.example.com\"]",
        "net = [\"::1\"]",
        "net = [\"[::1%eth0]\"]",
        "net = [\"[gggg::1]\"]",
        "net = [\"[::1]:99999\"]",
        "net = [\"[]\"]",
        "net = [\"[::1]:\"]",
        "env = [\"A-B\"]",
        "disable = [\"no such\"]",
        "disable = [\"Cli.\"]",
        "exec = [\"sh\"]",
    ] {
        let refused = with(wrong).expect_err(wrong);
        assert_eq!(refused.code, codes::P005, "{wrong}: {}", refused.message);
    }
}
