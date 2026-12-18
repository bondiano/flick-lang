use std::path::PathBuf;

use flick_core::project::{Project, config};
use flick_core::source::SourceMap;

use super::*;

fn project_from(toml: &str) -> Project {
    let mut sources = SourceMap::default();
    let file = sources.add("flick.toml", toml);
    Project {
        root: PathBuf::from("/project"),
        config: config::parse(toml, file).expect("valid config"),
        config_file: file,
        workspace: None,
    }
}

fn vm_project(table: &str) -> Project {
    project_from(&format!(
        "schema-version = 1\n[project]\nkind = \"lib\"\n[build]\ntarget = \"vm\"\n\
         [target.vm]\n{table}"
    ))
}

fn cli(options: &[(&str, &str)]) -> BTreeMap<String, Vec<String>> {
    options
        .iter()
        .map(|(key, value)| ((*key).to_owned(), vec![(*value).to_owned()]))
        .collect()
}

#[test]
fn resolve_tier_accepts_default_and_reference_and_rejects_invalid() {
    let default = VmTier::default_tier();
    assert_eq!(resolve_tier(None, None), Ok(default));
    let proj_default =
        project_from("schema-version = 1\n[project]\nkind = \"lib\"\n[build]\ntarget = \"vm\"\n");
    assert_eq!(resolve_tier(None, Some(&proj_default)), Ok(default));

    let proj = vm_project("tier = \"reference\"\n");
    assert_eq!(resolve_tier(None, Some(&proj)), Ok(VmTier::Reference));
    assert_eq!(resolve_tier(Some("reference"), None), Ok(VmTier::Reference));
    assert_eq!(resolve_tier(Some("engine"), Some(&proj)), Ok(default));

    let proj_engine = vm_project("tier = \"engine\"\n");
    assert_eq!(resolve_tier(None, Some(&proj_engine)), Ok(default));
    assert_eq!(
        resolve_tier(Some("reference"), Some(&proj_engine)),
        Ok(VmTier::Reference)
    );

    let bad_cli = resolve_tier(Some("enigne"), None).expect_err("bad cli tier");
    assert_eq!(bad_cli[0].code, codes::P058);
    assert!(
        bad_cli[0]
            .message
            .contains("expected `reference` or `engine`")
    );

    let bad_toml = vm_project("tier = \"3\"\n");
    let errs = resolve_tier(None, Some(&bad_toml)).expect_err("bad toml tier");
    assert_eq!(errs[0].code, codes::P058);
    assert!(errs[0].span.is_some());

    let unknown_key = vm_project("tire = \"reference\"\n");
    let errs = resolve_tier(None, Some(&unknown_key)).expect_err("unknown key");
    assert_eq!(errs[0].code, codes::P058);
    assert!(errs[0].span.is_some());
}

#[test]
fn native_switches_the_engine_and_reference_ignores_it() {
    let run = |cli_tier, options: &[(&str, &str)], project: Option<&Project>| {
        resolve_tier_with_options(Verb::Run, cli_tier, &cli(options), project)
    };
    assert_eq!(run(None, &[("native", "off")], None), Ok(VmTier::Engine));
    assert_eq!(
        run(None, &[("native", "on")], None),
        Ok(VmTier::EngineNative)
    );
    assert_eq!(
        run(Some("engine"), &[("native", "off")], None),
        Ok(VmTier::Engine)
    );
    assert_eq!(
        run(Some("reference"), &[("native", "on")], None),
        Ok(VmTier::Reference)
    );
    assert_eq!(
        run(None, &[("tier", "engine"), ("native", "on")], None),
        Ok(VmTier::EngineNative)
    );

    let off = vm_project("tier = \"engine\"\nnative = false\n");
    assert_eq!(run(None, &[], Some(&off)), Ok(VmTier::Engine));
    assert_eq!(
        run(None, &[("native", "on")], Some(&off)),
        Ok(VmTier::EngineNative)
    );
    let on = vm_project("native = true\n");
    assert_eq!(run(None, &[], Some(&on)), Ok(VmTier::EngineNative));
    let text = vm_project("native = \"yes\"\n");
    assert_eq!(
        run(None, &[], Some(&text)).expect_err("bad native")[0].code,
        codes::P058
    );
}

#[test]
fn every_tier_from_before_the_rename_names_its_replacement() {
    for (digit, cli, manifest) in [
        ("0", "--vm-tier reference", "tier = \"reference\""),
        (
            "1",
            "--vm-tier engine --native off",
            "tier = \"engine\"` and `native = false",
        ),
        ("2", "--vm-tier engine", "tier = \"engine\""),
    ] {
        for old in [digit.to_owned(), format!("tier{digit}")] {
            let errs = resolve_tier(Some(&old), None).expect_err("renamed tier");
            assert_eq!(errs[0].code, codes::P058);
            let message = &errs[0].message;
            assert!(
                message.contains(&format!("VM tier `{old}` was renamed")),
                "{message}"
            );
            assert!(message.contains(&format!("`{cli}`")), "{message}");
            assert!(message.contains(manifest), "{message}");

            let proj = vm_project(&format!("tier = \"{old}\"\n"));
            let errs = resolve_tier(None, Some(&proj)).expect_err("renamed manifest tier");
            assert!(errs[0].span.is_some());
            let flag = cli.replace("--vm-tier", "--tier");
            assert!(
                errs[0].message.contains(&format!("`{flag}`")),
                "{}",
                errs[0].message
            );
        }
    }
}
