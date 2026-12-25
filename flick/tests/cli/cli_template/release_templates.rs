//! Release-style template checks: Prelude-only templates (`plugin`, `prelude`)
//! check and build offline with an empty package store and `FLICK_NO_CHECKOUT_STD=1`,
//! and `std`-dependent templates (`app`, `cli`, `lib`, `fullstack`) pin
//! `DEFAULT_STD_VERSION` and check cleanly against a seeded store.

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use flick_core::DEFAULT_STD_VERSION;
use flick_core::implicit_packages::official_packages;

use crate::common::{build_seed_dir, project};

fn release_cli(dir: &Path, store: &Path, seed: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(dir)
        .env("FLICK_NO_CHECKOUT_STD", "1")
        .env_remove("FLICK_STD_PATH")
        .env("FLICK_STORE", store)
        .env("XDG_CACHE_HOME", store.join("cache"))
        .env("FLICK_SEED_DIR", seed)
        .env_remove("NO_COLOR")
        .output()
        .expect("flick runs")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
fn prelude_only_templates_check_and_build_offline_with_zero_dependencies() {
    let store = project("tpl_prelude_empty_store", &[]);
    let empty_seed = project("tpl_prelude_empty_seed", &[]);
    fs::create_dir_all(&store).expect("store");
    fs::create_dir_all(&empty_seed).expect("seed");

    for target in ["js", "go"] {
        for template in ["plugin", "prelude"] {
            // `flick new`
            let root = project(&format!("tpl_new_{target}_{template}"), &[]);
            fs::create_dir_all(&root).expect("root");
            let created = release_cli(
                &root,
                &store,
                &empty_seed,
                &["new", "demo", "--target", target, "--template", template],
            );
            assert!(
                created.status.success(),
                "{target}/{template} new: {}",
                text(&created.stderr)
            );
            let dir = root.join("demo");
            let manifest = fs::read_to_string(dir.join("flick.toml")).expect("flick.toml");
            assert!(
                !manifest.contains("[dependencies]"),
                "{target}/{template} must declare zero dependencies:\n{manifest}"
            );
            for args in [
                &["check", "--warnings-as-errors", "--offline"][..],
                &["fmt", "--check"],
                &["build", "--offline", "--target", "vm"],
            ] {
                let out = release_cli(&dir, &store, &empty_seed, args);
                assert!(
                    out.status.success(),
                    "{target}/{template} {args:?}: {}",
                    text(&out.stderr)
                );
            }
            if template == "prelude" {
                assert!(
                    !dir.join("test").exists(),
                    "{target}/prelude must not scaffold Test-dependent files"
                );
                let ci = release_cli(&dir, &store, &empty_seed, &["run", "ci", "--offline"]);
                assert!(
                    ci.status.success(),
                    "{target}/prelude ci: {}",
                    text(&ci.stderr)
                );
            }

            // `flick init`
            let init_dir = project(&format!("tpl_init_{target}_{template}"), &[]);
            fs::create_dir_all(&init_dir).expect("init_dir");
            let inited = release_cli(
                &init_dir,
                &store,
                &empty_seed,
                &["init", "--target", target, "--template", template],
            );
            assert!(
                inited.status.success(),
                "{target}/{template} init: {}",
                text(&inited.stderr)
            );
            let checked = release_cli(
                &init_dir,
                &store,
                &empty_seed,
                &["check", "--warnings-as-errors", "--offline"],
            );
            assert!(
                checked.status.success(),
                "{target}/{template} init check: {}",
                text(&checked.stderr)
            );
        }
    }
}

#[test]
fn std_templates_pin_default_std_version_and_check_against_seeded_store() {
    let all_official: Vec<&str> = official_packages().collect();
    let seed = build_seed_dir(
        "tpl-seeded-store",
        &all_official,
        DEFAULT_STD_VERSION,
        |_, t| t,
    );
    let store = project("tpl-seeded-store-dir", &[]);
    fs::create_dir_all(&store).expect("store");

    let cases: &[(&str, &str, &[&str])] = &[
        ("js", "app", &["std"]),
        ("js", "cli", &["std", "cli"]),
        ("js", "lib", &["std"]),
        (
            "js",
            "fullstack",
            &["std", "ui", "http", "void-http", "void-rpc", "void-browser"],
        ),
        ("go", "app", &["std"]),
        ("go", "cli", &["std", "cli"]),
        ("go", "lib", &["std"]),
    ];

    for &(target, template, deps) in cases {
        let root = project(&format!("tpl_std_{target}_{template}"), &[]);
        fs::create_dir_all(&root).expect("root");
        let created = release_cli(
            &root,
            &store,
            &seed,
            &["new", "demo", "--target", target, "--template", template],
        );
        assert!(
            created.status.success(),
            "{target}/{template} new: {}",
            text(&created.stderr)
        );
        let dir = root.join("demo");
        let manifest = fs::read_to_string(dir.join("flick.toml")).expect("flick.toml");
        for dep in deps {
            let expected = format!("{dep} = \"{DEFAULT_STD_VERSION}\"");
            assert!(
                manifest.contains(&expected),
                "{target}/{template} missing `{expected}`:\n{manifest}"
            );
        }
        for args in [
            &["check", "--warnings-as-errors", "--offline"][..],
            &["fmt", "--check"],
        ] {
            let out = release_cli(&dir, &store, &seed, args);
            assert!(
                out.status.success(),
                "{target}/{template} {args:?}: {}",
                text(&out.stderr)
            );
        }
    }
}
