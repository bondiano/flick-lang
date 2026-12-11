// Store seeding, tamper rejection, decoupled `DEFAULT_STD_VERSION`, and
// `[package] flick` semver range enforcement across official built-in packages.

use crate::common::build_seed_dir;

fn seeded_release_cli(dir: &Path, store: &Path, seed: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(dir)
        .env("FLICK_NO_CHECKOUT_STD", "1")
        .env_remove("FLICK_STD_PATH")
        .env("FLICK_STORE", store)
        .env("XDG_CACHE_HOME", store.join("cache"))
        .env("FLICK_SEED_DIR", seed)
        .output()
        .expect("flick runs")
}

#[test]
fn seeded_official_std_is_trusted_and_tampered_store_copy_is_rejected() {
    let version = flick_core::DEFAULT_STD_VERSION;
    let seed = build_seed_dir("seed-trust-dir", &["std"], version, |_, text| text);
    let store = project("seed-trust-store", &[]);
    let app = project(
        "seed-trust-app",
        &[
            (
                "flick.toml",
                &format!(
                    "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n\
                     [dependencies]\nstd = \"{version}\"\n"
                ),
            ),
            (
                "src/App/Main.fl",
                "module App.Main exposing (size)\n\nimport Bytes\n\nsize : Int\nlet size = Bytes.length Bytes.empty\n",
            ),
        ],
    );

    // Seeded official `std` installs offline and is trusted (`@lang` + `flick:` work).
    let installed = seeded_release_cli(&app, &store, &seed, &["install", "--offline"]);
    assert!(installed.status.success(), "{installed:?}");
    let checked = seeded_release_cli(&app, &store, &seed, &["check", "--offline"]);
    assert!(checked.status.success(), "{checked:?}");

    // Locate the materialized store directory from `<store>/official/std-<version>`.
    let pin_path = store.join(format!("official/std-{version}"));
    let pin: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&pin_path).expect("read official pin"))
            .expect("parse official pin");
    let hash = pin["tree_hash"].as_str().expect("tree_hash").to_owned();
    let bytes_fl = store.join(&hash).join("packages/std/src/Bytes.fl");
    let original_bytes = fs::read_to_string(&bytes_fl).expect("read stored Bytes.fl");

    // Tamper with a single file inside `<store>/<tree_hash>`: both `check` and
    // `install` must reject it with an integrity error, never granting trust.
    fs::write(&bytes_fl, format!("{original_bytes}\n-- tampered\n")).expect("tamper Bytes.fl");

    let tampered_check = seeded_release_cli(&app, &store, &seed, &["check", "--offline"]);
    let err = String::from_utf8_lossy(&tampered_check.stderr);
    assert!(
        !tampered_check.status.success(),
        "tampered store copy must be rejected: {err}"
    );
    assert!(err.contains("integrity check failed"), "{err}");

    let tampered_install = seeded_release_cli(&app, &store, &seed, &["install", "--offline"]);
    let err = String::from_utf8_lossy(&tampered_install.stderr);
    assert!(
        !tampered_install.status.success(),
        "install must reject tampered store copy: {err}"
    );
    assert!(err.contains("integrity check failed"), "{err}");

    // Even if `flick.lock` is removed, tampering with `<store>/official/std-<version>`
    // to point at another hash is rejected against `seed.json`.
    fs::write(&bytes_fl, &original_bytes).expect("restore Bytes.fl");
    fs::remove_file(app.join("flick.lock")).expect("remove lock");
    let fake_hash = "ab".repeat(32);
    let mut bad_pin = pin.clone();
    bad_pin["tree_hash"] = serde_json::Value::String(fake_hash);
    fs::write(&pin_path, bad_pin.to_string()).expect("tamper official pin");

    let tampered_pin_check = seeded_release_cli(&app, &store, &seed, &["check", "--offline"]);
    let err = String::from_utf8_lossy(&tampered_pin_check.stderr);
    assert!(
        !tampered_pin_check.status.success(),
        "tampered official pin must be rejected: {err}"
    );
    assert!(err.contains("integrity check failed"), "{err}");
}

fn rewrite_official_version(ver: &str, text: &str) -> String {
    let default_ver = flick_core::DEFAULT_STD_VERSION;
    text.replace(
        &format!("version = \"{default_ver}\""),
        &format!("version = \"{ver}\""),
    )
    .replace(&format!("= \"{default_ver}\""), &format!("= \"{ver}\""))
}

fn assert_p033_for_incompatible_flick(
    label: &str,
    packages: &[&str],
    bad_package: &str,
    ver: &str,
    deps_toml: &str,
) {
    let seed = build_seed_dir(&format!("{label}-seed"), packages, ver, |name, text| {
        let mut updated = rewrite_official_version(ver, &text);
        if name == bad_package {
            updated = updated.replace("flick = \">=0.3, <0.4\"", "flick = \">=99.0, <100.0\"");
        }
        updated
    });
    let store = project(&format!("{label}-store"), &[]);
    let app = project(
        &format!("{label}-app"),
        &[
            (
                "flick.toml",
                &format!(
                    "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n[dependencies]\n{deps_toml}"
                ),
            ),
            (
                "src/App/Main.fl",
                "module App.Main exposing (x)\n\nx : Int\nlet x = 1\n",
            ),
        ],
    );
    let out = seeded_release_cli(
        &app,
        &store,
        &seed,
        &["check", "--offline", "--diagnostics", "json"],
    );
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{err}");
    assert!(
        err.contains("FLICK-P033")
            && err.contains(&format!("`{bad_package}`"))
            && err.contains(">=99.0, <100.0"),
        "expected FLICK-P033 for incompatible {bad_package} flick range: {err}"
    );
}

#[test]
fn decoupled_std_version_and_flick_range_are_enforced_for_all_official_packages() {
    let decoupled_ver = "0.9.1";
    assert_ne!(decoupled_ver, env!("CARGO_PKG_VERSION"));

    // 1. Seed `std`, `stream`, `http` at version `0.9.1` (different from the compiler's
    // version) while keeping `[package] flick = ">=0.3, <0.4"` and `roles = 1`.
    let good_seed = build_seed_dir(
        "decoupled-good-seed",
        &["std", "stream", "http"],
        decoupled_ver,
        |_, text| rewrite_official_version(decoupled_ver, &text),
    );
    let good_store = project("decoupled-good-store", &[]);
    let app = project(
        "decoupled-good-app",
        &[
            (
                "flick.toml",
                &format!(
                    "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n\
                     [dependencies]\nstd = \"{decoupled_ver}\"\nhttp = \"{decoupled_ver}\"\n"
                ),
            ),
            (
                "src/App/Main.fl",
                "module App.Main exposing (m)\n\nimport Http.Method\n\nm : String\nlet m = Http.Method.to_string Http.Method.GET\n",
            ),
        ],
    );
    let installed = seeded_release_cli(&app, &good_store, &good_seed, &["install", "--offline"]);
    assert!(installed.status.success(), "{installed:?}");
    let checked = seeded_release_cli(&app, &good_store, &good_seed, &["check", "--offline"]);
    assert!(checked.status.success(), "{checked:?}");

    // 2. Incompatible `[package] flick` on an optional built-in package (`http`)
    // must fail with `FLICK-P033` even though `http` is not loaded as a source library.
    assert_p033_for_incompatible_flick(
        "decoupled-bad-http",
        &["std", "stream", "http"],
        "http",
        "0.9.2",
        "std = \"0.9.2\"\nhttp = \"0.9.2\"\n",
    );

    // 3. Incompatible `[package] flick` on `std` itself also fails with `FLICK-P033`.
    assert_p033_for_incompatible_flick(
        "decoupled-bad-std",
        &["std"],
        "std",
        "0.9.3",
        "std = \"0.9.3\"\n",
    );
}
