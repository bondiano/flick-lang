// The official packages a manifest declares, which `FLICK_STD_PATH` stands for.

#[test]
fn install_fetches_no_official_package_the_checkout_stands_for() {
    let version = env!("CARGO_PKG_VERSION");
    let app = format!(
        "schema-version = 1\n\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n\n[dependencies]\nstd = \"{version}\"\nui = \"{version}\"\ngeo = {{ path = \"../lib\" }}\n"
    );
    let lib = format!("{}\n[dependencies]\nstd = \"{version}\"\n", LIB.replace("REQUIREMENT", "*"));
    let root = project(
        "install-official",
        &[
            ("app/flick.toml", &app),
            ("app/src/App/Main.fl", MAIN),
            ("lib/flick.toml", &lib),
            ("lib/src/Geo.fl", GEO),
        ],
    );
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    // offline: a fetch of `std` or `ui`, of the app or of its library, fails
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["install", "--offline"])
        .current_dir(root.join("app"))
        .env("FLICK_STORE", root.join("store"))
        .env("FLICK_STD_PATH", &std)
        .output()
        .expect("flick runs");
    assert!(out.status.success(), "{out:?}");
    let lock = fs::read_to_string(root.join("app/flick.lock")).unwrap_or_default();
    assert!(!lock.contains("name = \"std\"") && !lock.contains("name = \"ui\""), "{lock}");
}
