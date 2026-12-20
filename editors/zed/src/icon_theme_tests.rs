use std::fs;
use std::path::Path;

use zed_extension_api as zed;

#[test]
fn icon_theme_covers_flick_files_with_valid_svgs() {
    let ext_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let theme_path = ext_root.join("icon_themes/flick.json");
    let raw = fs::read_to_string(&theme_path).expect("icon_themes/flick.json must exist");
    let doc: zed::serde_json::Value =
        zed::serde_json::from_str(&raw).expect("icon_themes/flick.json must be valid JSON");

    assert_eq!(
        doc["$schema"].as_str(),
        Some("https://zed.dev/schema/icon_themes/v0.3.0.json")
    );
    assert_eq!(doc["name"].as_str(), Some("Flick"));

    let themes = doc["themes"]
        .as_array()
        .expect("icon theme must declare a themes array");
    assert_eq!(themes.len(), 2);

    let expected_suffixes = [
        ("fl", "flick"),
        ("fln", "fln"),
        ("fvm", "flick_vm"),
        ("flick.toml", "flick_manifest"),
        ("flick.lock", "flick_lock"),
    ];

    for (expected_name, expected_appearance) in
        [("Flick (Dark)", "dark"), ("Flick (Light)", "light")]
    {
        let theme = themes
            .iter()
            .find(|entry| entry["name"].as_str() == Some(expected_name))
            .unwrap_or_else(|| panic!("missing icon theme {expected_name}"));
        assert_eq!(theme["appearance"].as_str(), Some(expected_appearance));

        let suffixes = theme["file_suffixes"]
            .as_object()
            .expect("file_suffixes must be an object");
        let icons = theme["file_icons"]
            .as_object()
            .expect("file_icons must be an object");

        for (suffix, key) in expected_suffixes {
            assert_eq!(
                suffixes.get(suffix).and_then(|v| v.as_str()),
                Some(key),
                "{expected_name} must map {suffix} -> {key}"
            );
            let rel_path = icons
                .get(key)
                .and_then(|entry| entry["path"].as_str())
                .unwrap_or_else(|| panic!("{expected_name} missing file_icons.{key}.path"));
            assert!(
                rel_path.starts_with("./icons/"),
                "external Zed icon path must start with ./icons/: {rel_path}"
            );
            let svg_path = ext_root.join(rel_path);
            let svg = fs::read_to_string(&svg_path)
                .unwrap_or_else(|err| panic!("failed to read {}: {err}", svg_path.display()));
            assert!(
                svg.starts_with("<svg ") && svg.contains(r#"viewBox="0 0 16 16""#),
                "{rel_path} must be a 16x16 SVG"
            );
            assert!(
                !svg.contains("currentColor") && !svg.contains("<style"),
                "{rel_path} must use explicit colors for GPUI image rendering"
            );
        }
    }
}
