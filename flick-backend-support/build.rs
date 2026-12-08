use std::collections::BTreeMap;
use std::env;
use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

fn main() -> io::Result<()> {
    println!("cargo:rerun-if-changed=build.rs");
    let output = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo supplies OUT_DIR"));
    binding_policy(&output)?;
    kernel_version(&output)
}

/// The version the kernel manifest states, which the handshake names.
fn kernel_version(output: &Path) -> io::Result<()> {
    let path = "src/kernel/manifest.txt";
    println!("cargo:rerun-if-changed={path}");
    let text = fs::read_to_string(path)?;
    let version = text
        .lines()
        .find_map(|line| line.strip_prefix("version "))
        .ok_or_else(|| io::Error::other("the kernel manifest states no version"))?;
    fs::write(
        output.join("kernel.rs"),
        format!("pub const VERSION: &str = {:?};\n", version.trim()),
    )
}

/// Compile package-owned binding metadata; the compiler has no module tables.
fn binding_policy(output: &Path) -> io::Result<()> {
    let data = binding_data()?;
    let mut out = String::new();
    for (key, name) in [
        ("packages", "PACKAGES"),
        ("families", "FAMILIES"),
        ("web_family", "WEB_FAMILY"),
        ("stream_family", "STREAM_FAMILY"),
        ("stream_bindings", "STREAM_BINDINGS"),
        ("ui_renderer", "UI_RENDERER"),
        ("ui_requirements", "UI_REQUIRED"),
        ("zone_exports", "ZONE_EXPORTS"),
    ] {
        let values: Vec<_> = data[key]
            .as_array()
            .expect("string array")
            .iter()
            .map(|v| v.as_str().expect("string"))
            .collect();
        if name == "ZONE_EXPORTS" {
            out.push_str("#[cfg(feature = \"native-project\")]\n");
        }
        writeln!(out, "pub const {name}: &[&str] = &{values:?};").expect("write string");
    }
    for (key, name) in [
        ("key", "KEY"),
        ("owned_prefix", "OWNED_PREFIX"),
        ("adapter_prefix", "ADAPTER_PREFIX"),
        ("native_entry", "NATIVE_ENTRY"),
        ("adapter_bridge", "ADAPTER_BRIDGE"),
        ("adapter_ui", "ADAPTER_UI"),
        ("zone_module", "ZONE_MODULE"),
    ] {
        if name == "ZONE_MODULE" {
            out.push_str("#[cfg(feature = \"native-project\")]\n");
        }
        writeln!(
            out,
            "pub const {name}: &str = {:?};",
            data[key].as_str().expect("string")
        )
        .expect("write string");
    }
    let aliases: Vec<_> = data["aliases"]
        .as_array()
        .expect("aliases")
        .iter()
        .map(|r| {
            (
                r[0].as_str().expect("from"),
                r[1].as_str().expect("to"),
                r[2].as_bool().expect("prefix"),
            )
        })
        .collect();
    writeln!(
        out,
        "pub const ALIASES: &[(&str, &str, bool)] = &{aliases:?};"
    )
    .expect("write string");
    let routes: Vec<_> = data["routes"]
        .as_array()
        .expect("routes")
        .iter()
        .map(|r| (r[0].as_str().expect("from"), r[1].as_str()))
        .collect();
    writeln!(
        out,
        "pub const ROUTES: &[(&str, Option<&str>)] = &{routes:?};"
    )
    .expect("write string");
    binding_lists(&mut out)?;
    binding_rt_export_files(&mut out)?;
    binding_go(&data, &mut out);
    fs::write(output.join("bindings.rs"), out)
}

/// Maps each subpath module (`@flick-lang/runtime/core/...` or
/// `@flick-lang/runtime/rt/...`) to its space-separated export names, avoiding
/// per-export pointer tables in Wasm data sections.
fn binding_rt_export_files(out: &mut String) -> io::Result<()> {
    let path = "../runtime/rt_export_files.txt";
    println!("cargo:rerun-if-changed={path}");
    let text = fs::read_to_string(path)?;
    let mut rt_groups: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut stream_groups: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for line in text.lines() {
        let Some((export, spec)) = line.split_once(' ') else {
            continue;
        };
        assert!(
            !export.contains(' '),
            "rt export name `{export}` must not contain spaces"
        );
        if let Some(stream_export) = export.strip_prefix("Stream#") {
            stream_groups.entry(spec).or_default().push(stream_export);
        } else {
            rt_groups.entry(spec).or_default().push(export);
        }
    }
    out.push_str("#[cfg(feature = \"typed-ir\")]\n");
    write_export_groups(out, "RT_EXPORT_GROUPS", rt_groups);
    out.push_str("#[cfg(feature = \"typed-ir\")]\n");
    write_export_groups(out, "STREAM_EXPORT_GROUPS", stream_groups);
    Ok(())
}

fn write_export_groups(out: &mut String, name: &str, groups: BTreeMap<&str, Vec<&str>>) {
    let joined: Vec<(&str, String)> = groups
        .into_iter()
        .map(|(spec, mut names)| {
            names.sort_unstable();
            names.dedup();
            (spec, names.join(" "))
        })
        .collect();
    let borrowed: Vec<(&str, &str)> = joined.iter().map(|(s, n)| (*s, n.as_str())).collect();
    writeln!(out, "pub const {name}: &[(&str, &str)] = &{borrowed:?};").expect("write string");
}

/// Keep the readable policy and a grouped index for runtime routing lookups.
fn binding_lists(out: &mut String) -> io::Result<()> {
    let exports_path = "../runtime/rt_exports.txt";
    println!("cargo:rerun-if-changed={exports_path}");
    let exports_text = fs::read_to_string(exports_path)?;
    let mut groups: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for line in exports_text.lines() {
        if let Some((spec, export)) = line.split_once(' ') {
            assert!(
                !export.contains(' '),
                "rt export name `{export}` must not contain spaces"
            );
            groups.entry(spec).or_default().push(export);
        }
    }
    write_export_groups(out, "EXPORT_GROUPS", groups);
    for (path, name) in [
        ("../runtime/rt_stubs.txt", "STUBS"),
        ("../runtime/rt_unavailable.txt", "UNAVAILABLE"),
        ("../packages/effect-ts/rt_bridge_stubs.txt", "BRIDGE_STUBS"),
    ] {
        println!("cargo:rerun-if-changed={path}");
        let text = fs::read_to_string(path)?;
        writeln!(out, "pub const {name}: &str = {text:?};").expect("write string");
    }
    Ok(())
}

fn binding_data() -> io::Result<serde_json::Value> {
    let mut data = serde_json::Map::new();
    for path in [
        "../packages/effect-ts/compiler-bindings.json",
        "../packages/effect-ts/compiler-families.json",
    ] {
        println!("cargo:rerun-if-changed={path}");
        let part: serde_json::Map<String, serde_json::Value> =
            serde_json::from_str(&fs::read_to_string(path)?)?;
        for (key, value) in part {
            if data.insert(key.clone(), value).is_some() {
                return Err(io::Error::other(format!("duplicate binding key: {key}")));
            }
        }
    }
    Ok(serde_json::Value::Object(data))
}

fn binding_go(data: &serde_json::Value, out: &mut String) {
    out.push_str("#[cfg(feature = \"native-project\")]\npub const GO_OPTIONAL: &[(&str, &str, &[&str])] = &[\n");
    for row in data["go_optional"].as_array().expect("Go packages") {
        let exports: Vec<_> = row[2]
            .as_array()
            .expect("exports")
            .iter()
            .map(|v| v.as_str().expect("export"))
            .collect();
        writeln!(
            out,
            "({:?}, {:?}, &{exports:?}),",
            row[0].as_str().expect("package"),
            row[1].as_str().expect("module")
        )
        .expect("write string");
    }
    out.push_str("];\n");
}
