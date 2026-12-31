// The real compiler modules expose APIs this build-time lexer does not use.
#![allow(dead_code, unused_imports)]

use std::env;
use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

#[cfg(not(feature = "native-project"))]
#[allow(
    unexpected_cfgs,
    reason = "codes.rs checks flick-diagnostics' `explain` feature when built outside flick-diagnostics"
)]
#[path = "../flick-diagnostics/src/diagnostics/codes.rs"]
mod codes;
#[cfg(not(feature = "native-project"))]
use codes::Code;
#[cfg(not(feature = "native-project"))]
#[path = "../flick-diagnostics/src/diagnostics/model.rs"]
mod model;
#[cfg(not(feature = "native-project"))]
mod diagnostics {
    pub(crate) use crate::codes::{self, Code};
    pub(crate) use crate::model::*;
}
#[cfg(not(feature = "native-project"))]
#[path = "../flick-syntax/src/syntax/kind.rs"]
mod kind;
#[cfg(not(feature = "native-project"))]
#[path = "../flick-syntax/src/syntax/lexer/mod.rs"]
mod lexer;
#[cfg(not(feature = "native-project"))]
#[path = "../flick-diagnostics/src/source.rs"]
mod source;
#[cfg(not(feature = "native-project"))]
mod syntax {
    pub(crate) use crate::{kind, lexer};
}
#[cfg(not(feature = "native-project"))]
#[path = "src/builtin_source.rs"]
mod builtin_source;
#[path = "src/implicit_packages.rs"]
mod implicit_packages;

use implicit_packages::IMPLICIT_PACKAGES;

fn main() -> io::Result<()> {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rustc-check-cfg=cfg(slim)");
    let browser = env::var("CARGO_CFG_TARGET_ARCH").is_ok_and(|arch| arch == "wasm32");
    if browser && env::var_os("CARGO_FEATURE_MACHINES").is_none() {
        println!("cargo:rustc-cfg=slim");
    }
    let output = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo supplies OUT_DIR"));

    default_std_version(&output)?;

    #[cfg(not(feature = "native-project"))]
    {
        strip_tree(Path::new("../packages/core/src"), &output.join("core"))?;
        #[cfg(feature = "embedded-std")]
        for package in IMPLICIT_PACKAGES {
            let sources = Path::new("../packages").join(package).join("src");
            strip_tree(&sources, &output.join(package))?;
        }
    }

    #[cfg(not(feature = "embedded-std"))]
    official_modules(&output)?;

    #[cfg(feature = "embedded-std")]
    implicit_sources(&output)?;

    #[cfg(not(feature = "embedded-std"))]
    remove_stale_implicit_outputs(&output)?;

    Ok(())
}

/// Removes outputs left behind by an earlier `build.rs` when `embedded-std` is
/// disabled, so incremental upgrades without `cargo clean` keep `OUT_DIR` clean.
#[cfg(not(feature = "embedded-std"))]
fn remove_stale_implicit_outputs(output: &Path) -> io::Result<()> {
    let generated = output.join("implicit_sources.rs");
    if generated.exists() {
        fs::remove_file(&generated)?;
    }
    for package in IMPLICIT_PACKAGES {
        let dir = output.join(package);
        if dir.is_dir() {
            fs::remove_dir_all(&dir)?;
        }
    }
    Ok(())
}

/// `default_std_version.rs`: string literal of the default `std` release
/// version read from `[package] version` in `../packages/std/flick.toml`.
fn default_std_version(output: &Path) -> io::Result<()> {
    let manifest = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").expect("Cargo supplies it"));
    let path = manifest.join("../packages/std/flick.toml");
    println!("cargo:rerun-if-changed={}", path.display());
    let text = fs::read_to_string(&path)?;
    let mut in_package = false;
    let mut version: Option<String> = None;
    for line in text.lines().map(str::trim) {
        if line.starts_with('[') {
            in_package = line == "[package]";
            continue;
        }
        if !in_package {
            continue;
        }
        if let Some((key, value)) = line.split_once('=')
            && key.trim() == "version"
        {
            let raw = value.split('#').next().unwrap_or(value).trim();
            if let Some(unquoted) = raw.strip_prefix('"').and_then(|s| s.strip_suffix('"'))
                && !unquoted.is_empty()
            {
                version = Some(unquoted.to_owned());
                break;
            }
        }
    }
    let version = version.ok_or_else(|| {
        io::Error::other(format!(
            "missing `[package] version` in `{}`",
            path.display()
        ))
    })?;
    write_if_changed(
        &output.join("default_std_version.rs"),
        &format!("{version:?}\n"),
    )
}

/// Writes `contents` to `path` only when the bytes on disk differ, preserving
/// output mtimes across doc-only edits or unchanged generated inventories.
fn write_if_changed(path: &Path, contents: &str) -> io::Result<()> {
    if fs::read(path).ok().as_deref() == Some(contents.as_bytes()) {
        return Ok(());
    }
    fs::write(path, contents)
}

/// `official_modules.rs`: `OFFICIAL_MODULES`, each module the `modules.txt`
/// of an official package lists, with that package: what this compiler
/// knows of a package that a run does not build in. With `embedded-std`,
/// the embedded packages know it.
#[cfg(not(feature = "embedded-std"))]
fn official_modules(output: &Path) -> io::Result<()> {
    let mut out = String::from("pub(super) const OFFICIAL_MODULES: &[(&str, &str)] = &[\n");
    for package in IMPLICIT_PACKAGES {
        for module in listed_modules(package)? {
            let _ = writeln!(out, "    ({module:?}, {package:?}),");
        }
    }
    out.push_str("];\n");
    write_if_changed(&output.join("official_modules.rs"), &out)
}

/// The modules `packages/<package>/src/modules.txt` lists, in its order.
fn listed_modules(package: &str) -> io::Result<Vec<String>> {
    let manifest = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").expect("Cargo supplies it"));
    let order = manifest
        .join("../packages")
        .join(package)
        .join("src/modules.txt");
    println!("cargo:rerun-if-changed={}", order.display());
    Ok(fs::read_to_string(&order)?
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(str::to_owned)
        .collect())
}

/// `implicit_sources.rs`: `IMPLICIT`, each implicit package with its modules,
/// with `native-project` the tables of its `src/go`, and the official
/// packages its manifest declares.
#[cfg(feature = "embedded-std")]
fn implicit_sources(output: &Path) -> io::Result<()> {
    let mut out = String::from("pub(super) const IMPLICIT: &[Embedded] = &[\n");
    for package in IMPLICIT_PACKAGES {
        let modules = package_modules(package, output)?;
        #[cfg(feature = "native-project")]
        let go = package_go_tables(package)?;
        #[cfg(not(feature = "native-project"))]
        let go = String::new();
        let uses = package_uses(package)?;
        let _ = writeln!(
            out,
            "    ({package:?}, &[\n{modules}    ], &[\n{go}    ], &{uses:?}),"
        );
    }
    out.push_str("];\n");
    write_if_changed(&output.join("implicit_sources.rs"), &out)
}

/// The official packages the `[dependencies]` of the manifest of
/// `packages/<package>` name. The script has no TOML parser: an official
/// manifest writes each dependency on a line of its own, `name = …`.
#[cfg(feature = "embedded-std")]
fn package_uses(package: &str) -> io::Result<Vec<String>> {
    let manifest = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").expect("Cargo supplies it"));
    let path = manifest
        .join("../packages")
        .join(package)
        .join("flick.toml");
    println!("cargo:rerun-if-changed={}", path.display());
    let mut inside = false;
    let mut uses = Vec::new();
    for line in fs::read_to_string(&path)?.lines().map(str::trim) {
        if line.starts_with('[') {
            inside = line == "[dependencies]";
        } else if let Some((name, _)) = line.split_once('=').filter(|_| inside) {
            let name = name.trim().trim_matches('"');
            if IMPLICIT_PACKAGES.contains(&name) {
                uses.push(name.to_owned());
            }
        }
    }
    Ok(uses)
}

/// The tables of `packages/<package>/src/go`, by file name, as array items; a
/// package without them has none.
#[cfg(all(feature = "embedded-std", feature = "native-project"))]
fn package_go_tables(package: &str) -> io::Result<String> {
    let manifest = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").expect("Cargo supplies it"));
    let dir = manifest.join("../packages").join(package).join("src/go");
    let mut out = String::new();
    if !dir.is_dir() {
        // Watching a missing path reruns this script on every Cargo command.
        // Its existing parent also detects the first Go table being added.
        let sources = dir.parent().expect("go is under src");
        println!("cargo:rerun-if-changed={}", sources.display());
        return Ok(out);
    }
    println!("cargo:rerun-if-changed={}", dir.display());
    let mut files: Vec<PathBuf> = fs::read_dir(&dir)?
        .map(|e| e.map(|e| e.path()))
        .collect::<io::Result<_>>()?;
    files.retain(|p| p.extension().is_some_and(|e| e == "txt"));
    files.sort();
    for path in files {
        println!("cargo:rerun-if-changed={}", path.display());
        let name = path
            .file_name()
            .expect("a file")
            .to_string_lossy()
            .into_owned();
        let _ = writeln!(
            out,
            "        ({name:?}, include_str!({:?})),",
            path.display().to_string()
        );
    }
    Ok(out)
}

/// The modules of `packages/<package>` in the order of its `modules.txt`, each
/// its file as written, or without its docs, as array items.
#[cfg(feature = "embedded-std")]
fn package_modules(package: &str, output: &Path) -> io::Result<String> {
    let manifest = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").expect("Cargo supplies it"));
    let sources = manifest.join("../packages").join(package).join("src");
    let mut out = String::new();
    let listed = listed_modules(package)?;
    // A host without a package loader has no graph to load the others from:
    // they are built in there, so it still gets the whole package.
    #[cfg(not(feature = "native-project"))]
    let modules = [
        listed.clone(),
        unlisted_modules(&sources, &sources, &listed)?,
    ]
    .concat();
    #[cfg(feature = "native-project")]
    let modules = listed;
    for module in modules
        .iter()
        .filter(|m| !(wasm32() && WASM32_LEFT_OUT.contains(&m.as_str())))
    {
        let file = format!("{}.fl", module.replace('.', "/"));
        let path = if cfg!(feature = "native-project") {
            sources.join(&file)
        } else {
            output.join(package).join(&file)
        };
        let _ = writeln!(
            out,
            "        ({module:?}, include_str!({:?})),",
            path.display().to_string()
        );
    }
    Ok(out)
}

/// The modules under `dir` that `listed` does not name, by name. They depend
/// on listed modules only.
/// shortcut: sorted by name, not by their imports among themselves; order
/// them by import once one ordinary module imports another.
#[cfg(all(not(feature = "native-project"), feature = "embedded-std"))]
fn unlisted_modules(root: &Path, dir: &Path, listed: &[String]) -> io::Result<Vec<String>> {
    let mut found = Vec::new();
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            found.extend(unlisted_modules(root, &path, listed)?);
        } else if path.extension().is_some_and(|e| e == "fl") {
            let relative = path
                .strip_prefix(root)
                .expect("under the root")
                .with_extension("");
            let name = (relative.components())
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join(".");
            if !listed.contains(&name) {
                found.push(name);
            }
        }
    }
    found.sort();
    Ok(found)
}

/// Whether the build is for wasm32, whose browser hosts have `normalize` of
/// their own: std's `String` calls it there instead of the Unicode tables.
fn wasm32() -> bool {
    env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("wasm32")
}

/// The modules of std a wasm32 build leaves out, with [`wasm32`].
const WASM32_LEFT_OUT: [&str; 2] = ["String.Normalize", "String.NormalizeData"];

#[cfg(not(feature = "native-project"))]
fn strip_tree(input: &Path, output: &Path) -> io::Result<()> {
    strip_tree_inner(input, input, output, wasm32())
}

#[cfg(not(feature = "native-project"))]
fn strip_tree_inner(root: &Path, input: &Path, output: &Path, wasm32: bool) -> io::Result<()> {
    println!("cargo:rerun-if-changed={}", input.display());
    fs::create_dir_all(output)?;
    let mut paths = fs::read_dir(input)?
        .map(|entry| entry.map(|entry| entry.path()))
        .collect::<io::Result<Vec<_>>>()?;
    paths.sort_unstable();
    for path in paths {
        if path.is_dir() {
            strip_tree_inner(
                root,
                &path,
                &output.join(path.file_name().expect("directory entry has a name")),
                wasm32,
            )?;
        } else if path.extension().is_some_and(|extension| extension == "fl") {
            println!("cargo:rerun-if-changed={}", path.display());
            let rel = path
                .strip_prefix(root)
                .map_or_default(|p| p.to_string_lossy().replace('\\', "/"));
            let out_file = output.join(path.file_name().expect("directory entry has a name"));
            if wasm32
                && root.ends_with("std/src")
                && matches!(
                    rel.as_str(),
                    "String/Normalize.fl" | "String/NormalizeData.fl"
                )
            {
                if out_file.exists() {
                    fs::remove_file(&out_file)?;
                }
                continue;
            }
            let mut text = fs::read_to_string(&path)?;
            if wasm32 && root.ends_with("std/src") && rel == "String.fl" {
                text = rewrite_wasm32_string(&text)?;
            }
            let stripped = builtin_source::without_docs(&text)
                .map_err(|problem| io::Error::other(format!("{}: {problem}", path.display())))?;
            write_if_changed(&out_file, &stripped)?;
        }
    }
    Ok(())
}

#[cfg(not(feature = "native-project"))]
fn rewrite_wasm32_string(text: &str) -> io::Result<String> {
    let nl = if text.contains("\r\n") { "\r\n" } else { "\n" };
    let import_needle = format!("import String.Normalize{nl}");
    let import_count = text.matches(&import_needle).count();
    if import_count != 1 {
        return Err(io::Error::other(format!(
            "expected exactly 1 `import String.Normalize` in std String.fl for wasm32 rewrite, found {import_count}"
        )));
    }
    let without_import = text.replacen(&import_needle, "", 1);
    let normalize_snippet = [
        "let normalize form s =",
        "  match form with",
        "  | NFC -> String.Normalize.nfc s",
        "  | NFD -> String.Normalize.nfd s",
        "  | NFKC -> String.Normalize.nfkc s",
        "  | NFKD -> String.Normalize.nfkd s",
        "  @native \"flick:String\" \"flickNormalize\" when js || go",
    ]
    .join(nl);
    let normalize_count = without_import.matches(&normalize_snippet).count();
    if normalize_count != 1 {
        return Err(io::Error::other(format!(
            "expected exactly 1 `let normalize` body in std String.fl for wasm32 rewrite, found {normalize_count}"
        )));
    }
    Ok(without_import.replacen(
        &normalize_snippet,
        "foreign pure normalize from \"flick:String\" \"flickNormalize\"",
        1,
    ))
}
