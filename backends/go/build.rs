//! Embeds the go target's runtime: the package `flickrt` and the optional
//! packages of `runtime-go`, which a program's Go module gets beside it.

mod build_reach;
#[allow(dead_code)]
#[path = "src/inline/lex.rs"]
mod lex;

use std::env;
use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

fn main() -> io::Result<()> {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=build_reach/mod.rs");
    println!("cargo:rerun-if-changed=build_reach/sig.rs");
    println!("cargo:rerun-if-changed=build_reach/uses.rs");
    println!("cargo:rerun-if-changed=src/inline/lex.rs");
    let output = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo supplies OUT_DIR"));
    go_runtime(&output)?;
    go_packages(&output)?;
    go_bindings(&output)
}

/// `go_runtime.rs` and `go_runtime_reach.rs`: the files of the go target's
/// runtime (`flickrt`) and their precomputed intra-package dependency tables.
fn go_runtime(output: &Path) -> io::Result<()> {
    let dir = Path::new("../../runtime-go/flickrt");
    println!("cargo:rerun-if-changed={}", dir.display());
    let mut files = Vec::new();
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        let name = path
            .file_name()
            .expect("a file name")
            .to_string_lossy()
            .into_owned();
        let go = path.extension().is_some_and(|e| e == "go");
        if path.is_file() && go && !name.ends_with("_test.go") {
            files.push(name);
        }
    }
    files.sort();
    let mut out = String::from("&[\n");
    let mut sources = Vec::with_capacity(files.len());
    for name in files {
        let path = fs::canonicalize(dir.join(&name))?;
        let src = fs::read_to_string(&path)?;
        writeln!(
            out,
            "    ({name:?}, include_str!({:?})),",
            path.display().to_string()
        )
        .expect("writing to a String");
        sources.push((name, src));
    }
    out.push_str("]\n");
    fs::write(output.join("go_runtime.rs"), out)?;
    let reach = build_reach::generate_reachability(&sources);
    fs::write(output.join("go_runtime_reach.rs"), reach)
}

/// `go_packages.rs`: the go target's optional packages, every directory
/// of `runtime-go` but `flickrt` (the `PostgreSQL` driver `flickpg`, …):
/// their `.go` files by path in a program's Go module, and the modules of
/// their `modules.txt`, which `go build` downloads as `go.sum` pins them.
fn go_packages(output: &Path) -> io::Result<()> {
    let root = Path::new("../../runtime-go");
    println!("cargo:rerun-if-changed={}", root.display());
    let mut names = Vec::new();
    for entry in fs::read_dir(root)? {
        let path = entry?.path();
        if path.is_dir() && path.file_name().is_some_and(|n| n != "flickrt") {
            names.push(
                path.file_name()
                    .expect("a name")
                    .to_string_lossy()
                    .into_owned(),
            );
        }
    }
    names.sort();
    let mut out = String::from("&[\n");
    for name in names {
        let dir = root.join(&name);
        println!("cargo:rerun-if-changed={}", dir.display());
        let mut files = Vec::new();
        list(root, &dir, &mut files)?;
        files.sort();
        writeln!(
            out,
            "    Package {{\n        name: {name:?},\n        files: &["
        )
        .expect("writing to a String");
        for rel in files {
            let path = fs::canonicalize(root.join(&rel))?;
            writeln!(
                out,
                "            ({rel:?}, include_str!({:?})),",
                path.display().to_string()
            )
            .expect("writing to a String");
        }
        let modules = fs::canonicalize(dir.join("modules.txt"))?;
        writeln!(
            out,
            "        ],\n        modules: include_str!({:?}),\n    }},",
            modules.display().to_string()
        )
        .expect("writing to a String");
    }
    out.push_str("]\n");
    fs::write(output.join("go_packages.rs"), out)
}

fn list(root: &Path, dir: &Path, out: &mut Vec<String>) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            list(root, &path, out)?;
        } else if path.extension().is_some_and(|e| e == "go")
            && !path.to_string_lossy().ends_with("_test.go")
        {
            let rel = path.strip_prefix(root).expect("under the root");
            out.push(rel.to_string_lossy().replace('\\', "/"));
        }
    }
    Ok(())
}

/// `go_bindings.rs`: every `packages/*/src/go/*.txt` binding table, sorted
/// deterministically so `session` emission can resolve stdlib Go bindings
/// without host input callbacks.
fn go_bindings(output: &Path) -> io::Result<()> {
    let root = Path::new("../../packages");
    println!("cargo:rerun-if-changed={}", root.display());
    let mut entries = Vec::new();
    for entry in fs::read_dir(root)? {
        let pkg = entry?.path();
        let go_dir = pkg.join("src/go");
        if !go_dir.is_dir() {
            continue;
        }
        println!("cargo:rerun-if-changed={}", go_dir.display());
        let pkg_name = pkg
            .file_name()
            .expect("package dir name")
            .to_string_lossy()
            .into_owned();
        for file in fs::read_dir(&go_dir)? {
            let path = file?.path();
            if path.is_file() && path.extension().is_some_and(|e| e == "txt") {
                let name = path
                    .file_name()
                    .expect("table file name")
                    .to_string_lossy()
                    .into_owned();
                entries.push((format!("{pkg_name}/{name}"), path));
            }
        }
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    let mut out = String::from("&[\n");
    for (label, path) in entries {
        let canon = fs::canonicalize(&path)?;
        println!("cargo:rerun-if-changed={}", path.display());
        writeln!(
            out,
            "    ({label:?}, include_str!({:?})),",
            canon.display().to_string()
        )
        .expect("writing to a String");
    }
    out.push_str("]\n");
    fs::write(output.join("go_bindings.rs"), out)
}
