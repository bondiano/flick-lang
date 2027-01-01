//! The modules of this crate are layered: a module names, by `crate::`, only
//! modules of its own layer and of those below. A test reads the sources,
//! so an import against the order fails here and not in a review.

use std::fs;
use std::path::{Path, PathBuf};

/// The layers, lowest first. Tests name what they like.
const LAYERS: &[&[&str]] = &[
    &[
        "source",
        "canonical",
        "diagnostics",
        "clock",
        "parallel",
        "query",
        "scc",
        "world",
        "implicit_packages",
        "manifest",
        "markdown",
    ],
    &["syntax", "locals", "consteval", "ffi", "builtin_source"],
    &[
        "fmt", "types", "resolve", "iface", "plugin", "doc", "numeric", "api_diff", "logic",
    ],
    &["ir", "opt", "codegen", "effects"],
    &["project"],
    &["build", "projection"],
    &["ide"],
    &["repl"],
];

fn layer(module: &str) -> Option<usize> {
    LAYERS.iter().position(|names| names.contains(&module))
}

fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).expect("a source directory").flatten() {
        let (path, name) = (
            entry.path(),
            entry.file_name().to_string_lossy().into_owned(),
        );
        if name.contains("tests") || name == "snapshots" {
            continue;
        }
        if path.is_dir() {
            sources(&path, out);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            out.push(path);
        }
    }
}

/// The modules a source names after `crate::`, one of a `{…}` group each.
fn named(text: &str) -> Vec<&str> {
    let ident = |s: &'_ str| -> usize {
        s.find(|c: char| !c.is_alphanumeric() && c != '_')
            .unwrap_or(s.len())
    };
    let mut found = Vec::new();
    for (at, _) in text.match_indices("crate::") {
        let rest = &text[at + "crate::".len()..];
        let Some(group) = rest.strip_prefix('{') else {
            found.push(&rest[..ident(rest)]);
            continue;
        };
        let mut depth = 0_usize;
        let mut start = Some(0);
        for (i, c) in group.char_indices() {
            match c {
                '{' => depth += 1,
                '}' if depth == 0 => break,
                '}' => depth -= 1,
                ',' if depth == 0 => start = Some(i + 1),
                c if depth == 0 && !c.is_whitespace() => {
                    if let Some(from) = start.take() {
                        let name = group[from..].trim_start();
                        found.push(&name[..ident(name)]);
                    }
                }
                _ => {}
            }
        }
    }
    found
}

#[test]
fn a_module_names_only_its_layer_and_those_below() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut files = Vec::new();
    sources(&root, &mut files);
    files.sort();
    let mut against = Vec::new();
    for file in files {
        let path = file.strip_prefix(&root).expect("under src");
        let first = path.iter().next().expect("a name").to_string_lossy();
        let module = first.trim_end_matches(".rs");
        if module == "lib" {
            continue;
        }
        let own = layer(module).unwrap_or_else(|| panic!("give `{module}` a layer"));
        let text = fs::read_to_string(&file).expect("a readable source");
        // the tests of a file are its last module
        let code = text.split("\n#[cfg(test)]").next().unwrap_or(&text);
        for name in named(code) {
            if layer(name).is_some_and(|other| other > own) {
                against.push(format!("{} names `{name}`", path.display()));
            }
        }
    }
    against.dedup();
    assert!(
        against.is_empty(),
        "imports against the layers:\n{}",
        against.join("\n")
    );
}

/// The JS and Go code generators know the lang items from the table a
/// program gives its backend, as a backend outside the compiler must, and
/// not from the checker's. The TypeScript projection reads checked types.
#[test]
fn code_generation_knows_the_lang_items_of_the_program_only() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/codegen");
    let mut files = Vec::new();
    sources(&root, &mut files);
    let projection = |file: &Path| file == root.join("ts.rs") || file.starts_with(root.join("ts"));
    let mut against: Vec<String> = (files.iter())
        .filter(|file| !projection(file))
        .filter(|file| {
            (fs::read_to_string(file).expect("a readable source")).contains("types::lang")
        })
        .map(|file| file.display().to_string())
        .collect();
    against.sort();
    assert!(
        against.is_empty(),
        "code generation reads the checker's lang items:\n{}",
        against.join("\n")
    );
}

/// The JS and Go code generators read the IR and the data of the build
/// their input gives, as a backend outside the compiler must: nothing of the
/// checker, the interfaces, the optimizer, the projects or the build, and no
/// file. The TypeScript projection reads the interfaces.
#[test]
fn code_generation_reads_only_its_input() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/codegen");
    let mut files = Vec::new();
    sources(&root, &mut files);
    let projection = |file: &Path| file == root.join("ts.rs") || file.starts_with(root.join("ts"));
    let outside = ["types", "iface", "opt", "project", "build", "syntax"];
    let mut against = Vec::new();
    for file in files.iter().filter(|file| !projection(file)) {
        let text = fs::read_to_string(file).expect("a readable source");
        let code = text.split("\n#[cfg(test)]").next().unwrap_or(&text);
        let names = named(code)
            .into_iter()
            .filter(|name| outside.contains(name));
        against.extend(names.map(|name| format!("{} names `{name}`", file.display())));
        if code.contains("std::fs") {
            against.push(format!("{} reads files", file.display()));
        }
    }
    against.sort();
    assert!(
        against.is_empty(),
        "code generation reads more than its input:\n{}",
        against.join("\n")
    );
}
