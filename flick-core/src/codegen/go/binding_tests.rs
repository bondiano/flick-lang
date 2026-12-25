//! The binding tables of the official packages and the Go runtime.
use std::collections::{BTreeMap, HashSet};
use std::fmt::Write as _;

use super::{Bindings, RUNTIME};
use crate::build::builtin_modules;
use crate::build::go::bindings;
use crate::ir::ItemKind;
use crate::syntax::when;
use crate::types::builtins;

/// The `[module]` and export (binding name under `[global M]`) pairs of
/// `js_only.txt`.
fn js_only_exports() -> HashSet<(String, String)> {
    let mut module = "";
    let mut out = HashSet::new();
    for line in include_str!("js_only.txt").lines().map(str::trim) {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        match line.strip_prefix('[').and_then(|l| l.strip_suffix(']')) {
            Some(section) => module = section,
            None => {
                out.insert((module.to_owned(), line.to_owned()));
            }
        }
    }
    out
}

#[test]
fn go_bindings_cover_builtins() {
    // A build with every official package would also find a server
    // binding misplaced in the client (or vice versa). Check each split
    // provider using only its own resources and the shared core.
    let isolated = ["http", "void-http", "void-rpc"].map(|owner| {
        let tables = crate::types::implicit_go_bindings()
            .filter(|(package, _, _)| *package == owner || *package == "core")
            .map(|(_, _, text)| text);
        (owner, Bindings::parse(tables))
    });
    let js_only_exports = js_only_exports();
    let available_on_go = |name: &str| {
        builtins()
            .iter()
            .find(|iface| iface.module == name)
            .and_then(|iface| iface.when.as_deref())
            .is_none_or(|cond| {
                when::parse(cond)
                    .expect("valid builtin @when condition")
                    .eval(&|tag| matches!(tag, "go" | "native"))
            })
    };
    let mut missing: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for module in builtin_modules()
        .iter()
        .filter(|m| available_on_go(&m.name))
    {
        let owner = crate::types::implicit_package_of(&module.name);
        let local = isolated.iter().find(|(name, _)| Some(*name) == owner);
        for item in &module.items {
            let ItemKind::Foreign(f) = &item.kind else {
                continue;
            };
            let (from, key, export) = match &f.binding {
                flick_ir::Binding::Module { from, name } => {
                    (from.clone(), name.clone(), name.as_str())
                }
                flick_ir::Binding::Global { name } => (
                    format!("global {}", module.name),
                    f.name.clone(),
                    name.as_str(),
                ),
                flick_ir::Binding::Inline(_) => continue,
            };
            let bound = |table: &Bindings| {
                table
                    .lookup(&module.name, &f.name, f.binding.from(), export)
                    .is_some()
            };
            if bound(bindings()) {
                if let Some((package, table)) = local {
                    assert!(bound(table), "{package} must carry {from} {export}");
                }
                continue;
            }
            if js_only_exports.contains(&(from.clone(), key)) {
                continue;
            }
            let entry = format!("{}.{} ({export})", module.name, f.name);
            missing.entry(from).or_default().push(entry);
        }
    }
    let report = missing
        .iter()
        .fold(String::new(), |mut out, (from, names)| {
            let _ = writeln!(out, "{from} ({}): {}", names.len(), names.join(", "));
            out
        });
    assert!(
        missing.is_empty(),
        "foreigns with no go binding, not in js_only.txt:\n{report}"
    );
}

/// The function, variable or constant a line of Go declares at the top
/// level or in a `var` block.
fn declared(line: &str) -> Option<&str> {
    fn ident(s: &str) -> Option<&str> {
        let end = s
            .find(|c: char| !(c.is_alphanumeric() || c == '_'))
            .unwrap_or(s.len());
        (end > 0).then(|| &s[..end])
    }
    if let Some(rest) = line.strip_prefix("func ") {
        return ident(rest);
    }
    if let Some(rest) = line
        .strip_prefix("var ")
        .or_else(|| line.strip_prefix("const "))
    {
        return ident(rest);
    }
    let rest = line.strip_prefix('\t').filter(|r| !r.starts_with('\t'))?;
    ident(rest).filter(|_| rest.contains(" = "))
}

#[test]
fn go_bindings_name_runtime_functions() {
    let defined: HashSet<&str> = RUNTIME
        .iter()
        .flat_map(|(_, text)| text.lines())
        .filter_map(declared)
        .collect();
    let mut unknown: Vec<&str> = bindings()
        .targets()
        .filter(|go| !defined.contains(go))
        .collect();
    unknown.sort_unstable();
    unknown.dedup();
    assert!(
        unknown.is_empty(),
        "bindings to no function of flickrt: {unknown:?}"
    );
}
