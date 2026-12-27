//! Pre-specialization pipeline fusion pass for `flick/native` (`#2561`).
//!
//! Runs `flick_backend_support::opt::fuse_list::fuse_with_report` over user
//! module bodies before polymorphic specialization so `List`, `Bytes`,
//! `OwnedArray`/`Slice`, and `Seq` pipelines lower directly into single-pass
//! allocation-free LLVM scalar loops when optimizations are enabled
//! (`policy.flick_opt`), while leaving `--profile debug` builds unfused.

use std::borrow::Cow;

use flick_backend_support::Known;
use flick_backend_support::opt::fuse_list::{self, FuseMode, FusionReport};
use flick_ir::{Expr, Item, ItemKind, Module, Program};

/// Runs pipeline fusion on non-stdlib modules of `program` when `enabled`.
///
/// Only clones `program` when at least one user body is rewritten. Always
/// returns the deterministic [`FusionReport`] when `enabled`.
pub(super) fn maybe_fuse_program(
    program: &Program,
    enabled: bool,
) -> (Cow<'_, Program>, FusionReport) {
    if !enabled {
        return (Cow::Borrowed(program), FusionReport::default());
    }
    let has_std_pkg = program
        .modules
        .iter()
        .any(|m| m.package.as_deref() == Some("std"));
    let own: Vec<&str> = program
        .modules
        .iter()
        .filter(|m| is_user_module(m, has_std_pkg))
        .map(|m| m.name.as_str())
        .collect();
    let known = Known::of_program(&program.lang, &own);

    let mut report = FusionReport::default();
    let mut fresh = 0usize;
    let mut rewritten_modules: Vec<(usize, Module)> = Vec::new();

    for (mod_idx, module) in program.modules.iter().enumerate() {
        if !is_user_module(module, has_std_pkg) || is_fused_stdlib_module(&module.name) {
            continue;
        }
        let mut cloned_mod: Option<Module> = None;
        for (item_idx, item) in module.items.iter().enumerate() {
            if !item.allows_optimization() {
                continue;
            }
            let Some(new_item) = fuse_item(item, &mut fresh, &known, &mut report) else {
                continue;
            };
            let target = cloned_mod.get_or_insert_with(|| module.clone());
            target.items[item_idx] = new_item;
        }
        if let Some(m) = cloned_mod {
            rewritten_modules.push((mod_idx, m));
        }
    }

    if rewritten_modules.is_empty() {
        return (Cow::Borrowed(program), report);
    }
    let mut out = program.clone();
    for (idx, module) in rewritten_modules {
        out.modules[idx] = module;
    }
    (Cow::Owned(out), report)
}

fn fuse_item(
    item: &Item,
    fresh: &mut usize,
    known: &Known<'_>,
    report: &mut FusionReport,
) -> Option<Item> {
    match &item.kind {
        ItemKind::Value { body, .. } | ItemKind::Destructure { body, .. } => {
            let mut body_copy = body.clone();
            if fuse_list::fuse_with_report(
                &mut body_copy,
                fresh,
                known,
                FuseMode::All,
                Some(report),
            ) {
                let mut out = item.clone();
                match &mut out.kind {
                    ItemKind::Value { body: dst, .. } | ItemKind::Destructure { body: dst, .. } => {
                        *dst = body_copy;
                    }
                    _ => unreachable!(),
                }
                Some(out)
            } else {
                None
            }
        }
        ItemKind::Instance { methods, .. } => {
            let mut changed = false;
            let mut new_methods: Vec<(String, Expr)> = Vec::with_capacity(methods.len());
            for (name, body) in methods {
                let mut body_copy = body.clone();
                if fuse_list::fuse_with_report(
                    &mut body_copy,
                    fresh,
                    known,
                    FuseMode::All,
                    Some(report),
                ) {
                    changed = true;
                }
                new_methods.push((name.clone(), body_copy));
            }
            if changed {
                let mut out = item.clone();
                if let ItemKind::Instance { methods: dst, .. } = &mut out.kind {
                    *dst = new_methods;
                }
                Some(out)
            } else {
                None
            }
        }
        ItemKind::Foreign(_) | ItemKind::Constructor(_) | ItemKind::Service { .. } => None,
    }
}

fn is_user_module(module: &Module, has_std_pkg: bool) -> bool {
    if has_std_pkg {
        module.package.as_deref() != Some("std")
    } else {
        !is_known_stdlib_name(&module.name)
    }
}

fn is_fused_stdlib_module(name: &str) -> bool {
    matches!(name, "List" | "OwnedArray.Core" | "Seq")
        || name.starts_with("List.")
        || name.starts_with("Seq.")
}

fn is_known_stdlib_name(name: &str) -> bool {
    matches!(
        name,
        "Prelude"
            | "Core"
            | "Instances"
            | "Option"
            | "Result"
            | "Int"
            | "Float"
            | "String"
            | "Bool"
            | "Collections"
            | "Proven"
            | "List"
            | "Bytes"
            | "OwnedArray"
            | "Seq"
            | "Ref"
            | "Atomic"
            | "Scope"
            | "Effect"
            | "Local"
    ) || name.starts_with("List.")
        || name.starts_with("OwnedArray.")
        || name.starts_with("Seq.")
        || name.starts_with("Std.")
        || name.starts_with("Local.")
}
