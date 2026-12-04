//! Carry the author's checked hook effects and manifest grants to the Wasm backend.

use std::collections::{BTreeMap, BTreeSet};

use flick_backend::OptionValue;
use flick_core::{
    project::{Compilation, Project},
    types::Type,
};
use flick_ir::ItemKind;

const COMPILER: &str = "wit:flick:plugin/compiler@0.6.0";
const SERVICES: [(&str, &str, &str); 3] = [
    ("read-file", "ReadFile", "fs-read"),
    ("env", "Env", "env"),
    ("fetch", "Fetch", "net"),
];

pub(in crate::backends) fn plugin_effects(
    project: Option<&Project>,
    compilation: &Compilation,
) -> Vec<OptionValue> {
    let mut options = Vec::new();
    if let Some((package, grants)) = project.and_then(|p| {
        let package = &p.config.package.as_ref()?.name;
        Some((package, p.config.plugins.get(package)?))
    }) {
        for (key, allowed) in [
            ("fs-read", !grants.fs_read.is_empty()),
            ("env", !grants.env.is_empty()),
            ("net", !grants.net.is_empty()),
        ] {
            if allowed {
                options.push(OptionValue {
                    key: format!("plugin.grant.{key}"),
                    value: package.clone(),
                });
            }
        }
    }
    let mut declared = BTreeMap::new();
    for module in &compilation.modules {
        for item in &module.ir.items {
            let ItemKind::Foreign(foreign) = &item.kind else {
                continue;
            };
            let Some((COMPILER, name)) = foreign.binding.module_export() else {
                continue;
            };
            if let Some((_, service, grant)) = SERVICES.iter().find(|(method, ..)| *method == name)
            {
                declared.insert(format!("{}.{service}", module.name), *grant);
            }
        }
    }
    for module in compilation.modules.iter().filter(|m| m.package.is_none()) {
        for export in &module.ir.exports.host {
            let Some(ty) = module
                .declarations
                .exports
                .iter()
                .find(|item| item.entity.name == export.name)
                .and_then(|item| item.scheme.as_ref())
            else {
                continue;
            };
            let mut required = BTreeSet::new();
            arrow_effects(ty, &declared, &mut required);
            for grant in required {
                options.push(OptionValue {
                    key: format!("plugin.requires.{grant}"),
                    value: export.export_name.clone(),
                });
            }
        }
    }
    options
}

fn arrow_effects<'a>(
    mut ty: &Type,
    services: &BTreeMap<String, &'a str>,
    required: &mut BTreeSet<&'a str>,
) {
    loop {
        match ty {
            Type::Fun {
                effects, result, ..
            } => {
                if let Some(effects) = effects {
                    required.extend(services.iter().filter_map(|(service, grant)| {
                        contains(&effects.services, service).then_some(*grant)
                    }));
                }
                ty = result;
            }
            Type::Forall { body, .. } | Type::Captured { ty: body, .. } => ty = body,
            _ => return,
        }
    }
}

fn contains(row: &Type, name: &str) -> bool {
    match row {
        Type::Row(row) => {
            row.entries
                .iter()
                .any(|(label, _)| label.name() == Some(name))
                || row.tail.as_deref().is_some_and(|tail| contains(tail, name))
        }
        Type::Union(left, right) => contains(left, name) || contains(right, name),
        Type::Without { row, gone } => {
            !gone.iter().any(|label| label.name() == Some(name)) && contains(row, name)
        }
        _ => false,
    }
}
