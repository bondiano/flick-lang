//! Open-import synthesis for loaded project/`:load`ed modules and IR dependency
//! extraction for [`Session`].

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::iter::once;

use super::Session;
use super::deps::{Via, each_reference};
use super::let_bang::is_internal_binding;
use super::project_load::LoadedModuleState;
use super::render::{Name, Space};
use crate::iface::{Export, Interface, Namespace};
use crate::ir;
use crate::project::{Compilation, Compiled};
use crate::resolve::Import;
use crate::types::written;

struct OpenExport<'a> {
    export: &'a Export,
    members: Vec<&'a Export>,
}

impl<'a> OpenExport<'a> {
    fn exposing_item(&self) -> String {
        if self.members.is_empty() {
            self.export.entity.name.clone()
        } else {
            format!("{}(..)", self.export.entity.name)
        }
    }

    fn exports(self) -> impl Iterator<Item = &'a Export> {
        once(self.export).chain(self.members)
    }
}

impl Session {
    /// Builds the full `import` header for a REPL phrase, query, view, or pending
    /// IDE analysis, combining earlier phrases, explicit user imports, loaded
    /// project/`:load`ed modules, and `:module <M>` focused private bindings.
    pub(super) fn scope_imports(&self, own: &BTreeSet<Name>, again: &[Import]) -> String {
        let earlier: Vec<String> = self.phrases.iter().map(|p| p.module.clone()).collect();
        let mut out = (self.scope).imports(&earlier, own, again, &|id| {
            self.import_path(id).into_owned()
        });
        if self.loaded_modules.is_empty() {
            return out;
        }
        let open_by_module = self.compute_project_open_exports(own, again);
        for (module, _) in self.auto_imported(again) {
            let _ = write!(out, "import {}", self.import_path(module));
            if let Some(items) = open_by_module.get(module.as_str())
                && !items.is_empty()
            {
                let items: Vec<_> = items.iter().map(OpenExport::exposing_item).collect();
                let _ = write!(out, " exposing ({})", items.join(", "));
            }
            out.push('\n');
        }
        out
    }

    /// The loaded modules a phrase imports by itself. Of two with one path it
    /// is the one the path alone names, unless an import took the name.
    fn auto_imported<'s>(
        &'s self,
        again: &[Import],
    ) -> impl Iterator<Item = (&'s String, &'s LoadedModuleState)> {
        (self.loaded_modules.iter()).filter(move |&(module, state)| {
            let path = written(module);
            let named = self.module_id(&path).unwrap_or_else(|| path.to_string());
            let other = self.loaded_modules.get(&named).filter(|_| named != *module);
            let mut explicit = (self.scope.modules.iter())
                .chain(again.iter().map(|import| (&import.module, &import.alias)));
            is_auto_importable(state)
                && !other.is_some_and(is_auto_importable)
                && !explicit.any(|(id, alias)| {
                    let qualifier = alias.as_deref().map_or_else(|| written(id), Cow::Borrowed);
                    id == module || qualifier == path
                })
        })
    }

    /// Project exports brought into the current session by implicit imports.
    pub(super) fn project_open_exports(&self) -> Vec<&Export> {
        self.compute_project_open_exports(&BTreeSet::new(), &[])
            .into_values()
            .flatten()
            .flat_map(OpenExport::exports)
            .collect()
    }

    #[expect(
        clippy::too_many_lines,
        reason = "two-pass unambiguous open-import builder for types, constructors, and values"
    )]
    fn compute_project_open_exports(
        &self,
        own: &BTreeSet<Name>,
        again: &[Import],
    ) -> BTreeMap<&str, Vec<OpenExport<'_>>> {
        let mut providers: BTreeMap<(Space, &str), BTreeSet<&str>> = BTreeMap::new();
        let active = self.active_module.as_deref();
        let mut active_names: BTreeSet<(Space, &str)> = BTreeSet::new();

        for (module, state) in self.auto_imported(again) {
            let iface = if active == Some(module.as_str()) {
                &state.private_view
            } else {
                &state.interface
            };
            for export in &iface.exports {
                if !is_exposable_ident(export) {
                    continue;
                }
                let key = (
                    Space::of(export.entity.namespace),
                    export.entity.name.as_str(),
                );
                if active == Some(module.as_str()) {
                    active_names.insert(key);
                } else {
                    providers.entry(key).or_default().insert(module.as_str());
                }
            }
        }

        let is_openable = |module: &str, is_focused: bool, space: Space, name: &str| -> bool {
            if own.contains(&(space, name.to_owned()))
                || self.scope.names.contains_key(&(space, name.to_owned()))
            {
                return false;
            }
            if is_focused {
                return true;
            }
            if active_names.contains(&(space, name)) {
                return false;
            }
            providers
                .get(&(space, name))
                .is_some_and(|mods| mods.len() == 1 && mods.contains(module))
        };

        let mut per_module = BTreeMap::new();
        for (module, state) in self.auto_imported(again) {
            let is_focused = active == Some(module.as_str());
            let iface = if is_focused {
                &state.private_view
            } else {
                &state.interface
            };
            let mut items = Vec::new();
            let mut covered: BTreeSet<(Space, &str)> = BTreeSet::new();
            for export in &iface.exports {
                if export.entity.namespace != Namespace::Type || !is_exposable_ident(export) {
                    continue;
                }
                let name = export.entity.name.as_str();
                if !is_openable(module, is_focused, Space::Con, name) {
                    continue;
                }
                let members: Vec<&Export> = iface.members(name).collect();
                let can_expand_members = !members.is_empty()
                    && members.iter().all(|m| {
                        is_exposable_ident(m)
                            && is_openable(
                                module,
                                is_focused,
                                Space::of(m.entity.namespace),
                                m.entity.name.as_str(),
                            )
                    });
                if covered.insert((Space::Con, name)) {
                    let members = if can_expand_members {
                        for m in &members {
                            covered.insert((Space::of(m.entity.namespace), m.entity.name.as_str()));
                        }
                        members
                    } else {
                        Vec::new()
                    };
                    items.push(OpenExport { export, members });
                }
            }
            for export in &iface.exports {
                if export.entity.namespace == Namespace::Type || !is_exposable_ident(export) {
                    continue;
                }
                let space = Space::of(export.entity.namespace);
                let name = export.entity.name.as_str();
                if !is_openable(module, is_focused, space, name) {
                    continue;
                }
                if covered.insert((space, name)) {
                    items.push(OpenExport {
                        export,
                        members: Vec::new(),
                    });
                }
            }
            per_module.insert(module.as_str(), items);
        }
        per_module
    }
}

fn is_auto_importable(state: &LoadedModuleState) -> bool {
    !state.interface.private
        && state.interface.member_of.is_none()
        && state.interface.parameterized.is_none()
        && !state.name.is_empty()
}

fn is_exposable_ident(export: &Export) -> bool {
    let name = export.entity.name.as_str();
    if name.is_empty() || is_internal_binding(name) || name.contains('$') {
        return false;
    }
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    let valid_start = match export.entity.namespace {
        Namespace::Value => first.is_ascii_lowercase() || first == '_',
        Namespace::Type | Namespace::Constructor => first.is_ascii_uppercase(),
    };
    valid_start && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

pub(super) fn build_private_view(exported: &Interface, declarations: &Interface) -> Interface {
    let mut view = exported.clone();
    for export in &declarations.exports {
        if !view.exports.iter().any(|e| e.entity == export.entity) {
            view.exports.push(export.clone());
        }
    }
    view.hidden.clear();
    view
}

/// Collects every external `(module, name)` global reference inside `module`'s IR.
pub(super) fn collect_ir_global_deps(module: &ir::Module) -> BTreeSet<(String, String)> {
    external_references(module, Via::Name)
}

/// Collects the instances of other modules `module`'s evidence stands on.
pub(super) fn collect_ir_evidence(module: &ir::Module) -> BTreeSet<(String, String)> {
    external_references(module, Via::Instance)
}

fn external_references(module: &ir::Module, kind: Via) -> BTreeSet<(String, String)> {
    let mut found = BTreeSet::new();
    for item in &module.items {
        each_reference(item, &mut |via, other, name| {
            if via == kind && other != module.name {
                found.insert((other.to_owned(), name.to_owned()));
            }
        });
    }
    found
}

pub(super) fn find_compiled_module<'a>(
    compilation: &'a Compilation,
    module: &str,
) -> Option<&'a Compiled> {
    compilation.modules.iter().find(|m| m.name == module)
}
