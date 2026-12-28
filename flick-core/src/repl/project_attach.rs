//! Attached VM module interface seeding and session root compilation helpers.

use std::collections::{BTreeMap, BTreeSet};
use std::mem;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use flick_ir::{Exports, Initialization};

use super::project_load::{LoadedModuleState, SessionHost};
use super::project_scope::build_private_view;
use super::{ROOT, Session};
use crate::diagnostics::Diagnostic;
use crate::iface::Interface;
use crate::ir;
use crate::project::{Compilation, ModuleCache, TargetOverride, compile_for, module_name};
use crate::types::{Type, builtins};

/// Module interface and declaration metadata reported by a running VM process
/// to an attaching REPL client.
#[derive(Debug, Clone)]
pub struct AttachedModuleSpec {
    pub name: String,
    pub package: Option<String>,
    pub interface: Interface,
    pub declarations: Interface,
}

impl Session {
    /// Creates a session configured to typecheck phrases against `target`
    /// (for example `"vm"` for `vm/native`).
    pub fn with_target(target: impl Into<String>) -> Self {
        let target_name = target.into();
        let mut session = Self::new();
        let rt = (target_name != "vm").then_some(true).or(Some(false));
        session.target = Some(TargetOverride {
            target: Some(target_name),
            target_overridden: true,
            rt,
            skip_backend_check_target: true,
            ..TargetOverride::default()
        });
        session
    }

    /// Seeds module interfaces reported by an attached VM process so phrases,
    /// `:t`, `:k`, `:i`, `:browse`, `:search`, and `:redef` resolve against the
    /// remote process without reading source files from disk.
    pub fn seed_attached_modules(&mut self, modules: &[AttachedModuleSpec]) {
        let mut referenced_mods = BTreeSet::new();
        for spec in modules {
            if spec.name.starts_with("Repl.") {
                self.observe_remote_repl_module(&spec.name);
                continue;
            }
            for exp in spec
                .interface
                .exports
                .iter()
                .chain(&spec.declarations.exports)
            {
                if let Some(scheme) = &exp.scheme {
                    let _ = scheme.contains(&mut |ty| {
                        if let Type::Con { module, .. } = ty {
                            referenced_mods.insert(module.to_string());
                        }
                        false
                    });
                }
            }
            let virtual_path = PathBuf::from(format!("<attach:{}>", spec.name));
            let file = self.sources.add(virtual_path.display().to_string(), "");
            let mut private_view = build_private_view(&spec.interface, &spec.declarations);
            private_view.private = false;
            let empty_ir = Arc::new(ir::Module {
                builtin: false,
                name: spec.name.clone(),
                items: Vec::new(),
                preambles: Vec::new(),
                labels: BTreeMap::new(),
                initialization: Initialization::default(),
                types: Vec::new(),
                records: BTreeMap::new(),
                package: spec.package.clone(),
                exports: Exports::default(),
            });
            self.loaded_modules.insert(
                spec.name.clone(),
                LoadedModuleState {
                    name: spec.name.clone(),
                    path: virtual_path,
                    file,
                    package: spec.package.clone(),
                    attached: true,
                    interface: spec.interface.clone(),
                    declarations: Arc::new(spec.declarations.clone()),
                    private_view,
                    ir: empty_ir,
                },
            );
        }
        let refs_vec: Vec<String> = referenced_mods.into_iter().collect();
        self.add_qualified_module_imports(&refs_vec);
        self.rebuild_extra_interfaces();
    }

    /// Advances local phrase and redef numbering past any `Repl.P<n>` or
    /// `Repl.Redef<n>` modules already present on an attached VM process so
    /// sequential clients never collide with earlier clients' module names.
    pub fn advance_phrase_offset_past(&mut self, modules: &[String]) {
        for mod_name in modules {
            self.observe_remote_repl_module(mod_name);
        }
    }

    fn observe_remote_repl_module(&mut self, mod_name: &str) {
        if let Some(n) = mod_name
            .strip_prefix("Repl.P")
            .and_then(|rest| rest.parse::<usize>().ok())
        {
            self.phrase_offset = self.phrase_offset.max(n);
        } else if let Some(n) = mod_name
            .strip_prefix("Repl.Redef")
            .and_then(|rest| rest.parse::<usize>().ok())
        {
            self.query_counter = self.query_counter.max(n);
        }
    }

    /// Registers qualified `import <M>` headers for built-in/stdlib modules
    /// referenced by an attached VM process so signature synthesis and qualified
    /// calls resolve without requiring manual imports first.
    pub fn add_qualified_module_imports(&mut self, modules: &[String]) {
        let built = builtins();
        for mod_name in modules {
            if mod_name.starts_with("Prelude")
                || mod_name.starts_with('$')
                || mod_name.starts_with("Repl.")
                || self.loaded_modules.contains_key(mod_name)
            {
                continue;
            }
            if built.iter().any(|b| {
                b.module == *mod_name
                    && !b.private
                    && b.member_of.is_none()
                    && b.parameterized.is_none()
            }) {
                self.scope.modules.entry(mod_name.clone()).or_insert(None);
            }
        }
    }

    /// Returns all declaration interfaces registered for attached modules, used
    /// when lowering client-compiled phrases against remote globals.
    #[must_use]
    pub fn attached_declarations(&self) -> Vec<Interface> {
        self.loaded_modules
            .values()
            .filter(|m| m.attached)
            .map(|m| (*m.declarations).clone())
            .collect()
    }

    /// Builds a [`super::TypePrintContext`] combining `compilation` with all
    /// loaded/attached module interfaces in this session.
    #[must_use]
    pub fn type_print_context(
        &self,
        compilation: &Compilation,
        current_module: &str,
    ) -> super::TypePrintContext {
        let mut ifaces: Vec<&Interface> = Vec::new();
        for compiled in &compilation.modules {
            ifaces.push(&compiled.interface);
            ifaces.push(&compiled.declarations);
        }
        for state in self.loaded_modules.values() {
            ifaces.push(&state.interface);
            ifaces.push(&state.declarations);
        }
        for phrase in &self.phrases {
            ifaces.push(&phrase.interface);
        }
        super::TypePrintContext::from_interfaces(ifaces, current_module)
    }

    pub(super) fn effective_target(
        &self,
        current_repl_module: Option<&str>,
    ) -> Option<TargetOverride> {
        let mut access = self.focused_phrases.clone();
        if let (Some(repl_mod), Some(focus)) = (current_repl_module, self.active_module.as_ref()) {
            access.insert(repl_mod.to_owned(), focus.clone());
        }
        let mut ext_ifaces = BTreeMap::new();
        let mut ext_privates = BTreeMap::new();
        for state in self.loaded_modules.values() {
            if state.attached {
                ext_ifaces.insert(state.name.clone(), state.interface.clone());
                ext_privates.insert(state.name.clone(), state.private_view.clone());
            }
        }
        let has_extra = !access.is_empty() || !ext_ifaces.is_empty() || !ext_privates.is_empty();
        match (&self.target, has_extra) {
            (Some(base), _) => {
                let mut ov = base.clone();
                ov.repl_private_access = access;
                ov.external_interfaces = ext_ifaces;
                ov.external_privates = ext_privates;
                Some(ov)
            }
            (None, true) => Some(TargetOverride {
                repl_private_access: access,
                external_interfaces: ext_ifaces,
                external_privates: ext_privates,
                ..TargetOverride::default()
            }),
            (None, false) => None,
        }
    }

    pub(super) fn set_repl_imports(&self, cache: &mut ModuleCache, module: String) {
        for phrase in &self.phrases {
            if !phrase.imports_at_entry.is_empty() {
                cache
                    .repl_imports
                    .insert(phrase.module.clone(), Arc::clone(&phrase.imports_at_entry));
            }
        }
        if !self.live_schemes.is_empty() {
            cache
                .repl_imports
                .insert(module, Arc::clone(&self.live_schemes));
        }
    }

    pub(super) fn compile_roots(
        &mut self,
        roots: &[PathBuf],
        use_session_cache: bool,
        use_pinned: bool,
    ) -> (Vec<Diagnostic>, Compilation) {
        if use_session_cache {
            let mut cache = mem::take(&mut self.cache);
            let out = self.compile_roots_with(roots, None, &mut cache, use_pinned, None);
            self.cache = cache;
            out
        } else {
            let mut local_cache = ModuleCache::default();
            self.compile_roots_with(roots, None, &mut local_cache, use_pinned, None)
        }
    }

    pub(super) fn compile_roots_with(
        &mut self,
        roots: &[PathBuf],
        target_override: Option<&TargetOverride>,
        cache: &mut ModuleCache,
        use_pinned: bool,
        buffer: Option<(&Path, &str)>,
    ) -> (Vec<Diagnostic>, Compilation) {
        let current_repl_mod = roots
            .first()
            .filter(|r| self.files.contains_key(*r))
            .and_then(|r| {
                let rel = r
                    .strip_prefix(self.project.source_root())
                    .or_else(|_| r.strip_prefix(ROOT))
                    .ok()?;
                module_name(rel)
            });
        let target = match target_override {
            Some(ov) => {
                let mut cloned = ov.clone();
                if cloned.repl_private_access.is_empty() {
                    cloned.repl_private_access.clone_from(&self.focused_phrases);
                    if let (Some(repl_mod), Some(focus)) =
                        (current_repl_mod.as_deref(), self.active_module.as_ref())
                    {
                        cloned
                            .repl_private_access
                            .insert(repl_mod.to_owned(), focus.clone());
                    }
                }
                if cloned.external_interfaces.is_empty() {
                    for state in self.loaded_modules.values() {
                        if state.attached {
                            cloned
                                .external_interfaces
                                .insert(state.name.clone(), state.interface.clone());
                            cloned
                                .external_privates
                                .insert(state.name.clone(), state.private_view.clone());
                        }
                    }
                }
                Some(cloned)
            }
            None => self.effective_target(current_repl_mod.as_deref()),
        };
        let host = SessionHost {
            files: &self.files,
            pinned: use_pinned.then_some(&self.pinned_modules),
            buffer,
            source_root: self.project.source_root(),
            external: self.external_host.as_deref(),
            // the field, not `selected_packages`: the sources are borrowed apart
            packages: (!self.has_external_project).then_some(&self.packages[..]),
            package_selection: (!self.has_external_project).then_some(self.package_selection),
        };
        let project = if self.has_external_project || self.external_host.is_none() {
            Some(&self.project)
        } else {
            roots
                .iter()
                .any(|r| self.files.contains_key(r))
                .then_some(&self.project)
        };
        if let Some(module) = current_repl_mod {
            self.set_repl_imports(cache, module);
        }
        let (diagnostics, compilation, _) = compile_for(
            &host,
            &mut self.sources,
            project,
            roots,
            None,
            target.as_ref(),
            Some(cache),
        );
        cache.repl_imports.clear();
        (diagnostics, compilation)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn attached_session_advances_phrase_and_redef_numbers_past_remote_repl_modules() {
        let mut session = Session::with_target("vm");
        session.seed_attached_modules(&[
            AttachedModuleSpec {
                name: "Repl.P2".to_owned(),
                package: None,
                interface: Interface {
                    module: "Repl.P2".to_owned(),
                    ..Interface::default()
                },
                declarations: Interface {
                    module: "Repl.P2".to_owned(),
                    ..Interface::default()
                },
            },
            AttachedModuleSpec {
                name: "Repl.Redef4".to_owned(),
                package: None,
                interface: Interface {
                    module: "Repl.Redef4".to_owned(),
                    ..Interface::default()
                },
                declarations: Interface {
                    module: "Repl.Redef4".to_owned(),
                    ..Interface::default()
                },
            },
        ]);
        session.advance_phrase_offset_past(&["Repl.P3".to_owned(), "Repl.Redef5".to_owned()]);

        assert_eq!(session.next_phrase_number(), 4);
        assert_eq!(session.next_query_id(), 6);
        let accepted = session.enter("1 + 2").expect("enter expression");
        assert_eq!(accepted.phrase.module, "Repl.P4");
    }
}
