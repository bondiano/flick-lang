//! Pure `Old -> New` migration planning and post-migration session commits
//! for `:redef type <T> = ... with <fn>` and `:migrate <cell> <fn>`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use super::Session;
use super::redef::{MigrateCellPlan, MigratedCellTarget, RedefPlan};
use super::render::{Layout, Space};
use crate::diagnostics::{Diagnostic, Severity};
use crate::iface::{Interface, Namespace};
use crate::project::Compilation;
use crate::source::FileId;
use crate::syntax::parse_repl_phrase;
use crate::types::ConName;
use crate::types::hot_swap::{check_migration_scheme, types_mutually_compatible};
use crate::types::{Form, Type, builtins_of, show_type};

const MIGRATE_BINDING: &str = "__repl_migrate";
const MIGRATED_CELL_STUB: &str = "__repl_migrated_cell";

impl Session {
    /// Plans `:migrate <cell> <fn>` for a live session value or `Ref` cell.
    pub fn plan_migrate(
        &mut self,
        cell_name: &str,
        mig_expr: &str,
    ) -> Result<MigrateCellPlan, Vec<Diagnostic>> {
        let cell = cell_name.trim();
        let expr = mig_expr.trim();
        let q = self.next_query_id();
        let file = self.sources.add(format!("<repl:migrate:{q}>"), expr);
        if cell.is_empty() || expr.is_empty() {
            return Err(vec![self.input_error(
                file,
                "usage: :migrate <cell> <migration_fn>".to_owned(),
            )]);
        }
        let Some((source_module, old_scheme)) = self.lookup_existing_value(cell) else {
            return Err(vec![self.input_error(
                file,
                format!("cannot `:migrate`: `{cell}` is not defined in this session"),
            )]);
        };
        let (is_ref, old_inner_ty) = match Self::unwrap_ref_type(&old_scheme) {
            Some(inner) => (true, inner),
            None => (false, old_scheme.clone()),
        };

        let check_module = format!("Repl.Mig{q}");
        let path = self.repl_module_path(&check_module);
        let mut own = BTreeSet::new();
        own.insert((Space::Value, MIGRATE_BINDING.to_owned()));
        let head = self.command_head(&check_module, &own);
        let layout = Layout::named_expression(&head, MIGRATE_BINDING, expr, None);
        let (layout, diagnostics, compilation) = self.check_and_sign(&path, layout);
        let placed = self.place(diagnostics, &path, &layout, file);
        self.files.remove(&path);
        if placed.iter().any(|d| d.severity == Severity::Error) {
            return Err(placed);
        }

        let Some(mig_scheme) = Self::binding_scheme(&compilation, &check_module, MIGRATE_BINDING)
        else {
            return Err(vec![self.input_error(
                file,
                "could not infer a type for the migration function".to_owned(),
            )]);
        };

        let Some(new_inner_ty) = extract_pure_migration_result(&mig_scheme) else {
            return Err(vec![self.input_error(
                file,
                format!(
                    "migration function must be a pure function `Old -> New`, got `{}`",
                    show_type(&mig_scheme)
                ),
            )]);
        };

        let stages_by_class = self.target.as_ref().and_then(|t| t.rt).unwrap_or(true);
        let builtin_ifaces = builtins_of(stages_by_class);
        let all_interfaces = self.all_session_interfaces();
        if let Err(compat) = check_migration_scheme(
            &mig_scheme,
            &old_inner_ty,
            &new_inner_ty,
            &all_interfaces,
            builtin_ifaces,
        ) {
            return Err(vec![self.input_error(
                file,
                format!("migration type mismatch for `{cell}`: {compat}"),
            )]);
        }

        let new_full_ty = if is_ref {
            Type::App {
                head: Box::new(Type::Con {
                    module: "Prelude".into(),
                    name: "Ref".into(),
                }),
                arg: Box::new(new_inner_ty.clone()),
            }
        } else {
            new_inner_ty.clone()
        };

        Ok(MigrateCellPlan {
            source_module,
            name: cell.to_owned(),
            is_ref,
            old_inner_ty,
            new_inner_ty,
            new_full_ty,
            check_module,
            compilation,
            migrate_entry: MIGRATE_BINDING.to_owned(),
            migrate_scheme: mig_scheme,
        })
    }

    pub(super) fn plan_type_redef_migration(
        &mut self,
        q: usize,
        decl_src: &str,
        type_name: &str,
        mig_expr: &str,
        decl_file: FileId,
    ) -> Result<RedefPlan, Vec<Diagnostic>> {
        let Some((old_type_module, old_type)) = self.lookup_existing_type(type_name) else {
            return Err(vec![self.input_error(
                decl_file,
                format!("cannot `:redef`: type `{type_name}` is not defined in this session"),
            )]);
        };

        let check_module = format!("Repl.Redef{q}");
        let path = self.repl_module_path(&check_module);
        let parsed = parse_repl_phrase(decl_src, decl_file);
        let own_info = self.phrase_own(&parsed.tree, decl_src, decl_file, false);
        let mut own = own_info.own;
        own.insert((Space::Value, MIGRATE_BINDING.to_owned()));
        let again: Vec<String> = own_info.imports.iter().map(|i| i.module.clone()).collect();
        let mut head = format!(
            "module {check_module} exposing (..)\n\
             import {} as ReplOld\n{}",
            self.import_path(&old_type_module),
            self.scope_imports(&own, &again)
        );
        let _ = writeln!(head, "{decl_src}");
        let _ = writeln!(
            head,
            "{MIGRATE_BINDING} : ReplOld.{type_name} -> {type_name}"
        );

        let mig_file = self.sources.add(format!("<repl:redef-mig:{q}>"), mig_expr);
        let layout = Layout::named_expression(&head, MIGRATE_BINDING, mig_expr, None);
        let (layout, diagnostics, compilation) = self.check_and_sign(&path, layout);
        let placed = self.place(diagnostics, &path, &layout, mig_file);
        self.files.remove(&path);
        if placed.iter().any(|d| d.severity == Severity::Error) {
            return Err(placed);
        }

        let Some(mig_scheme) = Self::binding_scheme(&compilation, &check_module, MIGRATE_BINDING)
        else {
            return Err(vec![self.input_error(
                mig_file,
                "could not infer a type for the migration function".to_owned(),
            )]);
        };

        let new_type = compilation
            .modules
            .iter()
            .find(|m| m.name == check_module)
            .and_then(|m| extract_defined_type(&m.interface, type_name))
            .unwrap_or_else(|| Type::Con {
                module: ConName::new(&check_module),
                name: type_name.into(),
            });

        let stages_by_class = self.target.as_ref().and_then(|t| t.rt).unwrap_or(true);
        let builtin_ifaces = builtins_of(stages_by_class);
        let mut all_interfaces = self.all_session_interfaces();
        if let Some(m) = compilation.modules.iter().find(|m| m.name == check_module) {
            all_interfaces.push(m.interface.clone());
        }
        if let Err(compat) = check_migration_scheme(
            &mig_scheme,
            &old_type,
            &new_type,
            &all_interfaces,
            builtin_ifaces,
        ) {
            return Err(vec![self.input_error(
                mig_file,
                format!("migration must be pure `{type_name} -> {type_name}`: {compat}"),
            )]);
        }

        let cells = self.find_cells_of_type(&old_type, &new_type, &all_interfaces, builtin_ifaces);
        Ok(RedefPlan::TypeMigration {
            type_name: type_name.to_owned(),
            old_type_module,
            new_decl_source: decl_src.to_owned(),
            check_module,
            compilation,
            migrate_entry: MIGRATE_BINDING.to_owned(),
            migrate_scheme: mig_scheme,
            old_type,
            new_type,
            cells,
        })
    }

    /// Commits a migrated type definition and re-exposes every migrated cell
    /// with its new type in a fresh phrase module `Repl.P<n>` backed by the
    /// already-migrated VM global cells.
    pub fn commit_migrated_type(
        &mut self,
        decl_source: &str,
        type_name: &str,
        cells: &[MigratedCellTarget],
    ) -> Result<(String, Compilation), Vec<Diagnostic>> {
        let mut body = String::new();
        let _ = writeln!(body, "{decl_source}");
        if !cells.is_empty() {
            let _ = writeln!(
                body,
                "{MIGRATED_CELL_STUB} : forall a. Unit -> a\n\
                 let rec {MIGRATED_CELL_STUB} __repl_u = {MIGRATED_CELL_STUB} __repl_u"
            );
            for cell in cells {
                if cell.is_ref {
                    let _ = writeln!(
                        body,
                        "{} : Ref {type_name}\nlet {} = {MIGRATED_CELL_STUB} ()",
                        cell.name, cell.name
                    );
                } else {
                    let _ = writeln!(
                        body,
                        "{} : {type_name}\nlet {} = {MIGRATED_CELL_STUB} ()",
                        cell.name, cell.name
                    );
                }
            }
        }
        let (module, compilation) = self.commit_synthetic_migration_phrase(&body, decl_source)?;
        self.push_phrase_log(
            module.clone(),
            super::phrase_log::SessionPhraseKind::Declaration,
            decl_source.to_owned(),
            Vec::new(),
        );
        Ok((module, compilation))
    }

    /// Commits a migrated single cell under its new static type in a fresh phrase
    /// module `Repl.P<n>` backed by the already-migrated VM global cell.
    pub fn commit_migrated_cell(
        &mut self,
        cell_name: &str,
        new_inner_ty: &Type,
        is_ref: bool,
    ) -> Result<(String, Compilation), Vec<Diagnostic>> {
        let ty_src = if is_ref {
            format!("Ref ({})", show_type(new_inner_ty))
        } else {
            show_type(new_inner_ty)
        };
        let body = format!(
            "{MIGRATED_CELL_STUB} : forall a. Unit -> a\n\
             let rec {MIGRATED_CELL_STUB} __repl_u = {MIGRATED_CELL_STUB} __repl_u\n\
             {cell_name} : {ty_src}\n\
             let {cell_name} = {MIGRATED_CELL_STUB} ()\n"
        );
        self.commit_synthetic_migration_phrase(&body, &format!(":migrate {cell_name}"))
    }

    fn commit_synthetic_migration_phrase(
        &mut self,
        body: &str,
        display_input: &str,
    ) -> Result<(String, Compilation), Vec<Diagnostic>> {
        let n = self.next_phrase_number();
        let module = format!("Repl.P{n}");
        let path = self.repl_module_path(&module);
        let file = self.sources.add(format!("<repl:{n}>"), display_input);
        let body_file = self.sources.add(format!("<repl:mig-commit:{n}>"), body);
        let parsed = parse_repl_phrase(body, body_file);
        let own_info = self.phrase_own(&parsed.tree, body, body_file, false);
        let again: Vec<String> = own_info.imports.iter().map(|i| i.module.clone()).collect();
        let head = format!(
            "module {module} exposing (..)\n{}",
            self.scope_imports(&own_info.own, &again)
        );
        let layout = Layout::declarations(&head, body);
        let (layout, diagnostics, compilation) = self.check_and_sign(&path, layout);
        let placed = self.place(diagnostics, &path, &layout, body_file);
        if placed.iter().any(|d| d.severity == Severity::Error) {
            self.files.remove(&path);
            return Err(placed);
        }
        self.commit_phrase(
            &path,
            module.clone(),
            file,
            &layout,
            &compilation,
            &own_info.imports,
            own_info.brought,
            BTreeMap::new(),
        );
        Ok((module, compilation))
    }

    fn lookup_existing_type(&self, type_name: &str) -> Option<(String, Type)> {
        if let Some((phrase_idx, source_mod)) =
            self.scope.names.get(&(Space::Con, type_name.to_owned()))
            && let Some(ty) = extract_defined_type(&self.phrases[*phrase_idx].interface, type_name)
        {
            return Some((source_mod.clone(), ty));
        }
        for (mod_name, state) in &self.loaded_modules {
            if let Some(ty) = extract_defined_type(&state.private_view, type_name) {
                return Some((mod_name.clone(), ty));
            }
        }
        None
    }

    pub(super) fn find_cells_of_type(
        &self,
        old_type: &Type,
        new_type: &Type,
        all_interfaces: &[Interface],
        builtins: &[Interface],
    ) -> Vec<MigratedCellTarget> {
        let mut cells = Vec::new();
        let mut shadowed_names = BTreeSet::new();
        for ((space, name), (phrase_idx, source_mod)) in &self.scope.names {
            if *space != Space::Value || name == "it" {
                continue;
            }
            shadowed_names.insert(name.clone());
            let Some(scheme) = self.phrases[*phrase_idx]
                .names
                .iter()
                .find(|e| e.entity.name == *name && e.entity.namespace == Namespace::Value)
                .and_then(|e| e.scheme.as_ref())
            else {
                continue;
            };
            let (is_ref, inner_ty) = match Self::unwrap_ref_type(scheme) {
                Some(inner) => (true, inner),
                None => (false, scheme.clone()),
            };
            if types_mutually_compatible(&inner_ty, old_type, all_interfaces, builtins) {
                cells.push(MigratedCellTarget {
                    source_module: source_mod.clone(),
                    name: name.clone(),
                    is_ref,
                    old_inner_ty: inner_ty,
                    new_inner_ty: new_type.clone(),
                });
            }
        }

        // Also scan project-loaded modules for `Ref` state cells not shadowed by a
        // REPL phrase (active focused module first, using its private view so
        // non-exported module state cells are discovered alongside exports).
        let active = self.active_module.as_deref();
        let mut scan_order: Vec<(&str, &Interface)> = Vec::with_capacity(self.loaded_modules.len());
        if let Some(active_mod) = active
            && let Some(state) = self.loaded_modules.get(active_mod)
        {
            scan_order.push((active_mod, &state.private_view));
        }
        for (mod_name, state) in &self.loaded_modules {
            if active == Some(mod_name.as_str()) {
                continue;
            }
            scan_order.push((mod_name.as_str(), &state.interface));
        }
        for (mod_name, iface) in scan_order {
            for exp in &iface.exports {
                if exp.entity.namespace != Namespace::Value
                    || exp.entity.module != mod_name
                    || exp.entity.name == "it"
                    || exp.entity.name.starts_with('$')
                    || exp.entity.name.starts_with("__repl_")
                    || shadowed_names.contains(&exp.entity.name)
                {
                    continue;
                }
                let Some(scheme) = exp.scheme.as_ref() else {
                    continue;
                };
                let Some(inner_ty) = Self::unwrap_ref_type(scheme) else {
                    continue;
                };
                if types_mutually_compatible(&inner_ty, old_type, all_interfaces, builtins) {
                    shadowed_names.insert(exp.entity.name.clone());
                    cells.push(MigratedCellTarget {
                        source_module: mod_name.to_owned(),
                        name: exp.entity.name.clone(),
                        is_ref: true,
                        old_inner_ty: inner_ty,
                        new_inner_ty: new_type.clone(),
                    });
                }
            }
        }
        cells
    }
}

fn extract_defined_type(iface: &Interface, type_name: &str) -> Option<Type> {
    let exp = iface.find(Namespace::Type, type_name)?;
    match exp.definition.as_ref().map(|d| &d.form) {
        Some(Form::Alias { body, params, .. }) if params.is_empty() => Some(body.clone()),
        _ => Some(Type::Con {
            module: ConName::new(&exp.entity.module),
            name: ConName::new(&exp.entity.name),
        }),
    }
}

fn extract_pure_migration_result(scheme: &Type) -> Option<Type> {
    let mut cur = scheme;
    while let Type::Forall { body, .. }
    | Type::Captured { ty: body, .. }
    | Type::Bounded { ty: body, .. } = cur
    {
        cur = body;
    }
    match cur {
        Type::Fun {
            effects: None,
            result,
            ..
        } => Some((**result).clone()),
        _ => None,
    }
}

/// Splits `<decl> with <mig_expr>` or `<decl> migrate <mig_expr>` at top-level
/// delimiter depth (ignoring `match ... with` and string/comment literals).
#[must_use]
pub fn split_redef_migration(input: &str) -> (&str, Option<&str>) {
    let bytes = input.as_bytes();
    let mut depth: usize = 0;
    let mut in_string = false;
    let mut escape = false;
    let mut in_match_head = false;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if in_string {
            if escape {
                escape = false;
            } else if b == b'\\' {
                escape = true;
            } else if b == b'"' {
                in_string = false;
            }
            i += 1;
            continue;
        }
        if b == b'"' {
            in_string = true;
            i += 1;
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        match b {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            _ => {}
        }
        if depth == 0 && (b.is_ascii_alphabetic() || b == b'_') {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &input[start..i];
            if word == "match" {
                in_match_head = true;
            } else if word == "with" {
                if in_match_head {
                    in_match_head = false;
                } else {
                    let left = input[..start].trim_end();
                    let right = input[i..].trim_start();
                    if !left.is_empty() && !right.is_empty() {
                        return (left, Some(right));
                    }
                }
            } else if word == "migrate" {
                let left = input[..start].trim_end();
                let right = input[i..].trim_start();
                if !left.is_empty() && !right.is_empty() {
                    return (left, Some(right));
                }
            }
            continue;
        }
        i += 1;
    }
    (input, None)
}
