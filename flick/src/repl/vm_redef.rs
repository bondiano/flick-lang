//! Live `:redef`, `:migrate`, `redef-mode`, and `Ref`/value state-cell
//! registration on [`VmReplEngine`].

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::slice;

use flick_core::iface::{Export, Interface, Namespace};
use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::Compilation;
use flick_core::repl::{
    DependentPhrase, MigrateCellPlan, MigratedCellTarget, RedefPlan, Session, SessionPhraseKind,
    TypePrintContext, ValueRedefTarget, format_redef_incompatible_report,
};
use flick_core::types::{Type, show_signature, show_type};
use flick_vm::repl_host::remap_program_globals;
use flick_vm::session::{
    MigrationBatchRequest, StateCellSpec, StateMigration, SwapBinding, SwapDefinitionsRequest,
};

use super::compare::history::CAPTURE_LIMITS;
use super::compare::literal::let_declaration_for_binder;
use super::config::RedefMode;
use super::engine::{EngineResponse, notify_execution_start};
use super::output::accelerate_list_range;
use super::vm_engine::VmReplEngine;
use super::vm_errors;

const MIGRATION_FUEL_LIMIT: u64 = 1_000_000;

impl VmReplEngine {
    pub(super) fn set_redef_mode_impl(&mut self, mode: RedefMode) {
        self.project_state.redef_mode = mode;
    }

    pub(super) const fn redef_mode_impl(&self) -> RedefMode {
        self.project_state.redef_mode
    }

    /// Registers committed REPL phrase interfaces, binding schemes, and `Ref`
    /// state cells on [`flick_vm::repl_host::ReplHost`] so `:redef` and
    /// `:migrate` see exact types.
    pub(super) fn register_repl_exports(
        &mut self,
        module: &str,
        names: &[Export],
        interface: &Interface,
    ) {
        self.host.register_module_interface(interface.clone());
        for exp in names {
            if exp.entity.module != module || exp.entity.namespace != Namespace::Value {
                continue;
            }
            let Some(scheme) = exp.scheme.as_ref() else {
                continue;
            };
            let mem_name = MemoryName::new(module, &exp.entity.name);
            self.host
                .register_binding_scheme(mem_name.clone(), scheme.clone());
            if let Some(inner_ty) = Session::unwrap_ref_type(scheme)
                && self.host.has_global(&mem_name)
            {
                let _ = self.host.ensure_state_cell(StateCellSpec {
                    name: mem_name,
                    ty: inner_ty,
                    is_ref: true,
                });
            }
        }
    }

    pub(super) fn redef_impl(&mut self, input: &str) -> EngineResponse {
        self.last_committed = None;
        let plan = match self.session.plan_redef(input) {
            Ok(plan) => plan,
            Err(diagnostics) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: vm_errors::render_diagnostics(
                        &self.session,
                        &diagnostics,
                        self.print_options.color,
                    ),
                };
            }
        };
        match plan {
            RedefPlan::Incompatible {
                target_module,
                name,
                old_scheme,
                new_scheme,
                reason,
                dependents,
                project_dependents,
            } => EngineResponse::Error {
                stdout: String::new(),
                message: format_redef_incompatible_report(
                    &target_module,
                    &name,
                    &old_scheme,
                    &new_scheme,
                    &reason,
                    &dependents,
                    &project_dependents,
                ),
            },
            RedefPlan::ValueSwap {
                new_decl_source,
                compilation,
                check_module,
                targets,
                dependents,
                project_dependents,
            } => self.execute_value_redef(
                &new_decl_source,
                &compilation,
                &check_module,
                &targets,
                &dependents,
                &project_dependents,
            ),
            RedefPlan::TypeMigration {
                type_name,
                new_decl_source,
                check_module,
                compilation,
                migrate_entry,
                migrate_scheme,
                cells,
                ..
            } => self.execute_type_migration(
                input.trim(),
                &type_name,
                &new_decl_source,
                &check_module,
                &compilation,
                &migrate_entry,
                &migrate_scheme,
                &cells,
            ),
            RedefPlan::CellMigration(plan) => self.execute_cell_migration(plan),
        }
    }

    pub(super) fn migrate_impl(&mut self, cell: &str, expr: &str) -> EngineResponse {
        self.last_committed = None;
        let plan = match self.session.plan_migrate(cell, expr) {
            Ok(plan) => plan,
            Err(diagnostics) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: vm_errors::render_diagnostics(
                        &self.session,
                        &diagnostics,
                        self.print_options.color,
                    ),
                };
            }
        };
        self.execute_cell_migration(plan)
    }

    fn execute_value_redef(
        &mut self,
        new_decl_source: &str,
        compilation: &Compilation,
        check_module: &str,
        targets: &[ValueRedefTarget],
        dependents: &[DependentPhrase],
        project_dependents: &[String],
    ) -> EngineResponse {
        let entries: Vec<MemoryName> = targets
            .iter()
            .map(|t| MemoryName::new(check_module, &t.name))
            .collect();
        let mut lowered = match self.lower_phrase(compilation, &entries) {
            Ok(lowered) => lowered,
            Err(err) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed during `:redef`: {err}"),
                };
            }
        };
        accelerate_list_range(&mut lowered.program);

        let mut remap = BTreeMap::new();
        let mut swap_bindings = Vec::with_capacity(targets.len());
        for t in targets {
            let from = MemoryName::new(check_module, &t.name);
            let to = MemoryName::new(&t.target_module, &t.name);
            remap.insert(from, to.clone());
            // Ensure the VM knows the old binding scheme before checking subsumption.
            if self.host.binding_scheme(&to).is_none() {
                self.host
                    .register_binding_scheme(to.clone(), t.old_scheme.clone());
            }
            swap_bindings.push(SwapBinding {
                name: to,
                new_scheme: Some(t.new_scheme.clone()),
            });
        }
        remap_program_globals(&mut lowered.program, &remap);

        let request = SwapDefinitionsRequest::new(lowered.program, swap_bindings);
        if let Err(err) = self.host.swap_definitions(request) {
            return EngineResponse::Error {
                stdout: String::new(),
                message: format!("`:redef` failed (session unchanged): {err}"),
            };
        }
        self.session.commit_redef_value(targets, new_decl_source);
        let target_module = targets.first().map_or_default(|t| t.target_module.clone());
        self.compare_history
            .record_redef(target_module, new_decl_source.to_owned());
        self.record_vm_committed(SessionPhraseKind::Redef, new_decl_source);
        EngineResponse::Output {
            stdout: String::new(),
            result: Some(format_value_swap_summary(
                targets,
                dependents,
                project_dependents,
            )),
        }
    }

    #[allow(clippy::too_many_arguments, clippy::too_many_lines)]
    fn execute_type_migration(
        &mut self,
        full_input: &str,
        type_name: &str,
        new_decl_source: &str,
        check_module: &str,
        compilation: &Compilation,
        migrate_entry: &str,
        migrate_scheme: &Type,
        cells: &[MigratedCellTarget],
    ) -> EngineResponse {
        let entry = MemoryName::new(check_module, migrate_entry);
        let mut lowered = match self.lower_phrase(compilation, slice::from_ref(&entry)) {
            Ok(lowered) => lowered,
            Err(err) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed for migration: {err}"),
                };
            }
        };
        accelerate_list_range(&mut lowered.program);

        if let Some(m) = compilation.modules.iter().find(|m| m.name == check_module) {
            self.host
                .register_module_interface(m.interface.as_ref().clone());
        }

        let mut migrations = Vec::with_capacity(cells.len());
        for cell in cells {
            let mem_name = MemoryName::new(&cell.source_module, &cell.name);
            if let Err(err) = self.host.ensure_state_cell(StateCellSpec {
                name: mem_name.clone(),
                ty: cell.old_inner_ty.clone(),
                is_ref: cell.is_ref,
            }) {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("cannot register state cell `{}`: {err}", cell.name),
                };
            }
            migrations.push(StateMigration {
                cell: mem_name,
                old_ty: cell.old_inner_ty.clone(),
                new_ty: cell.new_inner_ty.clone(),
                migrate_scheme: Some(migrate_scheme.clone()),
                migrate_entry: entry.clone(),
                migrate_program: lowered.program.clone(),
            });
        }

        let migrated_count = if migrations.is_empty() {
            0
        } else {
            let batch = MigrationBatchRequest::with_fuel(migrations, MIGRATION_FUEL_LIMIT);
            notify_execution_start();
            match self.host.migrate_state_cells(&batch) {
                Ok(report) => report.migrated_cells.len(),
                Err(err) => {
                    return EngineResponse::Error {
                        stdout: String::new(),
                        message: format!(
                            "migration failed and rolled back atomically (session unchanged): {err}"
                        ),
                    };
                }
            }
        };

        let (new_module, commit_comp) =
            match self
                .session
                .commit_migrated_type(new_decl_source, type_name, cells)
            {
                Ok(res) => res,
                Err(diagnostics) => {
                    return EngineResponse::Error {
                        stdout: String::new(),
                        message: vm_errors::render_diagnostics(
                            &self.session,
                            &diagnostics,
                            self.print_options.color,
                        ),
                    };
                }
            };

        if let Some(m) = commit_comp.modules.iter().find(|m| m.name == new_module) {
            self.host
                .register_module_interface(m.interface.as_ref().clone());
        }
        if !cells.is_empty() {
            let commit_entries: Vec<MemoryName> = cells
                .iter()
                .map(|c| MemoryName::new(&new_module, &c.name))
                .collect();
            let commit_lowered = match self.lower_phrase(&commit_comp, &commit_entries) {
                Ok(lowered) => lowered,
                Err(err) => {
                    self.session.rollback_last();
                    return EngineResponse::Error {
                        stdout: String::new(),
                        message: format!("VM lowering failed for migrated bindings: {err}"),
                    };
                }
            };
            let new_iface = commit_comp
                .modules
                .iter()
                .find(|m| m.name == new_module)
                .map(|m| &m.interface);
            for cell in cells {
                let from = MemoryName::new(&cell.source_module, &cell.name);
                let to = MemoryName::new(&new_module, &cell.name);
                let new_scheme = new_iface
                    .and_then(|iface| iface.find(Namespace::Value, &cell.name))
                    .and_then(|exp| exp.scheme.clone());
                if let Err(err) =
                    self.host
                        .alias_migrated_global(&commit_lowered.program, &from, &to, new_scheme)
                {
                    self.session.rollback_last();
                    return EngineResponse::Error {
                        stdout: String::new(),
                        message: format!("failed to re-bind migrated cell `{}`: {err}", cell.name),
                    };
                }
            }
        }

        self.compare_history
            .record_redef(new_module, full_input.to_owned());
        self.record_vm_committed(SessionPhraseKind::Redef, full_input);

        let cell_word = if migrated_count == 1 { "cell" } else { "cells" };
        EngineResponse::Output {
            stdout: String::new(),
            result: Some(format!(
                "redefined type {type_name} ({migrated_count} {cell_word} migrated)"
            )),
        }
    }

    #[allow(clippy::too_many_lines)]
    fn execute_cell_migration(&mut self, plan: MigrateCellPlan) -> EngineResponse {
        let entry = MemoryName::new(&plan.check_module, &plan.migrate_entry);
        let mut lowered = match self.lower_phrase(&plan.compilation, slice::from_ref(&entry)) {
            Ok(lowered) => lowered,
            Err(err) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed for migration: {err}"),
                };
            }
        };
        accelerate_list_range(&mut lowered.program);

        if let Some(m) = plan
            .compilation
            .modules
            .iter()
            .find(|m| m.name == plan.check_module)
        {
            self.host
                .register_module_interface(m.interface.as_ref().clone());
        }

        let cell_name = MemoryName::new(&plan.source_module, &plan.name);
        if let Err(err) = self.host.ensure_state_cell(StateCellSpec {
            name: cell_name.clone(),
            ty: plan.old_inner_ty.clone(),
            is_ref: plan.is_ref,
        }) {
            return EngineResponse::Error {
                stdout: String::new(),
                message: format!("cannot register state cell `{}`: {err}", plan.name),
            };
        }

        let migration = StateMigration {
            cell: cell_name.clone(),
            old_ty: plan.old_inner_ty.clone(),
            new_ty: plan.new_inner_ty.clone(),
            migrate_scheme: Some(plan.migrate_scheme),
            migrate_entry: entry,
            migrate_program: lowered.program,
        };
        let batch = MigrationBatchRequest::with_fuel(vec![migration], MIGRATION_FUEL_LIMIT);
        notify_execution_start();
        let report = match self.host.migrate_state_cells(&batch) {
            Ok(report) => report,
            Err(err) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!(
                        "migration failed and rolled back atomically (session unchanged): {err}"
                    ),
                };
            }
        };
        let version = report.migrated_cells.first().map_or(1, |c| c.version);

        let (new_module, commit_comp) =
            match self
                .session
                .commit_migrated_cell(&plan.name, &plan.new_inner_ty, plan.is_ref)
            {
                Ok(res) => res,
                Err(diagnostics) => {
                    return EngineResponse::Error {
                        stdout: String::new(),
                        message: vm_errors::render_diagnostics(
                            &self.session,
                            &diagnostics,
                            self.print_options.color,
                        ),
                    };
                }
            };
        if let Some(m) = commit_comp.modules.iter().find(|m| m.name == new_module) {
            self.host
                .register_module_interface(m.interface.as_ref().clone());
        }
        let to = MemoryName::new(&new_module, &plan.name);
        let commit_lowered = match self.lower_phrase(&commit_comp, slice::from_ref(&to)) {
            Ok(lowered) => lowered,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed for migrated cell: {err}"),
                };
            }
        };
        if let Err(err) = self.host.alias_migrated_global(
            &commit_lowered.program,
            &cell_name,
            &to,
            Some(plan.new_full_ty),
        ) {
            self.session.rollback_last();
            return EngineResponse::Error {
                stdout: String::new(),
                message: format!("failed to re-bind migrated cell `{}`: {err}", plan.name),
            };
        }

        if !plan.is_ref {
            let empty_ctx = TypePrintContext::default();
            if let Some(val) = self.host.extract_global_printable(
                &to,
                Some(&plan.new_inner_ty),
                &empty_ctx,
                &CAPTURE_LIMITS,
            ) && let Ok(decl) =
                let_declaration_for_binder(&plan.name, &val, Some(&plan.new_inner_ty), &empty_ctx)
            {
                self.compare_history.record_decl(new_module, decl.clone());
                self.record_vm_committed(SessionPhraseKind::Declaration, &decl);
            }
        }

        EngineResponse::Output {
            stdout: String::new(),
            result: Some(format!(
                "migrated {} : {} -> {} (1 cell migrated, version {version})",
                plan.name,
                show_type(&plan.old_inner_ty),
                show_type(&plan.new_inner_ty),
            )),
        }
    }
}

pub(super) fn format_value_swap_summary(
    targets: &[ValueRedefTarget],
    dependents: &[DependentPhrase],
    project_dependents: &[String],
) -> String {
    let changed: Vec<String> = targets
        .iter()
        .map(|t| format!("{} : {}", t.name, show_signature(&t.new_scheme)))
        .collect();
    let mut dep_labels: Vec<String> = dependents
        .iter()
        .map(|d| format!("<repl:{}>", d.phrase_number))
        .collect();
    dep_labels.extend(project_dependents.iter().cloned());
    let dep_text = if dep_labels.is_empty() {
        "0 dependents re-linked".to_owned()
    } else {
        format!(
            "{} dependent(s) re-linked: {}",
            dep_labels.len(),
            dep_labels.join(", ")
        )
    };
    let mut out = String::new();
    let _ = write!(
        out,
        "redefined {} (0 cells migrated; {dep_text})",
        changed.join(", ")
    );
    out
}

#[cfg(test)]
#[path = "redef_tests.rs"]
mod tests;
