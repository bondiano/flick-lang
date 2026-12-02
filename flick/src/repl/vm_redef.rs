//! Live `:redef`, `:migrate`, `redef-mode`, and `Ref`/value state-cell
//! registration on [`VmReplEngine`].

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::slice;

use flick_core::iface::{Export, Interface, Namespace};
use flick_core::ir::memory::{Block, Exit, Instruction, Name as MemoryName, Operation, Program};
use flick_core::project::Compilation;
use flick_core::repl::{
    DependentPhrase, MigrateCellPlan, MigratedCellTarget, RedefPlan, Session, ValueRedefTarget,
    format_redef_incompatible_report,
};
use flick_core::types::{Type, show_signature, show_type};
use flick_vm::session::{
    MigrationBatchRequest, StateCellSpec, StateMigration, SwapBinding, SwapDefinitionsRequest,
};

use super::config::RedefMode;
use super::engine::EngineResponse;
use super::output::accelerate_list_range;
use super::vm_engine::VmReplEngine;
use super::vm_errors;
use crate::vm::lower;

const MIGRATION_FUEL_LIMIT: u64 = 1_000_000;

impl VmReplEngine {
    pub(super) fn set_redef_mode_impl(&mut self, mode: RedefMode) {
        self.project_state.redef_mode = mode;
    }

    pub(super) const fn redef_mode_impl(&self) -> RedefMode {
        self.project_state.redef_mode
    }

    /// Registers committed REPL phrase interfaces, binding schemes, and `Ref`
    /// state cells on [`VmSession`] so `:redef` and `:migrate` see exact types.
    pub(super) fn register_repl_exports(
        &mut self,
        module: &str,
        names: &[Export],
        interface: &Interface,
    ) {
        self.vm.register_module_interface(interface.clone());
        for exp in names {
            if exp.entity.module != module || exp.entity.namespace != Namespace::Value {
                continue;
            }
            let Some(scheme) = exp.scheme.as_ref() else {
                continue;
            };
            let mem_name = MemoryName::new(module, &exp.entity.name);
            self.vm
                .register_binding_scheme(mem_name.clone(), scheme.clone());
            if let Some(inner_ty) = Session::unwrap_ref_type(scheme)
                && self.vm.has_global(&mem_name)
            {
                let _ = self.vm.declare_state_cell(StateCellSpec {
                    name: mem_name,
                    ty: inner_ty,
                    is_ref: true,
                });
            }
        }
    }

    pub(super) fn redef_impl(&mut self, input: &str) -> EngineResponse {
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
                compilation,
                check_module,
                targets,
                dependents,
                project_dependents,
            } => self.execute_value_redef(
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
        let mut lowered = match lower::lower(compilation, &entries, false) {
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
            if self.vm.binding_scheme(&to).is_none() {
                self.vm
                    .register_binding_scheme(to.clone(), t.old_scheme.clone());
            }
            swap_bindings.push(SwapBinding {
                name: to,
                new_scheme: Some(t.new_scheme.clone()),
            });
        }
        remap_program_globals(&mut lowered.program, &remap);

        let request = SwapDefinitionsRequest::new(lowered.program, swap_bindings);
        if let Err(err) = self.vm.swap_definitions(request) {
            return EngineResponse::Error {
                stdout: String::new(),
                message: format!("`:redef` failed (session unchanged): {err}"),
            };
        }
        self.session.commit_redef_value(targets);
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
        type_name: &str,
        new_decl_source: &str,
        check_module: &str,
        compilation: &Compilation,
        migrate_entry: &str,
        migrate_scheme: &Type,
        cells: &[MigratedCellTarget],
    ) -> EngineResponse {
        let entry = MemoryName::new(check_module, migrate_entry);
        let mut lowered = match lower::lower(compilation, slice::from_ref(&entry), false) {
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
            self.vm.register_module_interface(m.interface.clone());
        }

        let mut migrations = Vec::with_capacity(cells.len());
        for cell in cells {
            let mem_name = MemoryName::new(&cell.source_module, &cell.name);
            if self.vm.state_cell_type(&mem_name).is_none()
                && let Err(err) = self.vm.declare_state_cell(StateCellSpec {
                    name: mem_name.clone(),
                    ty: cell.old_inner_ty.clone(),
                    is_ref: cell.is_ref,
                })
            {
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
            match self.vm.migrate_state_cells(&batch) {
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
            self.vm.register_module_interface(m.interface.clone());
        }
        if !cells.is_empty() {
            let commit_entries: Vec<MemoryName> = cells
                .iter()
                .map(|c| MemoryName::new(&new_module, &c.name))
                .collect();
            let commit_lowered = match lower::lower(&commit_comp, &commit_entries, false) {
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
                    self.vm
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
        let mut lowered = match lower::lower(&plan.compilation, slice::from_ref(&entry), false) {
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
            self.vm.register_module_interface(m.interface.clone());
        }

        let cell_name = MemoryName::new(&plan.source_module, &plan.name);
        if self.vm.state_cell_type(&cell_name).is_none()
            && let Err(err) = self.vm.declare_state_cell(StateCellSpec {
                name: cell_name.clone(),
                ty: plan.old_inner_ty.clone(),
                is_ref: plan.is_ref,
            })
        {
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
        let report = match self.vm.migrate_state_cells(&batch) {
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
            self.vm.register_module_interface(m.interface.clone());
        }
        let to = MemoryName::new(&new_module, &plan.name);
        let commit_lowered = match lower::lower(&commit_comp, slice::from_ref(&to), false) {
            Ok(lowered) => lowered,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed for migrated cell: {err}"),
                };
            }
        };
        if let Err(err) = self.vm.alias_migrated_global(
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

pub(super) fn remap_program_globals(
    program: &mut Program,
    remap: &BTreeMap<MemoryName, MemoryName>,
) {
    if remap.is_empty() {
        return;
    }
    for global in &mut program.globals {
        if let Some(target) = remap.get(&global.name) {
            global.name = target.clone();
        }
    }
    for func in program.functions.values_mut() {
        remap_block_globals(&mut func.body, remap);
    }
}

fn remap_block_globals(block: &mut Block, remap: &BTreeMap<MemoryName, MemoryName>) {
    for inst in &mut block.instructions {
        if let Instruction::Let {
            value: Operation::Global(name),
            ..
        } = inst
            && let Some(target) = remap.get(name)
        {
            *name = target.clone();
        }
    }
    if let Exit::Branch { then_, else_, .. } = &mut block.exit {
        remap_block_globals(then_, remap);
        remap_block_globals(else_, remap);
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
