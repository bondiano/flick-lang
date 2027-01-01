//! Client-compiled `:redef` and `:migrate` hot-swap dispatch for [`AttachReplEngine`].

use std::collections::BTreeMap;
use std::slice;

use flick_core::iface::Namespace;
use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::Compilation;
use flick_core::repl::{
    DependentPhrase, MigrateCellPlan, MigratedCellTarget, RedefPlan, ValueRedefTarget,
    format_redef_incompatible_report, lower_compilation_against_externals,
};
use flick_core::types::{Type, show_type};
use flick_vm::attach::{
    AttachHotSwapRequest, AttachMigrationBatchPayload, AttachStateMigrationPayload,
    AttachSwapPayload, encode_cbor_b64, hash_to_hex, prepare_client_bytecode,
};
use flick_vm::image::{compiler_hash, memory_ir_hash};
use flick_vm::repl_host::remap_program_globals;

use super::engine::AttachReplEngine;
use crate::repl::engine::EngineResponse;
use crate::repl::output::accelerate_list_range;
use crate::repl::vm_redef::format_value_swap_summary;

const MIGRATION_FUEL_LIMIT: u64 = 1_000_000;

impl AttachReplEngine {
    pub(super) fn redef_impl(&mut self, input: &str) -> EngineResponse {
        let plan = match self.session.plan_redef(input) {
            Ok(plan) => plan,
            Err(diagnostics) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: self.render_diagnostics(&diagnostics),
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
            } => self.execute_attached_value_redef(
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
            } => self.execute_attached_type_migration(
                &type_name,
                &new_decl_source,
                &check_module,
                &compilation,
                &migrate_entry,
                &migrate_scheme,
                &cells,
            ),
            RedefPlan::CellMigration(plan) => self.execute_attached_cell_migration(plan),
        }
    }

    pub(super) fn migrate_impl(&mut self, cell: &str, expr: &str) -> EngineResponse {
        let plan = match self.session.plan_migrate(cell, expr) {
            Ok(plan) => plan,
            Err(diagnostics) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: self.render_diagnostics(&diagnostics),
                };
            }
        };
        self.execute_attached_cell_migration(plan)
    }

    fn execute_attached_value_redef(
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
        let extra_decls = self.extra_declarations();
        let mut lowered = match lower_compilation_against_externals(
            compilation,
            &extra_decls,
            &entries,
            &self.known_globals,
            true,
        ) {
            Ok(l) => l,
            Err(err) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed during `:redef`: {err}"),
                };
            }
        };
        accelerate_list_range(&mut lowered.program);

        let mut remap = BTreeMap::new();
        let mut wire_targets = Vec::with_capacity(targets.len());
        for t in targets {
            let from = MemoryName::new(check_module, &t.name);
            let to = MemoryName::new(&t.target_module, &t.name);
            remap.insert(from, to.clone());
            wire_targets.push((to, Some(t.old_scheme.clone()), Some(t.new_scheme.clone())));
        }
        remap_program_globals(&mut lowered.program, &remap);

        for (target_name, _, _) in &wire_targets {
            if let Err(err) =
                prepare_client_bytecode(&lowered.program, target_name, &self.known_globals)
            {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("`:redef` bytecode verification failed: {err}"),
                };
            }
        }

        let payload = AttachSwapPayload {
            incoming: lowered.program,
            targets: wire_targets,
            updated_interfaces: Vec::new(),
            eager_initialize: true,
        };
        let swap_b64 = match encode_cbor_b64(&payload) {
            Ok(s) => s,
            Err(err) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: err,
                };
            }
        };
        let req = AttachHotSwapRequest {
            compiler_hash: hash_to_hex(&compiler_hash()),
            memory_ir_hash: hash_to_hex(&memory_ir_hash()),
            swap_b64: Some(swap_b64),
            migration_b64: None,
            commit_interface_b64: None,
            alias_global: None,
        };
        match self.client.hot_swap(&req) {
            Ok(resp) => {
                self.known_globals = resp.known_globals.into_iter().collect();
                self.session.commit_redef_value(targets, new_decl_source);
                EngineResponse::Output {
                    stdout: String::new(),
                    result: Some(format_value_swap_summary(
                        targets,
                        dependents,
                        project_dependents,
                    )),
                }
            }
            Err(err) => EngineResponse::Error {
                stdout: String::new(),
                message: format!("`:redef` failed (session unchanged): {err}"),
            },
        }
    }

    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "attached type migration pipeline"
    )]
    fn execute_attached_type_migration(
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
        let extra_decls = self.extra_declarations();
        let mut lowered = match lower_compilation_against_externals(
            compilation,
            &extra_decls,
            slice::from_ref(&entry),
            &self.known_globals,
            false,
        ) {
            Ok(l) => l,
            Err(err) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed for migration: {err}"),
                };
            }
        };
        accelerate_list_range(&mut lowered.program);
        if let Err(err) = prepare_client_bytecode(&lowered.program, &entry, &self.known_globals) {
            return EngineResponse::Error {
                stdout: String::new(),
                message: err,
            };
        }

        let migrated_count = if cells.is_empty() {
            0
        } else {
            let steps: Vec<AttachStateMigrationPayload> = cells
                .iter()
                .map(|cell| AttachStateMigrationPayload {
                    cell: MemoryName::new(&cell.source_module, &cell.name),
                    is_ref: cell.is_ref,
                    old_ty: cell.old_inner_ty.clone(),
                    new_ty: cell.new_inner_ty.clone(),
                    migrate_scheme: Some(migrate_scheme.clone()),
                    migrate_entry: entry.clone(),
                    migrate_program: lowered.program.clone(),
                })
                .collect();
            let batch_payload = AttachMigrationBatchPayload {
                migrations: steps,
                fuel_limit: MIGRATION_FUEL_LIMIT,
            };
            let migration_b64 = match encode_cbor_b64(&batch_payload) {
                Ok(s) => s,
                Err(err) => {
                    return EngineResponse::Error {
                        stdout: String::new(),
                        message: err,
                    };
                }
            };
            let check_iface_b64 = compilation
                .modules
                .iter()
                .find(|m| m.name == check_module)
                .and_then(|m| encode_cbor_b64(&*m.interface).ok());
            let req = AttachHotSwapRequest {
                compiler_hash: hash_to_hex(&compiler_hash()),
                memory_ir_hash: hash_to_hex(&memory_ir_hash()),
                swap_b64: None,
                migration_b64: Some(migration_b64),
                commit_interface_b64: check_iface_b64,
                alias_global: None,
            };
            match self.client.hot_swap(&req) {
                Ok(resp) => {
                    self.known_globals = resp.known_globals.into_iter().collect();
                    resp.migrated_cells.len()
                }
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
                        message: self.render_diagnostics(&diagnostics),
                    };
                }
            };
        if !cells.is_empty() {
            let commit_entries: Vec<MemoryName> = cells
                .iter()
                .map(|c| MemoryName::new(&new_module, &c.name))
                .collect();
            let extra_decls2 = self.extra_declarations();
            let commit_lowered = match lower_compilation_against_externals(
                &commit_comp,
                &extra_decls2,
                &commit_entries,
                &self.known_globals,
                false,
            ) {
                Ok(l) => l,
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
                .map(|m| &*m.interface);
            let commit_iface_b64 = new_iface.and_then(|i| encode_cbor_b64(i).ok());
            if let Ok(prog_b64) = encode_cbor_b64(&commit_lowered.program) {
                for cell in cells {
                    let from = MemoryName::new(&cell.source_module, &cell.name);
                    let to = MemoryName::new(&new_module, &cell.name);
                    let new_scheme_b64 = new_iface
                        .and_then(|iface| iface.find(Namespace::Value, &cell.name))
                        .and_then(|exp| exp.scheme.as_ref())
                        .and_then(|s| encode_cbor_b64(s).ok());
                    let alias_req = AttachHotSwapRequest {
                        compiler_hash: hash_to_hex(&compiler_hash()),
                        memory_ir_hash: hash_to_hex(&memory_ir_hash()),
                        swap_b64: None,
                        migration_b64: None,
                        commit_interface_b64: commit_iface_b64.clone(),
                        alias_global: Some((prog_b64.clone(), from, to, new_scheme_b64)),
                    };
                    if let Ok(resp) = self.client.hot_swap(&alias_req) {
                        self.known_globals = resp.known_globals.into_iter().collect();
                    }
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

    #[expect(
        clippy::too_many_lines,
        reason = "attached single-cell migration pipeline"
    )]
    fn execute_attached_cell_migration(&mut self, plan: MigrateCellPlan) -> EngineResponse {
        let entry = MemoryName::new(&plan.check_module, &plan.migrate_entry);
        let extra_decls = self.extra_declarations();
        let mut lowered = match lower_compilation_against_externals(
            &plan.compilation,
            &extra_decls,
            slice::from_ref(&entry),
            &self.known_globals,
            false,
        ) {
            Ok(l) => l,
            Err(err) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed for migration: {err}"),
                };
            }
        };
        accelerate_list_range(&mut lowered.program);
        if let Err(err) = prepare_client_bytecode(&lowered.program, &entry, &self.known_globals) {
            return EngineResponse::Error {
                stdout: String::new(),
                message: err,
            };
        }

        let cell_name = MemoryName::new(&plan.source_module, &plan.name);
        let step = AttachStateMigrationPayload {
            cell: cell_name.clone(),
            is_ref: plan.is_ref,
            old_ty: plan.old_inner_ty.clone(),
            new_ty: plan.new_inner_ty.clone(),
            migrate_scheme: Some(plan.migrate_scheme),
            migrate_entry: entry,
            migrate_program: lowered.program,
        };
        let batch_payload = AttachMigrationBatchPayload {
            migrations: vec![step],
            fuel_limit: MIGRATION_FUEL_LIMIT,
        };
        let migration_b64 = match encode_cbor_b64(&batch_payload) {
            Ok(s) => s,
            Err(err) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: err,
                };
            }
        };
        let check_iface_b64 = plan
            .compilation
            .modules
            .iter()
            .find(|m| m.name == plan.check_module)
            .and_then(|m| encode_cbor_b64(&*m.interface).ok());
        let req = AttachHotSwapRequest {
            compiler_hash: hash_to_hex(&compiler_hash()),
            memory_ir_hash: hash_to_hex(&memory_ir_hash()),
            swap_b64: None,
            migration_b64: Some(migration_b64),
            commit_interface_b64: check_iface_b64,
            alias_global: None,
        };
        let resp = match self.client.hot_swap(&req) {
            Ok(r) => r,
            Err(err) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!(
                        "migration failed and rolled back atomically (session unchanged): {err}"
                    ),
                };
            }
        };
        self.known_globals = resp.known_globals.into_iter().collect();
        let version = resp.migrated_cells.first().map_or(1, |(_, v)| *v);

        let (new_module, commit_comp) =
            match self
                .session
                .commit_migrated_cell(&plan.name, &plan.new_inner_ty, plan.is_ref)
            {
                Ok(res) => res,
                Err(diagnostics) => {
                    return EngineResponse::Error {
                        stdout: String::new(),
                        message: self.render_diagnostics(&diagnostics),
                    };
                }
            };
        let to = MemoryName::new(&new_module, &plan.name);
        let extra_decls2 = self.extra_declarations();
        if let Ok(commit_lowered) = lower_compilation_against_externals(
            &commit_comp,
            &extra_decls2,
            slice::from_ref(&to),
            &self.known_globals,
            false,
        ) && let Ok(prog_b64) = encode_cbor_b64(&commit_lowered.program)
        {
            let commit_iface_b64 = commit_comp
                .modules
                .iter()
                .find(|m| m.name == new_module)
                .and_then(|m| encode_cbor_b64(&*m.interface).ok());
            let alias_req = AttachHotSwapRequest {
                compiler_hash: hash_to_hex(&compiler_hash()),
                memory_ir_hash: hash_to_hex(&memory_ir_hash()),
                swap_b64: None,
                migration_b64: None,
                commit_interface_b64: commit_iface_b64,
                alias_global: Some((
                    prog_b64,
                    cell_name,
                    to,
                    encode_cbor_b64(&plan.new_full_ty).ok(),
                )),
            };
            if let Ok(r2) = self.client.hot_swap(&alias_req) {
                self.known_globals = r2.known_globals.into_iter().collect();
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
