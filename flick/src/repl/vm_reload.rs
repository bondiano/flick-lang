//! Incremental `:reload` hot-swap commit and confirmed full-reload replay on
//! [`VmReplEngine`].

use std::collections::{BTreeMap, BTreeSet};
use std::mem;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::Instant;

use flick_core::iface::Interface;
use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::{Compilation, normalize};
use flick_core::repl::{
    HotSwapTarget, IncompatibleDef, ReloadPlan, TypePrintContext, format_incompatible_report,
};
use flick_vm::session::{AddedBinding, HotSwapError, SwapBinding, SwapDefinitionsRequest};
use serde_json::{Value, json};

use super::compare::history::{HistoryEntry, LetBangBinder};
use super::compare::literal::let_declaration_for_binder;
use super::config::ReplayEffectsPolicy;
use super::engine::{EngineResponse, ReloadMode, ReloadOutcome, ReplEngine};
use super::output::accelerate_list_range;
use super::vm_engine::VmReplEngine;
use super::vm_errors;
use super::vm_project::{
    collect_compilation_value_entries, discover_project_roots, format_module_list,
};
use super::watch_trace;
use crate::sources;
use crate::vm::lower;

impl VmReplEngine {
    pub(super) fn reload_impl(&mut self, mode: ReloadMode) -> ReloadOutcome {
        if self.is_pinned() {
            // only the session as a whole re-pins, see `backend_pinned`
            return ReloadOutcome::Error {
                diagnostics: Vec::new(),
                message: "a pinned session runs no sources; `:reload` builds them into the store and re-pins".to_owned(),
                already_reported: false,
            };
        }
        let started = Instant::now();
        let fresh_roots = self.session.has_external_project().then(|| {
            let tests = sources::test_files(self.session.project());
            self.session.set_test_roots(&tests);
            discover_project_roots(self.session.project())
        });
        if mode == ReloadMode::ForceFull {
            let outcome = self.execute_full_reload(fresh_roots.as_deref());
            watch_trace::phase("full-reload", started, || Value::Null);
            return outcome;
        }
        let plan = self.session.plan_reload_with_roots(fresh_roots.as_deref());
        watch_trace::phase("check", started, || json!({ "plan": plan_name(&plan) }));
        match plan {
            ReloadPlan::Unchanged { .. } => ReloadOutcome::Unchanged,
            ReloadPlan::TestsAccepted {
                revision,
                files,
                reused_modules,
            } => ReloadOutcome::HotSwapped {
                summary: format!("accepted test files {} ({revision})", files.join(", ")),
                revision,
                changed_modules: Vec::new(),
                reused_modules,
            },
            ReloadPlan::CompileError {
                diagnostics,
                already_reported,
            } => ReloadOutcome::Error {
                message: vm_errors::render_diagnostics(
                    &self.session,
                    &diagnostics,
                    self.print_options.color,
                ),
                diagnostics,
                already_reported,
            },
            ReloadPlan::Incompatible {
                incompatible,
                dependent_phrases,
                ..
            } => ReloadOutcome::NeedsConfirmation {
                report: format_incompatible_report(&incompatible, &dependent_phrases),
                incompatible,
                dependent_phrases,
            },
            ReloadPlan::HotSwap {
                compilation,
                changed_modules,
                reused_modules,
                targets,
                updated_interfaces,
                ..
            } => self.commit_hot_swap(
                &compilation,
                fresh_roots.as_deref(),
                changed_modules,
                reused_modules,
                &targets,
                updated_interfaces,
            ),
        }
    }

    fn commit_hot_swap(
        &mut self,
        compilation: &Compilation,
        fresh_roots: Option<&[PathBuf]>,
        changed_modules: Vec<String>,
        reused_modules: Vec<String>,
        targets: &[HotSwapTarget],
        updated_interfaces: Vec<Interface>,
    ) -> ReloadOutcome {
        let started = Instant::now();
        let all_entries = collect_compilation_value_entries(compilation, None);
        let mut lowered = match lower::lower(compilation, &all_entries, false) {
            Ok(lowered) => lowered,
            Err(err) => {
                return ReloadOutcome::Error {
                    diagnostics: Vec::new(),
                    message: format!("VM lowering failed during reload: {err}"),
                    already_reported: false,
                };
            }
        };
        accelerate_list_range(&mut lowered.program);
        watch_trace::phase("lower", started, || Value::Null);
        let started = Instant::now();
        let program_globals: BTreeSet<MemoryName> = lowered
            .program
            .globals
            .iter()
            .map(|g| g.name.clone())
            .collect();

        let mut swap_bindings = Vec::new();
        let mut added_bindings = Vec::new();
        for t in targets {
            let mem_name = MemoryName::new(&t.module, &t.name);
            if !program_globals.contains(&mem_name) {
                continue;
            }
            if self.host.has_global(&mem_name) {
                swap_bindings.push(SwapBinding {
                    name: mem_name,
                    new_scheme: Some(t.scheme.clone()),
                });
            } else {
                added_bindings.push(AddedBinding {
                    name: mem_name,
                    scheme: Some(t.scheme.clone()),
                });
            }
        }

        let updated_interfaces = merge_declaration_interfaces(compilation, updated_interfaces);
        let swapped_count = if swap_bindings.is_empty() && added_bindings.is_empty() {
            for iface in updated_interfaces {
                self.host.register_module_interface(iface);
            }
            0
        } else {
            let request = SwapDefinitionsRequest::new(lowered.program, swap_bindings)
                .with_added_bindings(added_bindings)
                .with_interfaces(updated_interfaces)
                .with_root_layer(lowered.root);
            match self.host.swap_definitions(request) {
                Ok(report) => report.swapped_bindings.len() + report.added_bindings.len(),
                Err(HotSwapError::Incompatible {
                    target,
                    compatibility,
                    ..
                }) => {
                    let reason = compatibility.to_string();
                    return ReloadOutcome::NeedsConfirmation {
                        incompatible: vec![IncompatibleDef {
                            module: target.module.clone(),
                            name: target.name.clone(),
                            reason,
                        }],
                        dependent_phrases: Vec::new(),
                        report: format!(
                            "cannot hot-swap `{}.{}`: {compatibility}\n\
                             previous definitions remain active until a full reload is confirmed.",
                            target.module, target.name
                        ),
                    };
                }
                Err(err) => {
                    return ReloadOutcome::Error {
                        diagnostics: Vec::new(),
                        message: format!("VM hot swap failed: {err}"),
                        already_reported: false,
                    };
                }
            }
        };

        watch_trace::phase("prepare", started, || json!({ "swapped": swapped_count }));
        if let Some(roots) = fresh_roots {
            self.session.set_project_roots(roots);
        }
        let revision = self.session.commit_loaded_compilation(compilation);
        let mods = format_module_list(&changed_modules);
        let summary = if swapped_count == 1 {
            format!("reloaded {mods} ({revision}, 1 definition hot-swapped)")
        } else {
            format!("reloaded {mods} ({revision}, {swapped_count} definitions hot-swapped)")
        };
        ReloadOutcome::HotSwapped {
            revision,
            changed_modules,
            reused_modules,
            summary,
        }
    }

    fn execute_full_reload(&mut self, fresh_roots: Option<&[PathBuf]>) -> ReloadOutcome {
        let context = self.project_state.context.clone().unwrap_or_default();
        let mut fresh =
            Self::with_project_and_config(self.print_options, context, self.host.config().clone());
        fresh.set_max_value_bytes(self.max_value_bytes_val());
        fresh.project_state.replay_effects = self.project_state.replay_effects;

        if let Some(err) = fresh.project_state.startup_error.take() {
            return ReloadOutcome::Error {
                diagnostics: mem::take(&mut fresh.project_state.startup_diagnostics),
                message: err,
                already_reported: false,
            };
        }

        let project_set: BTreeSet<PathBuf> =
            fresh_roots.map_or_default(|r| r.iter().map(|p| normalize(p)).collect());
        for path in &self.project_state.loaded_files {
            if project_set.contains(path) {
                continue;
            }
            if let EngineResponse::Error { message, .. } =
                fresh.load_file_impl(&path.to_string_lossy())
            {
                return ReloadOutcome::Error {
                    diagnostics: Vec::new(),
                    message,
                    already_reported: false,
                };
            }
        }

        if let Some(active) = self.session.active_module().map(str::to_owned) {
            let _ = fresh.session.set_active_module(Some(&active));
        }

        let mut notices = Vec::new();
        let interrupt = Arc::new(AtomicBool::new(false));
        let empty_ctx = TypePrintContext::default();
        for entry in self.compare_history.entries().to_vec() {
            replay_history_entry_on_reload(
                &mut fresh,
                entry,
                &self.project_state.let_bang_sources,
                self.project_state.replay_effects,
                &empty_ctx,
                &interrupt,
                &mut notices,
            );
        }

        let revision = self.session.project_revision().next();
        fresh.session.set_project_revision(revision);
        let changed_modules = fresh.session.loaded_module_names();
        let count = changed_modules.len();
        fresh.project_state.replay_notices.clone_from(&notices);
        fresh
            .host
            .set_breakpoints(self.host.take_carried_breakpoints());
        fresh.watch = mem::take(&mut self.watch);
        *self = fresh;
        ReloadOutcome::FullReloaded {
            revision,
            changed_modules,
            reused_modules: Vec::new(),
            summary: format!("full reload complete ({revision}, {count} module(s) loaded)"),
            notices,
        }
    }
}

fn merge_declaration_interfaces(
    compilation: &Compilation,
    mut updated: Vec<Interface>,
) -> Vec<Interface> {
    for m in &compilation.modules {
        if m.name.starts_with("Repl.") || m.test {
            continue;
        }
        if let Some(slot) = updated.iter_mut().find(|iface| iface.module == m.name) {
            for export in &m.declarations.exports {
                if !slot.exports.iter().any(|e| e.entity == export.entity) {
                    slot.exports.push(export.clone());
                }
            }
        } else {
            updated.push((*m.declarations).clone());
        }
    }
    updated
}

const fn plan_name(plan: &ReloadPlan) -> &'static str {
    match plan {
        ReloadPlan::Unchanged { .. } => "unchanged",
        ReloadPlan::TestsAccepted { .. } => "tests-accepted",
        ReloadPlan::CompileError { .. } => "compile-error",
        ReloadPlan::Incompatible { .. } => "incompatible",
        ReloadPlan::HotSwap { .. } => "hot-swap",
    }
}

fn replay_history_entry_on_reload(
    fresh: &mut VmReplEngine,
    entry: HistoryEntry,
    let_bang_sources: &BTreeMap<String, String>,
    policy: ReplayEffectsPolicy,
    empty_ctx: &TypePrintContext,
    interrupt: &Arc<AtomicBool>,
    notices: &mut Vec<String>,
) {
    match entry {
        HistoryEntry::Decl { module, source } => {
            if let EngineResponse::Error { message, .. } =
                fresh.eval(&source, Arc::clone(interrupt))
            {
                let first = message.lines().next().unwrap_or("check error");
                notices.push(format!("[reload] skipped {module}: {first}"));
            }
        }
        HistoryEntry::Handle { module, source } => {
            if let EngineResponse::Error { message, .. } =
                fresh.handle(&source, Arc::clone(interrupt))
            {
                let first = message.lines().next().unwrap_or("handle error");
                notices.push(format!("[reload] skipped handler {module}: {first}"));
            }
        }
        HistoryEntry::Provide { module, source } => {
            if let EngineResponse::Error { message, .. } =
                fresh.provide(&source, Arc::clone(interrupt))
            {
                let first = message.lines().next().unwrap_or("provide error");
                notices.push(format!("[reload] skipped layer {module}: {first}"));
            }
        }
        HistoryEntry::Redef { module, source } => {
            if let EngineResponse::Error { message, .. } = fresh.redef(&source) {
                let first = message.lines().next().unwrap_or("redef error");
                notices.push(format!("[reload] skipped redef {module}: {first}"));
            }
        }
        HistoryEntry::LetBang {
            phrase_num,
            module,
            binders,
        } => {
            replay_let_bang_on_reload(
                fresh,
                phrase_num,
                &module,
                &binders,
                let_bang_sources.get(&module),
                policy,
                empty_ctx,
                interrupt,
                notices,
            );
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "full-reload let! replay policy context"
)]
fn replay_let_bang_on_reload(
    fresh: &mut VmReplEngine,
    phrase_num: usize,
    module: &str,
    binders: &[LetBangBinder],
    raw_source: Option<&String>,
    policy: ReplayEffectsPolicy,
    empty_ctx: &TypePrintContext,
    interrupt: &Arc<AtomicBool>,
    notices: &mut Vec<String>,
) {
    let mut literal_decls = Vec::with_capacity(binders.len());
    let mut non_data_reason: Option<&'static str> = None;
    for b in binders {
        if let Some(val) = b.value.as_ref() {
            match let_declaration_for_binder(&b.name, val, b.ty.as_ref(), empty_ctx) {
                Ok(decl) => literal_decls.push(decl),
                Err(why) => {
                    non_data_reason = Some(why);
                    break;
                }
            }
        } else {
            non_data_reason = Some("runtime value not serializable");
            break;
        }
    }
    let names: Vec<&str> = binders.iter().map(|b| b.name.as_str()).collect();
    let label = names.join(", ");
    if non_data_reason.is_none() && !literal_decls.is_empty() {
        for decl in literal_decls {
            if let EngineResponse::Error { message, .. } = fresh.eval(&decl, Arc::clone(interrupt))
            {
                let first = message.lines().next().unwrap_or("error");
                notices.push(format!(
                    "[reload] could not preserve `let!` binding `{label}` from <repl:{phrase_num}>: {first}"
                ));
                return;
            }
        }
        notices.push(format!(
            "[reload] preserved `let!` binding `{label}` from <repl:{phrase_num}> as data (effect not re-run)"
        ));
        return;
    }

    let why = non_data_reason.unwrap_or("effectful value");
    match policy {
        ReplayEffectsPolicy::Refuse => {
            notices.push(format!(
                "[reload] skipped `let!` binding `{label}` from <repl:{phrase_num}> ({why}; replay-effects = refuse)"
            ));
        }
        ReplayEffectsPolicy::Warn => {
            if let Some(src) = raw_source {
                notices.push(format!(
                    "[reload] re-running `let!` binding `{label}` from <repl:{phrase_num}> ({why}; replay-effects = warn)"
                ));
                if let EngineResponse::Error { message, .. } =
                    fresh.eval(src, Arc::clone(interrupt))
                {
                    let first = message.lines().next().unwrap_or("error");
                    notices.push(format!(
                        "[reload] failed re-running `{module}` (`{label}`): {first}"
                    ));
                }
            } else {
                notices.push(format!(
                    "[reload] skipped `let!` binding `{label}` from <repl:{phrase_num}> (source unavailable)"
                ));
            }
        }
    }
}
