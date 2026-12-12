//! Incremental `:reload` hot-swap commit and confirmed full-reload replay on
//! [`VmReplEngine`].

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::iface::Interface;
use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::{Compilation, normalize};
use flick_core::repl::{HotSwapTarget, ReloadPlan, TypePrintContext, format_incompatible_report};
use flick_vm::session::{EvalOutcome, HotSwapError, SwapBinding, SwapDefinitionsRequest};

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
use crate::vm::lower;

impl VmReplEngine {
    pub(super) fn reload_impl(&mut self, mode: ReloadMode) -> ReloadOutcome {
        let fresh_roots = self
            .session
            .has_external_project()
            .then(|| discover_project_roots(self.session.project()));
        if mode == ReloadMode::ForceFull {
            return self.execute_full_reload(fresh_roots.as_deref());
        }
        match self.session.plan_reload_with_roots(fresh_roots.as_deref()) {
            ReloadPlan::Unchanged { .. } => ReloadOutcome::Unchanged,
            ReloadPlan::CompileError {
                diagnostics,
                already_reported,
            } => ReloadOutcome::Error {
                message: vm_errors::render_diagnostics(
                    &self.session,
                    &diagnostics,
                    self.print_options.color,
                ),
                already_reported,
            },
            ReloadPlan::Incompatible {
                incompatible,
                dependent_phrases,
                ..
            } => ReloadOutcome::NeedsConfirmation {
                report: format_incompatible_report(&incompatible, &dependent_phrases),
            },
            ReloadPlan::HotSwap {
                compilation,
                changed_modules,
                targets,
                updated_interfaces,
                ..
            } => self.commit_hot_swap(&compilation, &changed_modules, &targets, updated_interfaces),
        }
    }

    fn commit_hot_swap(
        &mut self,
        compilation: &Compilation,
        changed_modules: &[String],
        targets: &[HotSwapTarget],
        updated_interfaces: Vec<Interface>,
    ) -> ReloadOutcome {
        let all_entries = collect_compilation_value_entries(compilation, None);
        let mut lowered = match lower::lower(compilation, &all_entries, false) {
            Ok(lowered) => lowered,
            Err(err) => {
                return ReloadOutcome::Error {
                    message: format!("VM lowering failed during reload: {err}"),
                    already_reported: false,
                };
            }
        };
        accelerate_list_range(&mut lowered.program);
        let program_globals: BTreeSet<MemoryName> = lowered
            .program
            .globals
            .iter()
            .map(|g| g.name.clone())
            .collect();

        let mut swap_bindings = Vec::new();
        let mut new_bindings = Vec::new();
        for t in targets {
            let mem_name = MemoryName::new(&t.module, &t.name);
            if !program_globals.contains(&mem_name) {
                continue;
            }
            if !t.is_new && self.host.has_global(&mem_name) {
                swap_bindings.push(SwapBinding {
                    name: mem_name,
                    new_scheme: Some(t.scheme.clone()),
                });
            } else {
                new_bindings.push((mem_name, t.scheme.clone()));
            }
        }

        let mut swapped_count = 0usize;
        if !swap_bindings.is_empty() {
            let request = SwapDefinitionsRequest::new(lowered.program.clone(), swap_bindings)
                .with_interfaces(updated_interfaces.clone());
            match self.host.swap_definitions(request) {
                Ok(report) => {
                    swapped_count = report.swapped_bindings.len();
                }
                Err(HotSwapError::Incompatible {
                    target,
                    compatibility,
                    ..
                }) => {
                    return ReloadOutcome::NeedsConfirmation {
                        report: format!(
                            "cannot hot-swap `{}.{}`: {compatibility}\n\
                             previous definitions remain active until a full reload is confirmed.",
                            target.module, target.name
                        ),
                    };
                }
                Err(err) => {
                    return ReloadOutcome::Error {
                        message: format!("VM hot swap failed: {err}"),
                        already_reported: false,
                    };
                }
            }
        }

        if new_bindings.is_empty() {
            for iface in updated_interfaces {
                self.host.register_module_interface(iface);
            }
        } else {
            let new_names: Vec<MemoryName> = new_bindings.iter().map(|(n, _)| n.clone()).collect();
            for iface in updated_interfaces {
                self.host.register_module_interface(iface);
            }
            for (name, scheme) in new_bindings {
                self.host.register_binding_scheme(name, scheme);
            }
            let init_outcome = self.host.eval_declarations(
                &lowered.program,
                "<reload>",
                &new_names,
                lowered.root.as_ref(),
                None,
            );
            if !matches!(init_outcome, EvalOutcome::Declaration { .. }) {
                return ReloadOutcome::Error {
                    message: format!(
                        "failed to initialize newly added definitions: {init_outcome:?}"
                    ),
                    already_reported: false,
                };
            }
            swapped_count += new_names.len();
        }

        self.session.commit_loaded_compilation(compilation);
        let mods = format_module_list(changed_modules);
        let summary = if swapped_count == 1 {
            format!("reloaded {mods} (1 definition hot-swapped)")
        } else {
            format!("reloaded {mods} ({swapped_count} definitions hot-swapped)")
        };
        ReloadOutcome::HotSwapped { summary }
    }

    fn execute_full_reload(&mut self, fresh_roots: Option<&[PathBuf]>) -> ReloadOutcome {
        let context = self.project_state.context.clone().unwrap_or_default();
        let mut fresh =
            Self::with_project_and_config(self.print_options, context, self.host.config().clone());
        fresh.set_max_value_bytes(self.max_value_bytes_val());
        fresh.project_state.replay_effects = self.project_state.replay_effects;

        if let Some(err) = fresh.project_state.startup_error.take() {
            return ReloadOutcome::Error {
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
            match entry {
                HistoryEntry::Decl { module, source } => {
                    if let EngineResponse::Error { message, .. } =
                        fresh.eval(&source, Arc::clone(&interrupt))
                    {
                        let first = message.lines().next().unwrap_or("check error");
                        notices.push(format!("[reload] skipped {module}: {first}"));
                    }
                }
                HistoryEntry::Handle { module, source } => {
                    if let EngineResponse::Error { message, .. } =
                        fresh.handle(&source, Arc::clone(&interrupt))
                    {
                        let first = message.lines().next().unwrap_or("handle error");
                        notices.push(format!("[reload] skipped handler {module}: {first}"));
                    }
                }
                HistoryEntry::Provide { module, source } => {
                    if let EngineResponse::Error { message, .. } =
                        fresh.provide(&source, Arc::clone(&interrupt))
                    {
                        let first = message.lines().next().unwrap_or("provide error");
                        notices.push(format!("[reload] skipped layer {module}: {first}"));
                    }
                }
                HistoryEntry::LetBang {
                    phrase_num,
                    module,
                    binders,
                } => {
                    replay_let_bang_on_reload(
                        &mut fresh,
                        phrase_num,
                        &module,
                        &binders,
                        self.project_state.let_bang_sources.get(&module),
                        self.project_state.replay_effects,
                        &empty_ctx,
                        &interrupt,
                        &mut notices,
                    );
                }
            }
        }

        let count = fresh.session.loaded_module_names().len();
        fresh.project_state.replay_notices.clone_from(&notices);
        fresh
            .host
            .set_breakpoints(self.host.take_carried_breakpoints());
        *self = fresh;
        ReloadOutcome::FullReloaded {
            summary: format!("full reload complete ({count} module(s) loaded)"),
            notices,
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
