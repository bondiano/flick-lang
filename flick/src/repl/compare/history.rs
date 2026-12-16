//! Session history tracking and IR dependency analysis for `:compare`.
//!
//! Records committed declarations, `let!` bindings (with extracted values and
//! types), `:handle` handlers, and `:provide` layers so `:compare` can:
//! - seed comparison backends without re-running earlier `let!` effects,
//! - refuse cleanly when `<expr>` depends on a non-data `let!` binding, and
//! - skip unused declarations tainted by non-depended non-data `let!` bindings.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::iface::Namespace;
use flick_core::repl::{Accepted, PrintLimits, PrintableValue, Session, TypePrintContext};
use flick_core::types::{Type, show_type};

use super::deps::{build_item_dependency_graph, reachable_items, transitively_dependent_modules};
use super::literal::let_declaration_for_binder;
use super::{ComparePlan, PreambleStep};
use crate::repl::vm_errors;

/// Generous extraction limits for capturing `let!` values for `:compare`.
pub const CAPTURE_LIMITS: PrintLimits = PrintLimits {
    max_depth: 64,
    max_list_items: 100_000,
    max_record_fields: 10_000,
};

/// One binder created by a committed `let!` phrase.
#[derive(Debug, Clone)]
pub struct LetBangBinder {
    pub name: String,
    pub ty: Option<Type>,
    pub display_type: String,
    pub value: Option<PrintableValue>,
}

/// One committed session phrase relevant to `:compare`.
#[derive(Debug, Clone)]
pub enum HistoryEntry {
    Decl {
        module: String,
        source: String,
    },
    LetBang {
        phrase_num: usize,
        module: String,
        binders: Vec<LetBangBinder>,
    },
    Handle {
        module: String,
        source: String,
    },
    Provide {
        module: String,
        source: String,
    },
    #[cfg_attr(not(feature = "vm"), allow(dead_code))]
    Redef {
        module: String,
        source: String,
    },
}

impl HistoryEntry {
    fn module(&self) -> &str {
        match self {
            Self::Decl { module, .. }
            | Self::LetBang { module, .. }
            | Self::Handle { module, .. }
            | Self::Provide { module, .. }
            | Self::Redef { module, .. } => module,
        }
    }
}

/// Chronological log of committed declarations, `let!` bindings, handlers, and
/// layers in an active REPL session.
#[derive(Debug, Default, Clone)]
pub struct CompareHistory {
    entries: Vec<HistoryEntry>,
}

impl CompareHistory {
    pub fn record_decl(&mut self, module: String, source: String) {
        self.entries.push(HistoryEntry::Decl { module, source });
    }

    pub fn record_let_bang(&mut self, module: String, binders: Vec<LetBangBinder>) {
        let phrase_num = phrase_number(&module).unwrap_or(self.entries.len() + 1);
        self.entries.push(HistoryEntry::LetBang {
            phrase_num,
            module,
            binders,
        });
    }

    pub fn record_handle(&mut self, module: String, source: String) {
        self.entries.push(HistoryEntry::Handle { module, source });
    }

    pub fn record_provide(&mut self, module: String, source: String) {
        self.entries.push(HistoryEntry::Provide { module, source });
    }

    #[cfg_attr(not(feature = "vm"), allow(dead_code))]
    pub fn record_redef(&mut self, module: String, source: String) {
        self.entries.push(HistoryEntry::Redef { module, source });
    }

    pub fn entries(&self) -> &[HistoryEntry] {
        &self.entries
    }

    pub fn entries_mut(&mut self) -> &mut [HistoryEntry] {
        &mut self.entries
    }
}

/// Extracts binder metadata (name, checked type, display type) from an accepted
/// `let!` phrase.
pub fn let_bang_binders_from_accepted(
    accepted: &Accepted<'_>,
    binder_names: &[String],
) -> Vec<LetBangBinder> {
    let module = &accepted.phrase.module;
    binder_names
        .iter()
        .map(|name| {
            let ty = accepted
                .phrase
                .names
                .iter()
                .find(|e| {
                    e.entity.module == *module
                        && e.entity.namespace == Namespace::Value
                        && e.entity.name == *name
                })
                .and_then(|e| e.scheme.clone())
                .or_else(|| {
                    if binder_names.len() == 1 {
                        if accepted.is_task {
                            accepted
                                .ok_type
                                .clone()
                                .or_else(|| accepted.value_type.clone())
                        } else {
                            accepted.value_type.clone()
                        }
                    } else {
                        None
                    }
                });
            let display_type = ty.as_ref().map_or_else(|| "unknown".to_owned(), show_type);
            LetBangBinder {
                name: name.clone(),
                ty,
                display_type,
                value: None,
            }
        })
        .collect()
}

/// Parses `N` from a REPL phrase module name `Repl.P<N>`.
pub fn phrase_number(module: &str) -> Option<usize> {
    module.strip_prefix("Repl.P")?.parse::<usize>().ok()
}

/// Identifies `(entry_index, binder_index, module, name)` for any `let!`
/// binders that `expr` depends on and whose runtime [`PrintableValue`] has not
/// been captured yet (for example, on live component sessions).
pub fn find_missing_let_bang_binders(
    session: &mut Session,
    history: &CompareHistory,
    expr: &str,
    color: bool,
) -> Result<Vec<(usize, usize, String, String)>, String> {
    let has_any_missing = history.entries().iter().any(|entry| {
        matches!(
            entry,
            HistoryEntry::LetBang { binders, .. } if binders.iter().any(|b| b.value.is_none())
        )
    });
    if !has_any_missing {
        return Ok(Vec::new());
    }
    let (root_module, is_effectful, compilation) = match session.enter(expr) {
        Ok(accepted) => {
            if !accepted.expression {
                session.rollback_last();
                return Err("`:compare` expects an expression, not a declaration".to_owned());
            }
            let module = accepted.phrase.module.clone();
            let is_effectful = accepted.is_task
                || !accepted.all_effects.is_empty()
                || !accepted.effects.is_empty();
            let compilation = accepted.compilation;
            session.rollback_last();
            (module, is_effectful, compilation)
        }
        Err(diagnostics) => {
            return Err(vm_errors::render_diagnostics(session, &diagnostics, color));
        }
    };
    let dep_graph = build_item_dependency_graph(&compilation);
    let mut roots = vec![(root_module, "it".to_owned())];
    if is_effectful {
        for entry in history.entries() {
            if matches!(
                entry,
                HistoryEntry::Handle { .. } | HistoryEntry::Provide { .. }
            ) {
                roots.push((entry.module().to_owned(), "*".to_owned()));
            }
        }
    }
    let expr_deps = reachable_items(&dep_graph, &roots);
    let mut missing = Vec::new();
    for (ei, entry) in history.entries().iter().enumerate() {
        if let HistoryEntry::LetBang {
            module, binders, ..
        } = entry
        {
            for (bi, binder) in binders.iter().enumerate() {
                if binder.value.is_none() && binder_depended(&expr_deps, module, &binder.name) {
                    missing.push((ei, bi, module.clone(), binder.name.clone()));
                }
            }
        }
    }
    Ok(missing)
}

/// Probes `expr` against `session` (immediately rolling back) and builds a
/// [`ComparePlan`] with literalized `let!` bindings and non-data dependency
/// checks.
///
/// `fetch_binder` is invoked lazily when a depended-on `let!` binder has no
/// cached [`PrintableValue`] yet (for example, on live component sessions).
pub fn build_compare_plan<F>(
    session: &mut Session,
    history: &mut CompareHistory,
    expr: &str,
    color: bool,
    mut fetch_binder: F,
) -> Result<ComparePlan, String>
where
    F: FnMut(&mut Session, &str, &str, Option<&Type>) -> Option<PrintableValue>,
{
    let probe = match session.enter(expr) {
        Ok(accepted) => {
            if !accepted.expression {
                session.rollback_last();
                return Err("`:compare` expects an expression, not a declaration".to_owned());
            }
            let module = accepted.phrase.module.clone();
            let is_effectful = accepted.is_task
                || !accepted.all_effects.is_empty()
                || !accepted.effects.is_empty();
            let all_effects = if accepted.all_effects.is_empty() {
                accepted.effects.clone()
            } else {
                accepted.all_effects.clone()
            };
            let display_ty = if accepted.is_task {
                accepted
                    .ok_type
                    .clone()
                    .or_else(|| accepted.value_type.clone())
            } else {
                accepted.value_type.clone()
            };
            let type_ctx = accepted.type_print_context();
            let compilation = accepted.compilation;
            session.rollback_last();
            (
                module,
                is_effectful,
                all_effects,
                display_ty,
                type_ctx,
                compilation,
            )
        }
        Err(diagnostics) => {
            return Err(vm_errors::render_diagnostics(session, &diagnostics, color));
        }
    };

    let (root_module, is_effectful, all_effects, display_ty, type_ctx, compilation) = probe;
    let dep_graph = build_item_dependency_graph(&compilation);

    // Collect every `(Repl.P*, item)` transitively referenced by `expr` (plus
    // installed handlers/layers when `expr` is effectful).
    let mut roots = vec![(root_module, "it".to_owned())];
    if is_effectful {
        for entry in history.entries() {
            if matches!(
                entry,
                HistoryEntry::Handle { .. } | HistoryEntry::Provide { .. }
            ) {
                roots.push((entry.module().to_owned(), "*".to_owned()));
            }
        }
    }
    let expr_deps = reachable_items(&dep_graph, &roots);

    // Lazily populate any missing values for depended-on `let!` binders.
    let mut missing: Vec<(usize, usize, String, String, Option<Type>)> = Vec::new();
    for (ei, entry) in history.entries().iter().enumerate() {
        if let HistoryEntry::LetBang {
            module, binders, ..
        } = entry
        {
            for (bi, binder) in binders.iter().enumerate() {
                if binder.value.is_none() && binder_depended(&expr_deps, module, &binder.name) {
                    missing.push((
                        ei,
                        bi,
                        module.clone(),
                        binder.name.clone(),
                        binder.ty.clone(),
                    ));
                }
            }
        }
    }
    for (ei, bi, module, name, ty) in missing {
        if let Some(val) = fetch_binder(session, &module, &name, ty.as_ref())
            && let HistoryEntry::LetBang { binders, .. } = &mut history.entries_mut()[ei]
        {
            binders[bi].value = Some(val);
        }
    }

    let lit = literalize_let_bangs(history.entries(), &expr_deps, &type_ctx)?;
    let tainted = transitively_dependent_modules(&dep_graph, &lit.omitted);
    let preamble = build_preamble(history.entries(), &lit.decls, &tainted);

    Ok(ComparePlan {
        expr: expr.to_owned(),
        is_effectful,
        all_effects,
        display_ty,
        preamble,
    })
}

struct LiteralizedLetBangs {
    decls: BTreeMap<String, Vec<String>>,
    omitted: BTreeSet<String>,
}

fn literalize_let_bangs(
    entries: &[HistoryEntry],
    expr_deps: &BTreeSet<(String, String)>,
    type_ctx: &TypePrintContext,
) -> Result<LiteralizedLetBangs, String> {
    let mut literalized: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut omitted_modules: BTreeSet<String> = BTreeSet::new();

    for entry in entries {
        let HistoryEntry::LetBang {
            phrase_num,
            module,
            binders,
        } = entry
        else {
            continue;
        };
        let mut decls = Vec::new();
        let mut module_omitted = false;
        for binder in binders {
            let needed = binder_depended(expr_deps, module, &binder.name);
            if let Some(val) = &binder.value {
                match let_declaration_for_binder(&binder.name, val, binder.ty.as_ref(), type_ctx) {
                    Ok(decl) => decls.push(decl),
                    Err(reason) => {
                        if needed {
                            return Err(format!(
                                "cannot compare: {} ({}) from phrase {phrase_num} is {reason}",
                                binder.name, binder.display_type
                            ));
                        }
                        module_omitted = true;
                    }
                }
            } else {
                if needed {
                    return Err(format!(
                        "cannot compare: {} ({}) from phrase {phrase_num} is not serializable plain data",
                        binder.name, binder.display_type
                    ));
                }
                module_omitted = true;
            }
        }
        if module_omitted {
            omitted_modules.insert(module.clone());
        } else if !decls.is_empty() {
            literalized.insert(module.clone(), decls);
        }
    }
    Ok(LiteralizedLetBangs {
        decls: literalized,
        omitted: omitted_modules,
    })
}

fn build_preamble(
    entries: &[HistoryEntry],
    literalized: &BTreeMap<String, Vec<String>>,
    tainted: &BTreeSet<String>,
) -> Vec<PreambleStep> {
    let mut preamble = Vec::new();
    for entry in entries {
        if tainted.contains(entry.module()) {
            continue;
        }
        match entry {
            HistoryEntry::Decl { source, .. } => {
                preamble.push(PreambleStep::Decl(source.clone()));
            }
            HistoryEntry::LetBang { module, .. } => {
                if let Some(decls) = literalized.get(module) {
                    for decl in decls {
                        preamble.push(PreambleStep::Decl(decl.clone()));
                    }
                }
            }
            HistoryEntry::Handle { source, .. } => {
                preamble.push(PreambleStep::Handle(source.clone()));
            }
            HistoryEntry::Provide { source, .. } => {
                preamble.push(PreambleStep::Provide(source.clone()));
            }
            HistoryEntry::Redef { source, .. } => {
                preamble.push(PreambleStep::Redef(source.clone()));
            }
        }
    }
    preamble
}

fn binder_depended(deps: &BTreeSet<(String, String)>, module: &str, binder: &str) -> bool {
    deps.contains(&(module.to_owned(), binder.to_owned()))
        || deps.contains(&(module.to_owned(), "*".to_owned()))
}
