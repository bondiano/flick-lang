//! Gated service root-handler tables (`FLICK-E020`) and Effect-adapter
//! foreign checks for environment preflight.

use std::collections::HashSet;

use super::HandlesService;
use super::locals::reachable_block_stmts;
use crate::diagnostics::{Diagnostic, codes};
use crate::effects::{self, bindings};
use crate::ir::{Expr, ExprKind, Foreign, ForeignMode, Handler, Item, Stmt};
use crate::project::config::BackendEnvironment;
use crate::project::environment::{BackendTags, ResolvedEnvironment};
use crate::source::Span;

/// Built-in services that need an explicit environment root handler.
const DEFAULT_GATED: &[&str] = &["Database", "Db", "Server"];

/// Dynamic table of gated services (up to 64 distinct short service names)
/// combining [`DEFAULT_GATED`] with every service declared across known
/// backend descriptors (`BackendTags.handled_services`).
#[derive(Debug, Clone)]
pub(super) struct GatedTable {
    services: Vec<String>,
    backend_handled: Vec<(String, String, Vec<String>)>,
}

impl GatedTable {
    pub(super) fn from_backends(backends: &[BackendTags]) -> Self {
        let mut services: Vec<String> = DEFAULT_GATED.iter().map(|&s| s.to_owned()).collect();
        let mut backend_handled = Vec::new();
        for backend in backends {
            for (b, p, handled) in &backend.handled_services {
                backend_handled.push((b.clone(), p.clone(), handled.clone()));
                for name in handled {
                    if services.len() < 64 && !services.iter().any(|existing| existing == name) {
                        services.push(name.clone());
                    }
                }
            }
        }
        Self {
            services,
            backend_handled,
        }
    }

    pub(super) fn service_name<'a>(&self, effect: &'a str) -> Option<&'a str> {
        let name = effect.rsplit('.').next()?;
        self.services
            .iter()
            .any(|gated| gated == name)
            .then_some(name)
    }

    pub(super) fn bit(&self, effect: &str) -> u64 {
        let Some(name) = effect.rsplit('.').next() else {
            return 0;
        };
        self.services
            .iter()
            .position(|gated| gated == name)
            .map_or(0, |idx| 1_u64 << idx)
    }

    pub(super) fn handler_mask(&self, handler: &Handler) -> u64 {
        handler
            .effects
            .iter()
            .fold(0, |mask, handled| mask | self.bit(&handled.effect))
    }

    fn backend_declares_handled(&self, env: &ResolvedEnvironment, name: &str) -> Option<bool> {
        let mut saw_env = false;
        for (b, p, services) in &self.backend_handled {
            if b == &env.backend && p == &env.platform {
                saw_env = true;
                if services.iter().any(|s| s == name) {
                    return Some(true);
                }
            }
        }
        saw_env.then_some(false)
    }

    pub(super) fn env_handled_mask(
        &self,
        env: &ResolvedEnvironment,
        handles_service: Option<HandlesService<'_>>,
    ) -> u64 {
        self.services.iter().fold(0, |mask, name| {
            let default_host_handled = DEFAULT_GATED.contains(&name.as_str())
                && (handles(&env.pair(), name)
                    || env.tags.contains("node")
                    || env.tags.contains("native"));
            let host_handled = env.host_package.is_some()
                && (env.tags.contains("node") || env.tags.contains("native"));
            let handled = match handles_service
                .and_then(|f| f(name))
                .or_else(|| self.backend_declares_handled(env, name))
            {
                Some(true) => true,
                Some(false) => host_handled,
                None => default_host_handled || host_handled,
            };
            if handled { mask | self.bit(name) } else { mask }
        })
    }
}

/// Whether `effect` (`Module.Service`) is one of the default gated services
/// and, if so, its short name.
pub fn gated_service(effect: &str) -> Option<&str> {
    let name = effect.rsplit('.').next()?;
    DEFAULT_GATED.iter().copied().find(|&gated| gated == name)
}

/// Short names of gated services that have a root handler on `environment`.
pub fn handled_services(environment: &BackendEnvironment) -> &'static [&'static str] {
    match (environment.backend.as_str(), environment.platform.as_str()) {
        ("js", "node") | ("go", "native") => DEFAULT_GATED,
        _ => &[],
    }
}

/// Whether `environment` has a root handler for the gated service `name`.
pub fn handles(environment: &BackendEnvironment, name: &str) -> bool {
    handled_services(environment).contains(&name)
}

/// Std root-handler symbols corresponding to the handled service names.
/// `Db` is gated in source checks but has no fixed std handler symbol.
pub fn std_root_handlers_for<'a>(
    services: impl IntoIterator<Item = &'a str>,
) -> Vec<(&'static str, &'static str, &'static str, &'static str)> {
    let mut out: Vec<(&'static str, &'static str, &'static str, &'static str)> = Vec::new();
    for service in services {
        match service {
            "Database" if !out.iter().any(|(s, ..)| *s == "Database") => {
                out.push(("Database", "Database", "Database", "pg"));
            }
            "Server" if !out.iter().any(|(s, ..)| *s == "Server") => {
                out.push(("Server", "Server", "Server", "handler"));
            }
            _ => {}
        }
    }
    out
}

/// Std root-handler symbols declared for an environment that hosts them.
/// `Db` is gated in source checks but has no fixed std handler symbol.
pub fn std_root_handlers(
    environment: &BackendEnvironment,
) -> Vec<(&'static str, &'static str, &'static str, &'static str)> {
    std_root_handlers_for(handled_services(environment).iter().copied())
}

/// Whether only the Effect adapter implements `foreign`, with the UI renderer `ui`.
pub(crate) fn needs_adapter(foreign: &Foreign, ui: Option<&str>) -> bool {
    (foreign.binding.module_export()).is_some_and(|(from, export)| {
        needs_adapter_of(from, export, foreign.mode == ForeignMode::Effect, ui)
    })
}

/// [`needs_adapter`] of a binding to `export` of `from`, an `Eff` when `effect`.
pub(super) fn needs_adapter_of(from: &str, export: &str, effect: bool, ui: Option<&str>) -> bool {
    let from = ui
        .filter(|_| bindings::UI_RENDERER.contains(&from))
        .unwrap_or(from);
    let native = effects::rt_specifier(from).unwrap_or_else(|| effects::effect_specifier(from));
    effects::requires_adapter(&native, export, effect)
}

pub(super) fn scan_item_gated_services(
    item: &Item,
    env: &ResolvedEnvironment,
    handles_service: Option<HandlesService<'_>>,
    gated: &GatedTable,
    covered: u64,
    reported: &mut HashSet<(String, Span)>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let initial = covered | gated.env_handled_mask(env, handles_service);
    item.each_body(&mut |expr| {
        scan_expr_gated_services(expr, env, gated, initial, reported, diagnostics);
    });
}

fn scan_expr_gated_services(
    expr: &Expr,
    env: &ResolvedEnvironment,
    gated: &GatedTable,
    covered: u64,
    reported: &mut HashSet<(String, Span)>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    match &expr.kind {
        ExprKind::Perform { effect, .. } => {
            let bit = gated.bit(effect);
            if bit != 0
                && (covered & bit) == 0
                && let Some(name) = gated.service_name(effect)
            {
                let key = (name.to_owned(), expr.span);
                if reported.insert(key) {
                    diagnostics.push(Diagnostic::error(
                        codes::E020,
                        format!(
                            "unhandled effect {name} on {}/{}",
                            env.backend, env.platform
                        ),
                        expr.span,
                    ));
                }
            }
            expr.each_child(&mut |child| {
                scan_expr_gated_services(child, env, gated, covered, reported, diagnostics);
            });
        }
        ExprKind::Handle(handler) => {
            let nested = covered | gated.handler_mask(handler);
            for handled in &handler.effects {
                for arm in &handled.operations {
                    scan_expr_gated_services(
                        &arm.function,
                        env,
                        gated,
                        covered,
                        reported,
                        diagnostics,
                    );
                }
            }
            scan_expr_gated_services(&handler.body, env, gated, nested, reported, diagnostics);
            if let Some(ret) = &handler.ret {
                scan_expr_gated_services(ret, env, gated, covered, reported, diagnostics);
            }
            for arm in &handler.errors {
                if let Some(guard) = &arm.guard {
                    scan_expr_gated_services(guard, env, gated, covered, reported, diagnostics);
                }
                scan_expr_gated_services(&arm.body, env, gated, covered, reported, diagnostics);
            }
        }
        ExprKind::Block(stmts, result) => {
            let active = reachable_block_stmts(stmts, result);
            for (stmt, is_active) in stmts.iter().zip(active) {
                if !is_active {
                    continue;
                }
                let child = match stmt {
                    Stmt::Let { value: v, .. }
                    | Stmt::Var { value: v, .. }
                    | Stmt::Assign(_, v)
                    | Stmt::Expr(v)
                    | Stmt::Fun { value: v, .. } => v,
                };
                scan_expr_gated_services(child, env, gated, covered, reported, diagnostics);
            }
            scan_expr_gated_services(result, env, gated, covered, reported, diagnostics);
        }
        _ => {
            expr.each_child(&mut |child| {
                scan_expr_gated_services(child, env, gated, covered, reported, diagnostics);
            });
        }
    }
}
