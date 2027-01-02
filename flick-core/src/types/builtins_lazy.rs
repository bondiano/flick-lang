//! Demand-driven checking of a single pre-validated built-in module for
//! default-JS lowering, skipping Flick fallback bodies of enabled `@native`
//! overrides without re-checking the rest of the standard library.

use std::cell::Cell;
use std::ptr;

use super::{ALLOWED, builtin_sources, builtins_of};
use crate::diagnostics::{Diagnostic, codes};
use crate::iface::{Interface, MAKER, SERVER};
use crate::plugin::derive::builtin_expansion;
use crate::resolve::{self, Module};
use crate::source::SourceMap;
use crate::syntax;
use crate::types::env::Builtins;
use crate::types::{
    BuiltinCheckMode, ForeignBackendSpec, Limits, NativeOverrideEnv, Options, StaticContext,
    Thresholds, Typing, Watched, run_in_mode,
};

pub(super) type StepFinish<'a> = &'a mut dyn FnMut(&Module, &Typing, Vec<Diagnostic>);

/// Shared single-module parse, derive expansion, interface resolution and type
/// checking used by both full built-in checking and lazy per-module lowering.
#[allow(clippy::too_many_arguments)]
pub(super) fn check_builtin_step(
    name: &str,
    text: &str,
    all_names: &[(&str, &str)],
    before: &[Interface],
    known: &Builtins,
    stages_by_class: bool,
    skip_ir_types: bool,
    resolve_full: bool,
    mode: BuiltinCheckMode,
    native_overrides: &'static NativeOverrideEnv,
    finish: StepFinish<'_>,
) -> Interface {
    let mut sources = SourceMap::default();
    let file = sources.add(format!("<builtin>/{name}.fl"), text);
    let parse = syntax::parse(text, file);
    let module_syntax = resolve::module_syntax(&parse.tree, text, file);
    let (expansion, derived) = builtin_expansion(text, file, &parse.tree, name, &module_syntax);
    if let Some(first) = derived.first() {
        panic!(
            "built-in module {name} does not derive: {}: {}",
            first.code, first.message
        );
    }
    let module = Module {
        name,
        file,
        text: expansion.as_ref().map_or(text, |e| &e.text),
        tree: expansion.as_ref().map_or(&parse.tree, |e| &e.tree),
        syntax: &module_syntax,
        generated: expansion.as_ref().map_or(resolve::NO_GENERATED, |e| e.len),
    };
    let imported = |m: &str| before.iter().find(|i| i.module == m).cloned();
    let (mut interface, mut diagnostics) = if resolve_full {
        let (interface, mut diagnostics) = resolve::resolve(&module, &imported);
        diagnostics.extend(parse.diagnostics);
        diagnostics.extend(
            (module_syntax.imports.iter())
                .filter(|i| !before.iter().any(|d| d.module == i.module))
                .map(|i| {
                    let message = format!(
                        "unknown module `{}`: a built-in module imports only the ones before it",
                        i.module
                    );
                    Diagnostic::error(codes::R003, message, i.span)
                }),
        );
        (interface, diagnostics)
    } else {
        (resolve::resolve_interface(&module, &imported), Vec::new())
    };
    let local = |n: &str| all_names.iter().any(|(m, _)| *m == n);
    let options = Options {
        local: &local,
        limits: Limits::default(),
        no_let_assert: false,
        thresholds: Thresholds::default(),
        watched: Watched::none(),
        stages_by_class,
        foreign_backend: ForeignBackendSpec::default_js(),
        validate_foreign_metadata: true,
        native_overrides: Some(native_overrides),
        plugin_attributes: &[],
    };
    let effective_mode = if mode == BuiltinCheckMode::InterfaceOnly {
        let needs_body_tags = text.contains("@maker")
            || module_syntax.imports.iter().any(|i| {
                before.iter().any(|d| {
                    d.module == i.module
                        && (d.tags.contains_key(MAKER)
                            || d.tags.contains_key(SERVER)
                            || d.exports.iter().any(|e| e.entity.name == "Server"))
                })
            });
        if needs_body_tags {
            BuiltinCheckMode::Full
        } else {
            BuiltinCheckMode::InterfaceOnly
        }
    } else {
        mode
    };
    let (checked, typing, _) = run_in_mode(
        &module,
        &imported,
        known,
        options,
        &mut interface,
        StaticContext {
            skip_ir_types,
            ..StaticContext::default()
        },
        effective_mode,
    );
    if resolve_full || mode == BuiltinCheckMode::LoweringDefaultJs {
        diagnostics.extend(checked);
        if let Some(expansion) = &expansion {
            expansion.restore(&mut diagnostics, None);
        }
    }
    finish(&module, &typing, diagnostics);
    interface
}

/// What a module that comes after the first modules of `all` knows of them.
pub(super) struct Known {
    all: &'static [Interface],
    learned: usize,
    pub(super) builtins: Builtins,
}

impl Known {
    /// Of the first `count` modules of `all`; `earlier` serves when it knows
    /// no more than that.
    pub(super) fn of(all: &'static [Interface], count: usize, earlier: Option<Known>) -> Known {
        let mut known = earlier
            .filter(|k| ptr::eq(k.all, all) && k.learned <= count)
            .unwrap_or_else(|| Known {
                all,
                learned: 0,
                builtins: Builtins::default(),
            });
        for interface in &all[known.learned..count] {
            known.builtins.add_borrowed(interface);
        }
        known.learned = count;
        known
    }
}

thread_local! {
    /// Of the module checked last, for a later one.
    static KNOWN: Cell<Option<Known>> = const { Cell::new(None) };
}

/// Checks a single pre-validated built-in module at `idx` in `builtin_sources()`
/// against the interfaces before it and passes it with its typing and exported
/// interface to `with`.
pub fn check_one_for_lowering<R>(
    idx: usize,
    stages_by_class: bool,
    with: impl FnOnce(&Module, &Typing, &Interface) -> R,
) -> Option<R> {
    let sources = builtin_sources();
    let &(name, text) = sources.get(idx)?;
    let interfaces = builtins_of(stages_by_class);
    let before = &interfaces[..idx];
    let known = Known::of(interfaces, idx, KNOWN.take());
    let mut out = None;
    let mut with = Some(with);
    let _ = check_builtin_step(
        name,
        text,
        sources,
        before,
        &known.builtins,
        stages_by_class,
        false,
        false,
        BuiltinCheckMode::LoweringDefaultJs,
        NativeOverrideEnv::default_js(),
        &mut |module, typing, checked| {
            if cfg!(debug_assertions)
                && let Some(first) = checked.iter().find(|d| !ALLOWED.contains(&d.code))
            {
                panic!(
                    "built-in module {name} does not check for lowering: {}: {}",
                    first.code, first.message
                );
            }
            if let Some(f) = with.take() {
                out = Some(f(module, typing, &interfaces[idx]));
            }
        },
    );
    KNOWN.set(Some(known));
    out
}
