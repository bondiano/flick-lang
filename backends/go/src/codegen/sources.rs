//! Source-only Go compilation (`go_sources` / `go_sources_release`) and entry
//! file selection shared with [`super::compile`].

use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap, HashSet};

use flick_backend_support::reach::{self, Key};
use flick_ir::Module;
use flick_pretty::DocumentArena;

use super::compile::{CompileTarget, compile_reached};
use super::const_inline::inline_value_hoisted_constants;
use super::file_emit::{EntryFile, init_calls, main_run_call};
use super::shape::Shape;
use super::{Input, Output, go_type};

/// Compiles every own module of `input` and its reachable built-in items into a
/// Go source module (`init.go` instead of `main.go`) without requiring a `main`
/// entry point.
pub fn go_sources(input: &Input) -> Output {
    go_sources_with_mode(input, false)
}

/// Compiles every own module of `input` into a Go source module with release
/// specialization lowerings enabled.
pub fn go_sources_release(input: &Input) -> Output {
    go_sources_with_mode(input, true)
}

fn go_sources_with_mode(input: &Input, specialized: bool) -> Output {
    let decls = go_type::type_decls(input.own, input.builtins);
    let adjusted: Vec<Cow<'_, Module>> = input
        .own
        .iter()
        .chain(input.builtins)
        .copied()
        .map(|m| inline_value_hoisted_constants(m, input.lang, &decls))
        .collect();
    let modules: Vec<&Module> = adjusted.iter().map(Cow::as_ref).collect();
    let modules = &modules[..];
    let index = reach::index(modules);
    let a = &DocumentArena::new();
    let mut keys = Vec::new();
    for module in &modules[..input.own.len()] {
        for item in &module.items {
            let defined = reach::defined(item);
            if defined.is_empty() {
                reach::uses(item, &mut keys);
            } else {
                for name in defined {
                    keys.push((module.name.clone(), name));
                }
            }
        }
    }
    let (mut reached, missing) = reach::reachable(modules, &index, &keys);
    for (m, module) in modules[..input.own.len()].iter().enumerate() {
        for i in 0..module.items.len() {
            reached.insert((m, i));
        }
    }
    compile_reached(
        input,
        modules,
        &decls,
        &index,
        a,
        (reached, missing),
        CompileTarget::Sources,
        specialized,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn build_entry_file<'a>(
    a: &'a DocumentArena<'a>,
    input: &Input,
    modules: &[&Module],
    shapes: &HashMap<Key, Shape>,
    index: &HashMap<Key, (usize, usize)>,
    reached: &HashSet<(usize, usize)>,
    skipped_instance_dicts: &HashSet<(usize, usize)>,
    item_initializers: bool,
    deps: &HashMap<String, BTreeSet<String>>,
    has_init: &HashSet<String>,
    target: CompileTarget<'a>,
) -> EntryFile<'a> {
    match target {
        CompileTarget::Main { start, roots } => EntryFile::Main(main_run_call(
            a,
            modules,
            shapes,
            index,
            reached,
            skipped_instance_dicts,
            item_initializers,
            roots,
            deps,
            has_init,
            start,
        )),
        CompileTarget::Sources => {
            let mut init_roots: Vec<String> = input.own.iter().map(|m| m.name.clone()).collect();
            let mut extra: Vec<String> = has_init.iter().cloned().collect();
            extra.sort();
            init_roots.extend(extra);
            EntryFile::Init(init_calls(
                a,
                modules,
                shapes,
                index,
                reached,
                skipped_instance_dicts,
                item_initializers,
                &init_roots,
                deps,
                has_init,
            ))
        }
    }
}
