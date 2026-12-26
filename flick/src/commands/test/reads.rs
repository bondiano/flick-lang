//! What a build of tests reads while it runs, beside itself: whether a run
//! that passed may stand for the next one, and what else it depends on.
//! The answer comes from the bindings the tests reach, so it holds for every
//! run of the build; one unknown binding makes the tests run each time.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

use flick_backend_support::reach::{self, Key};
use flick_core::build::builtin_bundle_of;
use flick_core::project::Compilation;
use flick_core::types::lang::is_host_service;
use flick_ir::{Binding, Expr, ExprKind, Item, ItemKind, Module};
use serde::{Deserialize, Serialize};

/// What the reached bindings read, each declared outside the source.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct Reads {
    pub files: bool,
    pub environment: bool,
    pub seed: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Answer {
    Same,
    Files,
    Environment,
    Seed,
    Varies,
}

type Table = HashMap<&'static str, Exports>;

enum Exports {
    Every(Answer),
    Named(HashMap<&'static str, Answer>),
}

/// The answers of `bindings/`, by specifier; global names are under `global`.
fn table() -> &'static Table {
    static TABLE: OnceLock<Table> = OnceLock::new();
    TABLE.get_or_init(|| {
        let mut table = Table::new();
        let mut section = None;
        let lines = [
            include_str!("bindings/packages.txt"),
            include_str!("bindings/runtime.txt"),
        ];
        for line in lines.into_iter().flat_map(str::lines) {
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            if let Some(name) = line.strip_prefix('[').and_then(|l| l.strip_suffix(']')) {
                table.insert(name, Exports::Named(HashMap::new()));
                section = Some(name);
                continue;
            }
            let mut words = line.split(' ');
            let answer = match words.next() {
                Some("same") => Answer::Same,
                Some("files") => Answer::Files,
                Some("environment") => Answer::Environment,
                Some("seed") => Answer::Seed,
                Some("varies") => Answer::Varies,
                _ => unreachable!("an answer starts the line `{line}`"),
            };
            for word in words {
                match section.and_then(|name| table.get_mut(name)) {
                    Some(Exports::Named(exports)) => {
                        exports.insert(word, answer);
                    }
                    _ => {
                        table.insert(word, Exports::Every(answer));
                    }
                }
            }
        }
        table
    })
}

/// What `binding` does to a result, `None` when the table does not know it.
fn answer(binding: &Binding) -> Option<Answer> {
    let specifier = match binding {
        Binding::Module { from, .. } => from.as_str(),
        Binding::Global { .. } => "global",
        Binding::Inline(_) => return None,
    };
    match table().get(specifier)? {
        Exports::Every(answer) => Some(*answer),
        Exports::Named(exports) => exports.get(binding.export_name()?).copied(),
    }
}

fn shown(binding: &Binding) -> String {
    match binding {
        Binding::Module { from, name } => format!("`{name}` of `{from}`"),
        Binding::Global { name } => format!("the global `{name}`"),
        Binding::Inline(_) => "inline host code".to_owned(),
    }
}

/// What the tests `suites` export read when they run, or the first thing
/// they reach that no declaration covers.
pub(super) fn of(
    compilation: &Compilation,
    suites: &[String],
    stages_by_class: bool,
) -> Result<Reads, String> {
    host_code_loaded(compilation, suites)?;
    let bundle = builtin_bundle_of(stages_by_class);
    let natives = compilation.native_overrides.as_ref();
    let builtins: Vec<Cow<'_, Module>> = (0..bundle.modules.len())
        .map(|i| bundle.module_for_cow(i, natives))
        .collect();
    let modules: Vec<&Module> = (compilation.modules.iter().map(|m| &*m.ir))
        .chain(builtins.iter().map(AsRef::as_ref))
        .collect();
    let roots: Vec<Key> = (suites.iter())
        .map(|suite| (suite.clone(), "tests".to_owned()))
        .collect();
    let (reached, missing) = reach::reachable(&modules, &reach::index(&modules), &roots);
    if let Some(module) = missing.first() {
        return Err(format!("the build does not have the module `{module}`"));
    }
    // the first in the order of the modules, so the reason is the same each time
    let mut reached: Vec<_> = reached.into_iter().collect();
    reached.sort_unstable();
    let mut reads = Reads::default();
    for (m, i) in reached {
        item_reads(&modules[m].name, &modules[m].items[i], &mut reads)?;
    }
    Ok(reads)
}

/// Host code of the project runs when its module loads, whether or not a
/// test calls it.
fn host_code_loaded(compilation: &Compilation, suites: &[String]) -> Result<(), String> {
    let own: HashMap<&str, _> = (compilation.modules.iter())
        .map(|m| (m.name.as_str(), m))
        .collect();
    let mut seen = HashSet::new();
    let mut pending: Vec<&str> = suites.iter().map(String::as_str).collect();
    while let Some(module) = pending.pop().and_then(|name| own.get(name)) {
        if !seen.insert(&module.name) {
            continue;
        }
        pending.extend(module.imports.iter().map(String::as_str));
    }
    for module in compilation
        .modules
        .iter()
        .filter(|m| seen.contains(&m.name))
    {
        if !module.ir.preambles.is_empty() {
            return Err(format!("`{}` loads inline host code", module.name));
        }
        for item in &module.ir.items {
            let ItemKind::Foreign(foreign) = &item.kind else {
                continue;
            };
            let known = match &foreign.binding {
                Binding::Module { from, .. } => table().contains_key(from.as_str()),
                Binding::Global { .. } => true,
                Binding::Inline(_) => false,
            };
            if !known {
                return Err(format!(
                    "`{}` loads {}",
                    module.name,
                    shown(&foreign.binding)
                ));
            }
        }
    }
    Ok(())
}

fn item_reads(module: &str, item: &Item, reads: &mut Reads) -> Result<(), String> {
    if let ItemKind::Foreign(foreign) = &item.kind {
        match answer(&foreign.binding) {
            Some(Answer::Same) => {}
            Some(Answer::Files) => reads.files = true,
            Some(Answer::Environment) => reads.environment = true,
            Some(Answer::Seed) => reads.seed = true,
            Some(Answer::Varies) | None => {
                return Err(format!(
                    "the tests reach `{module}.{}`, which is {}",
                    foreign.name,
                    shown(&foreign.binding)
                ));
            }
        }
    }
    let mut pending: Vec<&Expr> = Vec::new();
    item.each_body(&mut |body| pending.push(body));
    while let Some(expr) = pending.pop() {
        if let ExprKind::Perform { effect, .. } | ExprKind::ServiceTag(effect) = &expr.kind
            && is_host_service(effect)
        {
            match effect.as_str() {
                "Host.Console" => {}
                "Host.Environment" => reads.environment = true,
                _ => return Err(format!("`{module}` asks for the service `{effect}`")),
            }
        }
        expr.each_child(&mut |child| pending.push(child));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use flick_core::build::builtin_bundle_of;
    use flick_ir::{Binding, ItemKind};

    use super::{Answer, answer, shown};

    #[test]
    fn every_binding_of_the_built_in_modules_has_an_answer() {
        let mut unknown = BTreeSet::new();
        for stages_by_class in [false, true] {
            let bundle = builtin_bundle_of(stages_by_class);
            let lowered = bundle.modules.iter().flat_map(|m| &m.items);
            let other = (bundle.alternatives.iter().flatten())
                .flat_map(|native| native.clauses.iter().flatten().chain(&native.fallback));
            for item in lowered.chain(other) {
                if let ItemKind::Foreign(foreign) = &item.kind
                    && answer(&foreign.binding).is_none()
                {
                    unknown.insert(shown(&foreign.binding));
                }
            }
        }
        assert!(
            unknown.is_empty(),
            "say in `bindings/` what these do to a test's result: {unknown:#?}"
        );
    }

    #[test]
    fn a_name_outside_the_table_has_no_answer() {
        let global = |name: &str| Binding::Global {
            name: name.to_owned(),
        };
        assert_eq!(answer(&global("Math.abs")), Some(Answer::Same));
        assert_eq!(answer(&global("Date.now")), None);
        let clock = Binding::Module {
            from: "./clock.js".to_owned(),
            name: "now".to_owned(),
        };
        assert_eq!(answer(&clock), None);
    }
}
