use std::collections::BTreeSet;
use std::path::Path;

use super::{Library, Modules, lower_definitions};
use crate::ir::memory::Name;
use crate::ir::{ItemKind, Module};
use crate::opt::perceus::LowerError;
use crate::parallel::parallel;
use crate::repl::memory_lower::edges::of_function;
use crate::types;
use crate::world::{current_world, enter_world};

/// The names that `module` gives a program: its values and what it has the
/// host for, which the lowering writes itself.
fn given(module: &Module) -> Vec<Name> {
    let names = module.items.iter().filter_map(|item| match &item.kind {
        ItemKind::Value { name, .. } => Some(name),
        ItemKind::Foreign(foreign) => Some(&foreign.name),
        _ => None,
    });
    names.map(|name| Name::new(&module.name, name)).collect()
}

/// The global that `name` needs and a program that uses it does not reach.
fn missing(name: &Name) -> Option<Name> {
    let names = [Some(&*name.module), of_function(&name.module, &name.name)];
    let names = names.into_iter().flatten().map(str::to_owned).collect();
    let library = Library::reached_by(&names, None);
    let first = vec![(name.clone(), None)];
    let (project, own) = (Modules::default(), BTreeSet::new());
    match lower_definitions(&project, &library, None, &own, first, &|_| false) {
        Err(LowerError::UnknownGlobal { name, .. }) => Some(name),
        _ => None,
    }
}

/// Most programs have no package beside `std`, whose modules often reach more.
#[test]
fn a_function_of_the_library_reaches_what_the_code_written_for_it_names() {
    let before = current_world();
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    let std = types::read_package("std", &std).expect("the sources of std");
    types::enter_packages(vec![std]).expect("a world of std");
    let names = types::builtin_sources().iter();
    let names = names.map(|(name, _)| (*name).to_owned()).collect();
    let library = Library::reached_by(&names, None);
    let given: Vec<Name> = library.modules.iter().flat_map(|m| given(m)).collect();
    let all: Vec<usize> = (0..given.len()).collect();
    let missing = parallel(&all, |i| Some((&given[i], missing(&given[i])?)));
    enter_world(before);
    let missing: Vec<_> = missing.into_iter().flatten().collect();
    assert!(!given.is_empty() && missing.is_empty(), "{missing:#?}");
}
