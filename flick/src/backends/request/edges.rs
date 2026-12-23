//! Which built-in modules the code of each built-in module names.

use std::collections::{HashMap, HashSet};

use flick_core::build::builtin_modules_of;
use flick_core::world::PerWorld;

/// The places of the built-in modules each built-in module names, found once
/// for a checking mode: the thread that reads the modules asks first.
pub(in crate::backends) fn builtin_edges_of(stages_by_class: bool) -> &'static [Vec<usize>] {
    static EDGES: [PerWorld<Vec<Vec<usize>>>; 2] = [PerWorld::new(), PerWorld::new()];
    EDGES[usize::from(stages_by_class)].get_or_init(|| {
        let modules = builtin_modules_of(stages_by_class);
        let places: HashMap<&str, usize> = (modules.iter().enumerate())
            .map(|(i, module)| (module.name.as_str(), i))
            .collect();
        (modules.iter())
            .map(|module| {
                let mut named = HashSet::new();
                module.each_referenced_module(&mut |name| {
                    named.extend(places.get(name).copied());
                });
                named.into_iter().collect()
            })
            .collect()
    })
}
