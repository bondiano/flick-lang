use std::panic::{AssertUnwindSafe, catch_unwind};

use super::*;
use crate::ir;
use crate::types::builtins;
use crate::types::named::pruned;

/// Each built-in module says, exports and lowers the same when it is shown
/// only what [`BuiltinRead`] says it read of the ones before it.
#[test]
#[ignore = "takes minutes; run it after a change to what a check reads"]
fn no_built_in_module_needs_a_value_it_does_not_name() {
    let sources = builtin_sources();
    let checked = |i: usize, before: &[Interface]| {
        let mut known = Builtins::default();
        for interface in before {
            known.add(interface);
        }
        let mut found = None;
        let (name, text) = sources[i];
        let interface = check_builtin_step(
            name,
            text,
            sources,
            before,
            &known,
            false,
            false,
            true,
            BuiltinCheckMode::Full,
            NativeOverrideEnv::builtins(),
            &mut |module, typing, diagnostics| {
                let lowered = ir::lower_with_local_schemes(module, typing).ok();
                let native = ir::native_alternatives(module, typing).ok();
                found = Some((lowered, native, typing.declarations.clone(), diagnostics));
            },
        );
        (interface, found)
    };
    let all = builtins();
    let places: Vec<usize> = (0..all.len()).collect();
    let own: Vec<Own> = sources.iter().map(|source| Own::of(*source)).collect();
    let by_name: Vec<usize> = places.into_iter().filter(|&i| own[i].by_name).collect();
    assert!(by_name.len() * 2 > all.len(), "{} of them", by_name.len());
    let same = parallel(&by_name, |i| {
        let words = &own[i].words;
        let shown: Vec<Interface> = (all[..i].iter()).map(|one| pruned(one, words)).collect();
        let same = AssertUnwindSafe(|| checked(i, &shown) == checked(i, &all[..i]));
        catch_unwind(same).unwrap_or(false)
    });
    let other: Vec<&str> = (by_name.iter().zip(same))
        .filter_map(|(&i, same)| (!same).then_some(sources[i].0))
        .collect();
    assert!(other.is_empty(), "{other:?} differ");
}
