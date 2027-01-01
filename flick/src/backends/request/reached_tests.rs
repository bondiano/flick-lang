use std::collections::BTreeSet;

use flick_backend::{validate_request, validate_request_program};
use flick_core::project::ModuleIr;
use flick_ir::ModuleRef;

use super::reached::uses_of;
use super::*;

/// The emitter gives the same files from the items a program reaches as from
/// whole built-in modules, and the shorter program is as valid.
#[test]
fn what_no_root_reaches_changes_no_output() {
    for path in [
        "tests/run/codegen/handlers.fl",
        "tests/run/runtime/scope_releases.fl",
    ] {
        for rt in [false, true] {
            let (host, mut sources, compilation) = compile_fixture(path, rt);
            for (typescript, release) in [(false, false), (false, true), (true, true)] {
                let (mut prepared, native) =
                    prepare_fixture(&host, &mut sources, &compilation, typescript, release, rt);
                let whole = prepared.request.program.len();
                prepared.drop_unreached_items();
                let mut inputs = DeclaredInputs::new(&prepared.request.inputs, |id| {
                    prepared.bytes.get(id).cloned()
                })
                .expect("closed inputs");
                let view = prepared.program.as_view();
                validate_request_program(&prepared.request, &view, &mut inputs, Limits::default())
                    .expect("the shorter program is valid");
                let program = view.to_cbor();
                drop(view);
                prepared.request.program = program;
                assert!(prepared.request.program.len() * 2 < whole, "{path}");
                validate_request(&prepared.request, &mut inputs, Limits::default())
                    .expect("its bytes are valid");
                parity(&Javascript, &prepared, &native);
            }
        }
    }
}

/// What is kept beside the code of a module names what a walk over it finds.
#[test]
fn the_facts_of_a_module_name_what_its_items_use() {
    let builtins = build::builtin_modules_of(false);
    assert!(builtins.len() > 100);
    for module in builtins {
        let kept = ModuleIr::from(module.clone());
        let [facts, walk] = [ModuleRef::Lazy(&kept), ModuleRef::Ready(module)].map(|module| {
            let mut uses = Vec::new();
            uses_of(module, &mut uses);
            BTreeSet::from_iter(uses)
        });
        assert_eq!(facts, walk, "{}", module.name);
    }
}
