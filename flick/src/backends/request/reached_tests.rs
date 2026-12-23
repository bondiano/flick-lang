use flick_backend::{validate_request, validate_request_program};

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
