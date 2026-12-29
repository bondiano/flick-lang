use wasmtime::{Engine, Instance, Module, Store};

use super::super::common::{flick_in, project};

const DERIVED: &str = include_str!("DerivedTest.fl");

/// A derived instance lays out its fields as a written one does: records,
/// tuples and lists in a constructor, a type parameter, the type itself, and
/// a field type with its own `eq` (equal parity) that structure ignores.
#[test]
fn derived_instances_compare_show_and_build_values() -> wasmtime::Result<()> {
    let root = project(
        "wasm_derived",
        &[
            (
                "flick.toml",
                "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"DerivedTest\"\n[build]\nenvironment = \"wasm/node\"\n",
            ),
            ("src/DerivedTest.fl", DERIVED),
        ],
    );
    let engine = Engine::default();
    for profile in ["debug", "release"] {
        let build = flick_in(&root, &["build", "--offline", "--profile", profile]);
        let stderr = String::from_utf8_lossy(&build.stderr);
        assert!(build.status.success(), "{profile}: {stderr}");
        let module = Module::from_file(&engine, root.join("dist/program.wasm"))?;
        let mut store = Store::new(&engine, ());
        let instance = Instance::new(&mut store, &module, &[])?;
        let equal =
            instance.get_typed_func::<(i32, i32, i32), i32>(&mut store, "DerivedTest.equal")?;
        let objects = instance.get_typed_func::<(), i32>(&mut store, "flick_heap_live_objects")?;
        for a in 0..=10 {
            for b in 0..=10 {
                let parity = a % 2 == b % 2 && (a < 10) == (b < 10);
                let expected = [a == b, a == b, parity, a == b, a == b];
                for (case, expected) in (0..).zip(expected) {
                    let given = equal.call(&mut store, (case, a, b))?;
                    assert_eq!(
                        given == 1,
                        expected,
                        "{profile}: case {case} of {a} and {b}"
                    );
                    assert_eq!(objects.call(&mut store, ())?, 0, "{profile}: case {case}");
                }
            }
        }
        let shown = instance.get_typed_func::<i32, i32>(&mut store, "DerivedTest.shown")?;
        assert_eq!(shown.call(&mut store, 1)?, 1, "{profile}: Red");
        assert_eq!(shown.call(&mut store, 0)?, 0, "{profile}: Green");
        let defaulted = instance.get_typed_func::<i32, i32>(&mut store, "DerivedTest.defaulted")?;
        assert_eq!(defaulted.call(&mut store, 0)?, 1, "{profile}: default");
        assert_eq!(defaulted.call(&mut store, 1)?, 0, "{profile}: not default");
    }
    Ok(())
}
